import PureVeir
import PureVeirTest.RCKnotAdd

/-!
# A join point under the counted heap

`f x y := jp j z := return z; cases x | z => jmp j y | s => jmp j x`: a join point shared by two
alternatives. The pass with counted headers (`RC.rcDecl … true`) inserts a decrement before each
jump (`dec x; jmp j y` and `dec y; jmp j x`, `#guard`). `fJ_frag`: its body is in the fragment
with join points `RCFragJ` for every pair of inputs whose first is a constructor of the unary
naturals; `compileDecl_fJ`: the compiled function, on two addresses each holding one reference,
returns an address holding one reference related to the λpure result, with the counting
invariant (`compileDecl_cntJ_correct`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeirTest.RCKnotAdd

namespace PureVeirTest.RCJoinEx

def jV : FVarId := ⟨Name.mkNum `_uniq 950⟩
def zV : FVarId := ⟨Name.mkNum `_uniq 951⟩

/-- `jp j z := return z`. -/
def jpD : FunDecl .impure :=
  .mk jV `j #[{ fvarId := zV, binderName := `z, type := .const `tobj [], borrow := false }]
    (.const `tobj []) (.return zV)

def jmpY : Code .impure := .jmp jV #[.fvar yV]
def jmpX : Code .impure := .jmp jV #[.fvar xV]

def fN : Name := `PureVeirTest.RCJoinEx.f

/-- The source. -/
def bodySrc : Code .impure :=
  .jp jpD (.cases (.mk `tobj (.const `tobj []) xV #[.ctorAlt ciZ jmpY rfl, .ctorAlt ciS jmpX rfl]))

def fSrc : Decl .impure :=
  { name := fN, levelParams := [], type := .const `tobj [], params := addRC.params,
    value := .code bodySrc, inlineAttr? := none }

/-- The alternatives after the pass. -/
def altZ : Code .impure := .dec xV 1 true false none jmpY rfl
def altS : Code .impure := .dec yV 1 true false none jmpX rfl

def csRC : Cases .impure := .mk `tobj (.const `tobj []) xV #[.ctorAlt ciZ altZ rfl, .ctorAlt ciS altS rfl]

/-- The body after the pass. -/
def bodyRC : Code .impure := .jp jpD (.cases csRC)

def fRC : Decl .impure := { fSrc with value := .code bodyRC }

def PJ : IProg := IProg.ofDecls [fRC]

/-- A printed form of a body, with join points. -/
partial def showJ : Code .impure → String
  | .jp d k => s!"jp {d.fvarId.name} {d.params.toList.map fun p => toString p.fvarId.name} := " ++
      showJ d.value ++ ";\n" ++ showJ k
  | .jmp j as => s!"jmp {j.name} {as.toList.map fun (a : Arg .impure) => match a with
      | Arg.fvar x => toString x.name | _ => "?"}"
  | .inc x n cc pp k _ => s!"inc {x.name} {n} {cc} {pp};\n" ++ showJ k
  | .dec x n cc pp o k _ => s!"dec {x.name} {n} {cc} {pp} {o};\n" ++ showJ k
  | .cases cs => s!"cases {cs.discr.name} [\n" ++ String.intercalate "|\n" (cs.alts.toList.map fun a =>
      match a with
      | .ctorAlt i c _ => s!"alt {i.name} {i.cidx} {i.size} =>\n" ++ showJ c
      | .default c => "default =>\n" ++ showJ c) ++ "]"
  | .return x => s!"return {x.name}"
  | _ => "other"

-- The pass with counted headers turns the source into `bodyRC` (same printed body).
#guard (match (RC.rcDecl (IProg.ofDecls [fSrc]) fSrc true).value with
  | .code b => showJ b == showJ bodyRC
  | _ => false)

theorem ne_jx : (jV == xV) = false := by decide
theorem ne_jy : (jV == yV) = false := by decide
theorem ne_xj : (xV == jV) = false := by decide
theorem ne_yj : (yV == jV) = false := by decide

variable {R : RtCtx} [NoKinds R] {c : Veir.CallOracle} {Tx : List Nat}

/-- The join point's specification. -/
def jpPre (vs : List IVal) : Prop := ∃ v, vs = [v] ∧ IVal.FirstClass v

def sJ (env : PureVeir.Compiler.Env) (ρ : IEnv) (l : String) : JpC :=
  ⟨jV, l, env, ρ, jpParams jpD, jpD.value, [], fun _ => 0, jpPre⟩

/-- A jump to `j` with the argument `a` (owned, the only reference). -/
theorem jmp_frag {env : PureVeir.Compiler.Env} {ρ : IEnv} {l : String} {a : FVarId} {q : String}
    {va : IVal} {B : Nat} (henv : env.vars[a]? = some (q, .obj))
    (hρa : ρ.find? a = some va) (hfa : IVal.FirstClass va)
    (hρ : ∀ x v, ρ.find? x = some v → IVal.FirstClass v → ∃ e, env.vars[x]? = some e)
    (hjx : ∀ x v, ρ.find? x = some v → x ≠ jV) :
    RCFragJ R PJ c Tx [sJ env ρ l] { env with jps := env.jps.insert jV (l, [.obj]) }
      ((jV, .jp ρ (jpParams jpD) jpD.value) :: ρ) ([a] ++ (sJ env ρ l).own) [] B (.jmp jV #[.fvar a]) := by
  refine .jmp _ _ _ [] B (sJ env ρ l) jV #[.fvar a] [a] [va] [.obj] List.mem_cons_self (by simp [sJ])
    (by simp) rfl rfl (fun x hx => by simp at hx; subst hx; exact ⟨q, henv⟩)
    (.cons ⟨?_, hfa⟩ .nil) (by simp [sJ, IEnv.find?_cons]) rfl ⟨va, rfl, hfa⟩ (by simp [sJ])
    (fun z q t h => h) (fun z hz => by simp [sJ] at hz) (fun x v hx hfc => ⟨?_, hρ x v hx hfc⟩)
  · rw [IEnv.find?_cons]
    have : (jV == a) = false := beq_false_of_ne fun e => hjx a va hρa e.symm
    simp [this, hρa]
  · rw [IEnv.find?_cons]
    have : (jV == x) = false := beq_false_of_ne fun e => hjx x v hx e.symm
    simp only [this, Bool.false_eq_true, ite_false]
    exact hx

theorem csRC_tags : ∀ (j k : Nat), (csRC.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64 := by
  intro j k h
  change ((#[.ctorAlt ciZ altZ rfl, .ctorAlt ciS altS rfl] : Array (Alt .impure))[j]?.bind ctorTag?)
    = some k at h
  rcases j with _ | _ | j
  · simp [ctorTag?, ciZ] at h; omega
  · simp [ctorTag?, ciS] at h; omega
  · simp at h

/-- **The body after the pass is in the fragment with join points**, for every pair of inputs
    whose first is a constructor of the unary naturals and whose second is first class. -/
theorem fJ_frag {vx vy : IVal} (hx : vx = .ctor ciZ [] [] ∨ ∃ v, vx = .ctor ciS [v] [] ∧ IVal.FirstClass v)
    (hfy : IVal.FirstClass vy) (k : Nat) (B : Nat) :
    RCFragJ R PJ c Tx [] (paramEnv fRC [.obj, .obj] k) (bindParams [] (declParams fRC) [vx, vy])
      (declParams fRC) [] B bodyRC := by
  have hM : (paramEnv fRC [.obj, .obj] k).vars =
      ((∅ : Std.HashMap FVarId (String × RTy)).insert xV (nm "x" k, .obj)).insert yV
        (nm "x" (k + 1), .obj) := rfl
  have hex : (paramEnv fRC [.obj, .obj] k).vars[xV]? = some (nm "x" k, .obj) := by
    rw [hM, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert, ne_yx]; simp
  have hey : (paramEnv fRC [.obj, .obj] k).vars[yV]? = some (nm "x" (k + 1), .obj) := by
    rw [hM, Std.HashMap.getElem?_insert]; simp
  have hρx : IEnv.find? (bindParams [] (declParams fRC) [vx, vy]) xV = some vx := by
    simp [bindParams, declParams, fRC, fSrc, addRC, IEnv.find?_cons, ne_yx]
  have hρy : IEnv.find? (bindParams [] (declParams fRC) [vx, vy]) yV = some vy := by
    simp [bindParams, declParams, fRC, fSrc, addRC, IEnv.find?_cons]
  have hfx : IVal.FirstClass vx := by
    rcases hx with rfl | ⟨v, rfl, hv⟩ <;> trivial
  -- the variables of the λpure environment
  have hdom : ∀ x v, IEnv.find? (bindParams [] (declParams fRC) [vx, vy]) x = some v → x = yV ∨ x = xV := by
    intro x v h
    simp only [bindParams, declParams, fRC, fSrc, addRC, Array.toList, List.map, List.zip,
      List.zipWith, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.singleton_append, List.append_nil] at h
    rw [IEnv.find?_cons] at h
    split at h
    · rename_i h1; exact .inl (beq_iff_eq.1 h1).symm
    · rw [IEnv.find?_cons] at h
      split at h
      · rename_i h1; exact .inr (beq_iff_eq.1 h1).symm
      · simp [IEnv.find?] at h
  have hρ : ∀ x v, IEnv.find? (bindParams [] (declParams fRC) [vx, vy]) x = some v → IVal.FirstClass v →
      ∃ e, (paramEnv fRC [.obj, .obj] k).vars[x]? = some e := by
    intro x v h _
    rcases hdom x v h with rfl | rfl
    · exact ⟨_, hey⟩
    · exact ⟨_, hex⟩
  have hjx : ∀ x v, IEnv.find? (bindParams [] (declParams fRC) [vx, vy]) x = some v → x ≠ jV := by
    intro x v h
    rcases hdom x v h with rfl | rfl
    · intro e; have := congrArg FVarId.name e; revert this; decide
    · intro e; have := congrArg FVarId.name e; revert this; decide
  have hO : declParams fRC = [xV, yV] := rfl
  rw [hO]
  refine .jp [] _ _ [xV, yV] [] B jpD _ [.obj] [] (fun _ => 0) jpPre rfl (by simp)
    (show [zV].Nodup from List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩)
    (fun z hz => by cases hz) ⟨[.erased], .erased, rfl, trivial⟩ (fun l => ?_) (fun names vs hn hpre => ?_)
  · -- the cases, under the join point
    have hexK : ({ paramEnv fRC [.obj, .obj] k with jps := (paramEnv fRC [.obj, .obj] k).jps.insert jV (l, [.obj]) } :
        PureVeir.Compiler.Env).vars[xV]? = some (nm "x" k, .obj) := hex
    have heyK : ({ paramEnv fRC [.obj, .obj] k with jps := (paramEnv fRC [.obj, .obj] k).jps.insert jV (l, [.obj]) } :
        PureVeir.Compiler.Env).vars[yV]? = some (nm "x" (k + 1), .obj) := hey
    have hρxK : IEnv.find? ((jV, .jp (bindParams [] [xV, yV] [vx, vy]) (jpParams jpD) jpD.value) ::
        bindParams [] [xV, yV] [vx, vy]) xV = some vx := by
      rw [IEnv.find?_cons]; simp only [ne_jx]; exact hρx
    have hρyK : IEnv.find? ((jV, .jp (bindParams [] [xV, yV] [vx, vy]) (jpParams jpD) jpD.value) ::
        bindParams [] [xV, yV] [vx, vy]) yV = some vy := by
      rw [IEnv.find?_cons]; simp only [ne_jy]; exact hρy
    have hZ : RCFragJ R PJ c Tx [sJ (paramEnv fRC [.obj, .obj] k) (bindParams [] [xV, yV] [vx, vy]) l]
        { paramEnv fRC [.obj, .obj] k with jps := (paramEnv fRC [.obj, .obj] k).jps.insert jV (l, [.obj]) }
        ((jV, .jp (bindParams [] [xV, yV] [vx, vy]) (jpParams jpD) jpD.value) :: bindParams [] [xV, yV] [vx, vy])
        [xV, yV] [] B altZ :=
      .dec _ _ _ [yV] [] [] B xV 1 true false none _ rfl _ hexK (fun _ h => by cases h)
        (jmp_frag hey hρy hfy hρ hjx)
    have hS : RCFragJ R PJ c Tx [sJ (paramEnv fRC [.obj, .obj] k) (bindParams [] [xV, yV] [vx, vy]) l]
        { paramEnv fRC [.obj, .obj] k with jps := (paramEnv fRC [.obj, .obj] k).jps.insert jV (l, [.obj]) }
        ((jV, .jp (bindParams [] [xV, yV] [vx, vy]) (jpParams jpD) jpD.value) :: bindParams [] [xV, yV] [vx, vy])
        [xV, yV] [] B altS :=
      .perm _ _ _ _ [yV, xV] [] B _ (List.Perm.swap _ _ _)
        (.dec _ _ _ [xV] [] [] B yV 1 true false none _ rfl _ heyK (fun _ h => by cases h)
          (jmp_frag hex hρx hfx hρ hjx))
    have halts : ∀ (j : Nat) (h : j < csRC.alts.size),
        RCFragJ R PJ c Tx [sJ (paramEnv fRC [.obj, .obj] k) (bindParams [] [xV, yV] [vx, vy]) l]
          { paramEnv fRC [.obj, .obj] k with jps := (paramEnv fRC [.obj, .obj] k).jps.insert jV (l, [.obj]) }
          ((jV, .jp (bindParams [] [xV, yV] [vx, vy]) (jpParams jpD) jpD.value) :: bindParams [] [xV, yV] [vx, vy])
          [xV, yV] [] B csRC.alts[j].getCode := by
      intro j hj
      rcases j with _ | _ | j
      · exact hZ
      · exact hS
      · have : j + 1 + 1 < 2 := hj
        omega
    rcases hx with rfl | ⟨v, rfl, hv⟩
    · exact .cases _ _ _ [xV, yV] [] B csRC _ ciZ [] [] altZ (fun _ => _) (fun _ => _) (fun _ => _) (fun _ => B) (fun _ => _)
        hexK hρxK csRC_tags rfl (.inl List.mem_cons_self) hZ (fun j hj _ => halts j hj)
    · exact .cases _ _ _ [xV, yV] [] B csRC _ ciS [v] [] altS (fun _ => _) (fun _ => _) (fun _ => _) (fun _ => B) (fun _ => _)
        hexK hρxK csRC_tags rfl (.inl List.mem_cons_self) hS (fun j hj _ => halts j hj)
  · -- the body of the join point: `return z`
    obtain ⟨v, rfl, hv⟩ := hpre
    obtain ⟨n0, rfl⟩ : ∃ n0, names = [n0] := by
      match names, hn with
      | [n0], _ => exact ⟨n0, rfl⟩
    refine .ret _ _ _ [] 0 zV n0 v ?_ ?_ hv
    · show (((paramEnv fRC [.obj, .obj] k).vars).insert zV (n0, .obj))[zV]? = some (n0, .obj)
      simp
    · show IEnv.find? ((zV, v) :: bindParams [] (declParams fRC) [vx, vy]) zV = some v
      rw [IEnv.find?_cons]; simp

theorem fRC_self : hasSelfTail fRC.name bodyRC = false := by decide +kernel

theorem fRC_nodup : (declParams fRC).Nodup := add_nodup

-- `compileDecl` emits a function for `fRC`.
#guard match PureVeir.Compiler.compileDecl PJ {} fRC false with
  | .ok _ => true
  | .error _ => false

open Veir in
/-- **The compiled function with a join point under the counted heap**: on two addresses each
    holding one reference, related to `x` (a constructor of the unary naturals) and `y`, with the
    counting invariant, it returns (if it returns) an address related to the λpure result, holding
    one reference, with the counting invariant for the callers' references (`compileDecl_cntJ_correct`
    with `fJ_frag`; `compileDecl`'s success is the hypothesis `hc`, checked above). -/
theorem compileDecl_fJ {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, c (sym "pg_inc") args m = runFuncCFG T c (fi + 4) incFnLit args m)
    (hdec : ∀ args m, c (sym "pg_dec") args m = runFuncCFG T c (fi + 6) decFnLit args m)
    (hfree : ∀ args m, c (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, c (sym "pg_alloc") a m = pgAlloc a m)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PJ ms fRC N = .ok (fn, ms')) (hN : N = false)
    {vx vy : IVal} (hx : vx = .ctor ciZ [] [] ∨ ∃ v, vx = .ctor ciS [v] [] ∧ IVal.FirstClass v)
    (hfy : IVal.FirstClass vy) {U : List CEnt} {as : List Nat} (hlenA : as.length = 2)
    (has : ∀ a ∈ as, a < 2 ^ 64) {m m₀ : MemoryState} {D : List Nat} {G : List CEnt}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < [vx, vy].length) (h2 : j < as.length), RObj R m₀ [vx, vy][j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx)) {Bk : Nat}
    (hb : total G (as ++ Tx) + Bk < 2 ^ 32) (f : Nat) :
    OkOrFail (runFuncCFG T c f fn (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode PJ kf (bindParams [] (declParams fRC) [vx, vy]) bodyRC = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 :=
  compileDecl_cntJ_correct (B := 0) hT8 hT hT16 hT64 hTp fi hinc hdec hfree hcall rfl (tys := [.obj, .obj]) rfl
    (by simp) rfl fRC_self fRC_nodup hc hN (fun k => fJ_frag hx hfy k 0) rfl hlenA has hv hinv hgl hrel hch hcl
    (by simpa using hb) f

/-! ## The same, derived from the pass

`srcJ_frag`: the source body has the source judgment `SrcLJ` (no owned lists, no `inc`/`dec`;
the join point's continuation for every owned list the pass may give it); `rcDecl_fragJ` gives the
`RCFragJ` derivation for the pass's own output `altTail CJ … bodySrc` (= the body of
`RC.rcDecl PJS fSrc true`, `rcDecl_eq`), and `compileDecl_fJS` the compiled function's
correctness. -/

def PJS : IProg := IProg.ofDecls [fSrc]

def CJ : RC.Ctx := RC.declCtx PJS fSrc true

theorem cj_obj_z : CJ.isObj zV = true := by decide +kernel
theorem cj_params_obj : ((declParams fSrc).all fun z => CJ.isObj z) = true := by decide +kernel
theorem cj_live : ((RC.live CJ bodySrc).all fun z => (declParams fSrc).contains z) = true := by
  decide +kernel

/-- A jump to `j` in the source, under the join point's entry with any owned list. -/
theorem jmpS_frag {env : PureVeir.Compiler.Env} {ρ : IEnv} {l : String} {a : FVarId} {q : String}
    {va : IVal} {own : List FVarId} {body : Code .impure} (henv : env.vars[a]? = some (q, .obj))
    (hρa : ρ.find? a = some va) (hfa : IVal.FirstClass va)
    (hρ : ∀ x v, ρ.find? x = some v → IVal.FirstClass v → ∃ e, env.vars[x]? = some e)
    (hjx : ∀ x v, ρ.find? x = some v → x ≠ jV) (hownd : own.Nodup)
    (hownE : ∀ z ∈ own, InEnv env z) :
    SrcLJ R PJ c { CJ with jps := (jV, jpD.params.toList.map (fun p => CJ.isObj p.fvarId), own) :: CJ.jps }
      [(⟨jV, l, env, ρ, jpParams jpD, body, own, fun _ => 0, jpPre⟩ : JpC)]
      { env with jps := env.jps.insert jV (l, [.obj]) } ((jV, .jp ρ (jpParams jpD) body) :: ρ) 1
      (.jmp jV #[.fvar a]) := by
  refine .jmp _ _ _ _ 1 _ jV #[.fvar a] [a] [va] [.obj] List.mem_cons_self (by simp)
    (by simp) rfl rfl (fun x hx => by simp at hx; subst hx; exact ⟨q, henv⟩)
    (.cons ⟨?_, hfa⟩ .nil) (by simp [IEnv.find?_cons]) rfl ⟨va, rfl, hfa⟩ (by simp)
    (fun z q t h => h) (fun z hz => hownE z hz) (fun x v hx hfc => ⟨?_, hρ x v hx hfc⟩) ?_ ?_ hownd
  · rw [IEnv.find?_cons]
    have : (jV == a) = false := beq_false_of_ne fun e => hjx a va hρa e.symm
    simp [this, hρa]
  · rw [IEnv.find?_cons]
    have : (jV == x) = false := beq_false_of_ne fun e => hjx x v hx e.symm
    simp only [this, Bool.false_eq_true, ite_false]
    exact hx
  · unfold RC.Ctx.jpFV; simp
  · intro b hb
    have e : jpD.params.toList = [{ fvarId := zV, binderName := `z, type := .const `tobj [], borrow := false }] := rfl
    simp only [RC.Ctx.jpObj, List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some,
      e, List.map_cons, List.map_nil, List.mem_singleton] at hb
    rw [hb]; exact cj_obj_z

/-- **The source body has the source judgment**, for every pair of inputs whose first is a
    constructor of the unary naturals and whose second is first class (budget `1`). -/
theorem srcJ_frag {vx vy : IVal} (hx : vx = .ctor ciZ [] [] ∨ ∃ v, vx = .ctor ciS [v] [] ∧ IVal.FirstClass v)
    (hfy : IVal.FirstClass vy) (k : Nat) :
    SrcLJ R PJ c CJ [] (paramEnv fSrc [.obj, .obj] k) (bindParams [] (declParams fSrc) [vx, vy]) 1 bodySrc := by
  have hM : (paramEnv fSrc [.obj, .obj] k).vars =
      ((∅ : Std.HashMap FVarId (String × RTy)).insert xV (nm "x" k, .obj)).insert yV
        (nm "x" (k + 1), .obj) := rfl
  have hex : (paramEnv fSrc [.obj, .obj] k).vars[xV]? = some (nm "x" k, .obj) := by
    rw [hM, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert, ne_yx]; simp
  have hey : (paramEnv fSrc [.obj, .obj] k).vars[yV]? = some (nm "x" (k + 1), .obj) := by
    rw [hM, Std.HashMap.getElem?_insert]; simp
  have hρx : IEnv.find? (bindParams [] (declParams fSrc) [vx, vy]) xV = some vx := by
    simp [bindParams, declParams, fSrc, addRC, IEnv.find?_cons, ne_yx]
  have hρy : IEnv.find? (bindParams [] (declParams fSrc) [vx, vy]) yV = some vy := by
    simp [bindParams, declParams, fSrc, addRC, IEnv.find?_cons]
  have hfx : IVal.FirstClass vx := by rcases hx with rfl | ⟨v, rfl, hv⟩ <;> trivial
  have hdom : ∀ x v, IEnv.find? (bindParams [] (declParams fSrc) [vx, vy]) x = some v → x = yV ∨ x = xV := by
    intro x v h
    simp only [bindParams, declParams, fSrc, addRC, Array.toList, List.map, List.zip,
      List.zipWith, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.singleton_append, List.append_nil] at h
    rw [IEnv.find?_cons] at h
    split at h
    · rename_i h1; exact .inl (beq_iff_eq.1 h1).symm
    · rw [IEnv.find?_cons] at h
      split at h
      · rename_i h1; exact .inr (beq_iff_eq.1 h1).symm
      · simp [IEnv.find?] at h
  have hρ : ∀ x v, IEnv.find? (bindParams [] (declParams fSrc) [vx, vy]) x = some v → IVal.FirstClass v →
      ∃ e, (paramEnv fSrc [.obj, .obj] k).vars[x]? = some e := by
    intro x v h _
    rcases hdom x v h with rfl | rfl
    · exact ⟨_, hey⟩
    · exact ⟨_, hex⟩
  have hjx : ∀ x v, IEnv.find? (bindParams [] (declParams fSrc) [vx, vy]) x = some v → x ≠ jV := by
    intro x v h
    rcases hdom x v h with rfl | rfl
    · intro e; have := congrArg FVarId.name e; revert this; decide
    · intro e; have := congrArg FVarId.name e; revert this; decide
  refine .jp CJ [] _ _ 1 jpD _ [.obj] (fun _ => 0) jpPre rfl (by simp)
    (show [zV].Nodup from List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩)
    (fun p hp => by
      have e : jpParams jpD = [zV] := rfl
      rw [e, List.mem_singleton] at hp; subst hp; exact cj_obj_z) ⟨[.erased], .erased, rfl, trivial⟩
    ?_ (fun own body l hownd hownE _ => ?_) (fun names vs hn hpre => ?_)
  · intro z hz hzp
    exfalso; apply hzp
    have e : RC.live CJ jpD.value = [zV] := by
      show RC.fv _ (.return zV) = _; rw [RC.fv]
    rw [e, List.mem_singleton] at hz
    subst hz; exact List.mem_singleton_self _
  · -- the cases, under the join point
    have hexK : ({ paramEnv fSrc [.obj, .obj] k with jps := (paramEnv fSrc [.obj, .obj] k).jps.insert jV (l, [.obj]) } :
        PureVeir.Compiler.Env).vars[xV]? = some (nm "x" k, .obj) := hex
    have hρxK : IEnv.find? ((jV, .jp (bindParams [] (declParams fSrc) [vx, vy]) (jpParams jpD) body) ::
        bindParams [] (declParams fSrc) [vx, vy]) xV = some vx := by
      rw [IEnv.find?_cons]; simp only [ne_jx]; exact hρx
    have hownE' : ∀ z ∈ own, InEnv (paramEnv fSrc [.obj, .obj] k) z := hownE
    have halts : ∀ (j : Nat) (h : j < (#[.ctorAlt ciZ jmpY rfl, .ctorAlt ciS jmpX rfl] : Array (Alt .impure)).size),
        SrcLJ R PJ c { CJ with jps := (jV, jpD.params.toList.map (fun p => CJ.isObj p.fvarId), own) :: CJ.jps }
          [(⟨jV, l, paramEnv fSrc [.obj, .obj] k, bindParams [] (declParams fSrc) [vx, vy], jpParams jpD, body,
            own, fun _ => 0, jpPre⟩ : JpC)]
          { paramEnv fSrc [.obj, .obj] k with jps := (paramEnv fSrc [.obj, .obj] k).jps.insert jV (l, [.obj]) }
          ((jV, .jp (bindParams [] (declParams fSrc) [vx, vy]) (jpParams jpD) body) ::
            bindParams [] (declParams fSrc) [vx, vy]) 1
          (#[.ctorAlt ciZ jmpY rfl, .ctorAlt ciS jmpX rfl] : Array (Alt .impure))[j].getCode := by
      intro j hj
      rcases j with _ | _ | j
      · exact jmpS_frag hey hρy hfy hρ hjx hownd hownE'
      · exact jmpS_frag hex hρx hfx hρ hjx hownd hownE'
      · have : j + 1 + 1 < 2 := hj
        omega
    have htags : ∀ (j k : Nat), ((#[.ctorAlt ciZ jmpY rfl, .ctorAlt ciS jmpX rfl] : Array (Alt .impure))[j]?.bind
        ctorTag?) = some k → k < 2 ^ 64 := by
      intro j k h
      rcases j with _ | _ | j
      · simp [ctorTag?, ciZ] at h; omega
      · simp [ctorTag?, ciS] at h; omega
      · simp at h
    rcases hx with rfl | ⟨v, rfl, hv⟩
    · exact .cases _ _ _ _ 1 (.mk `tobj (.const `tobj []) xV #[.ctorAlt ciZ jmpY rfl, .ctorAlt ciS jmpX rfl])
        _ ciZ [] [] jmpY (fun _ => _) (fun _ => 1) (fun _ => _) hexK hρxK htags rfl (halts 0 (by decide)) (fun j hj _ => halts j hj)
    · exact .cases _ _ _ _ 1 (.mk `tobj (.const `tobj []) xV #[.ctorAlt ciZ jmpY rfl, .ctorAlt ciS jmpX rfl])
        _ ciS [v] [] jmpX (fun _ => _) (fun _ => 1) (fun _ => _) hexK hρxK htags rfl (halts 1 (by decide)) (fun j hj _ => halts j hj)
  · -- the body of the join point: `return z`
    obtain ⟨v, rfl, hv⟩ := hpre
    obtain ⟨n0, rfl⟩ : ∃ n0, names = [n0] := by
      match names, hn with
      | [n0], _ => exact ⟨n0, rfl⟩
    refine .ret _ _ _ _ 0 zV n0 v ?_ ?_ hv
    · show (((paramEnv fSrc [.obj, .obj] k).vars).insert zV (n0, .obj))[zV]? = some (n0, .obj)
      simp
    · show IEnv.find? ((zV, v) :: bindParams [] (declParams fSrc) [vx, vy]) zV = some v
      rw [IEnv.find?_cons]; simp

/-- The pass's output, in the form of `rcDecl_eq`. -/
def fdS : Decl .impure := { fSrc with value := .code (altTail CJ (declParams fSrc) bodySrc) }

theorem fdS_eq : RC.rcDecl PJS fSrc true = fdS :=
  rcDecl_eq rfl (List.all_eq_true.1 cj_params_obj)

theorem fdS_self : hasSelfTail fdS.name (altTail CJ (declParams fSrc) bodySrc) = false := by
  decide +kernel

-- `compileDecl` emits a function for the pass's output.
#guard match PureVeir.Compiler.compileDecl PJ {} (RC.rcDecl PJS fSrc true) false with
  | .ok _ => true
  | .error _ => false

open Veir in
/-- **The compiled pass output with a join point, from the pass**: as `compileDecl_fJ`, with the
    `RCFragJ` derivation of the body given by `rcDecl_fragJ` from the source judgment
    `srcJ_frag` (budget `1`). -/
theorem compileDecl_fJS {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, c (sym "pg_inc") args m = runFuncCFG T c (fi + 4) incFnLit args m)
    (hdec : ∀ args m, c (sym "pg_dec") args m = runFuncCFG T c (fi + 6) decFnLit args m)
    (hfree : ∀ args m, c (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, c (sym "pg_alloc") a m = pgAlloc a m)
    {N : Bool} {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc}
    (hc : PureVeir.Compiler.compileDecl PJ ms fdS N = .ok (fn, ms')) (hN : N = false)
    {vx vy : IVal} (hx : vx = .ctor ciZ [] [] ∨ ∃ v, vx = .ctor ciS [v] [] ∧ IVal.FirstClass v)
    (hfy : IVal.FirstClass vy) {U : List CEnt} {as : List Nat} (hlenA : as.length = 2)
    (has : ∀ a ∈ as, a < 2 ^ 64) {m m₀ : MemoryState} {D : List Nat} {G : List CEnt}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < [vx, vy].length) (h2 : j < as.length), RObj R m₀ [vx, vy][j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx)) {Bk : Nat}
    (hb : total G (as ++ Tx) + (1 + Bk) < 2 ^ 32) (f : Nat) :
    OkOrFail (runFuncCFG T c f fn (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode PJ kf (bindParams [] (declParams fSrc) [vx, vy])
          (altTail CJ (declParams fSrc) bodySrc) = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 :=
  compileDecl_cntJ_correct (B := 1) hT8 hT hT16 hT64 hTp fi hinc hdec hfree hcall (d := fdS) rfl
    (tys := [.obj, .obj]) rfl (by simp) rfl fdS_self fRC_nodup hc hN
    (fun k => rcDecl_fragJ (P := PJS) (d := fSrc) (b := bodySrc) rfl (by simp) fRC_nodup
      (List.all_eq_true.1 cj_params_obj)
      (fun z hz => List.contains_iff_mem.1 (List.all_eq_true.1 cj_live z hz)) (srcJ_frag hx hfy k))
    rfl hlenA has hv hinv hgl hrel hch hcl hb f

end PureVeirTest.RCJoinEx
