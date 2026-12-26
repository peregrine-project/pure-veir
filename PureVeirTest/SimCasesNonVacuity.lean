import PureVeirTest.SimNonVacuity

/-!
# Non-vacuity of `sim_cases_obj`

A synthetic `cases` with one constructor alternative, `cases x₀ with | LN.z => return x₀`, on
the parameter `x₀` (register `x0`) bound to `LN.z` (`lean_box 0`, pointer `1`). `sim_cases_obj`
is applied with every hypothesis discharged: the emitter succeeds (`genCode_cases1`,
`cases1Gen_run`, `genCode_ok` for the alternative), the labels resolve in the generated block
list, the memory has no object (so the alignment premise is vacuous) and satisfies `HeapInv`.
The heap-object path (tag byte of a header) is exercised by `#eval` only: the discriminant is the
`LN.s LN.z` object built by the compiled `n1._closed_0`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.SimCasesNonVacuity

open PureVeirTest.SimNonVacuity

def casesBody (ci : CtorInfo) : Code .impure :=
  .cases (.mk `PureVeirTest.Regress.lcnf.More.LN tobj (fv 0) #[.ctorAlt ci (.return (fv 0))])

def env0 : PureVeir.Compiler.Env := { vars := (∅ : Std.HashMap FVarId (String × RTy)).insert (fv 0) ("x0", .obj) }

def ctx0 : FnCtx :=
  { prog := Pg0, self := `PureVeirTest.cases0, selfParams := [.obj], selfRet := .obj, loop := none }

def fs0 : FnState := { next := 1, curArgs := [("x0", .ptr)] }

def ρ0 : IEnv := [(fv 0, .ctor ciZ [] [])]

def regs0 : Regs := Regs.set (fun _ => none) "x0" (.addr (.val ⟨1⟩))

def m0 : MemoryState := { MemoryState.empty with heapLimit := 2 ^ 32 }

theorem env0_var : env0.vars[fv 0]? = some ("x0", .obj) := by simp [env0]

theorem env0_var_inv {x : FVarId} {s : String} {t : RTy} (h : env0.vars[x]? = some (s, t)) :
    x = fv 0 ∧ s = "x0" ∧ t = .obj := by
  simp only [env0, Std.HashMap.getElem?_insert] at h
  split at h
  · rename_i hx; simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨(fvarId_eq_of_beq hx).symm, h.1.symm, h.2.symm⟩
  · simp at h

theorem ρ0_find {x : FVarId} {v : IVal} (h : ρ0.find? x = some v) :
    x = fv 0 ∧ v = .ctor ciZ [] [] := by
  simp only [ρ0, IEnv.find?, List.find?_cons, List.find?_nil] at h
  split at h
  · rename_i hx; simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨(fvarId_eq_of_beq hx).symm, h.symm⟩
  · simp at h

theorem cases0_eval : evalCode Pg0 2 ρ0 (casesBody ciZ) = .ok (.ctor ciZ [] []) := by
  rfl

theorem cases0_gen : ∃ fs' ms', (genCode env0 (casesBody ciZ)) ctx0 fs0 {} = .ok (((), fs'), ms') := by
  have hok := genCode_ok (ctx := ctx0) (Pg := Pg0) rfl rfl rfl (.ret (fv 0)) (env := env0)
    (fun x s t h => (env0_var_inv h).2.2) (.ret _ _ (by simp [env0_var]))
  obtain ⟨a, fs₂, ms₂, h⟩ := hok (altState "x0" ciZ.cidx fs0) {}
  refine ⟨dfltState fs0.next fs₂, ms₂, ?_⟩
  rw [casesBody, genCode_cases1, cases1Gen_run env0_var, h]
  rfl

/-- Non-vacuity: `sim_cases_obj` with every hypothesis discharged. The emitter succeeds;
    the generated blocks, run from the first block on the boxed `LN.z`, fail or return a value
    realising `LN.z`. -/
theorem cases0_sim : ∃ fs' ms', (genCode env0 (casesBody ciZ)) ctx0 fs0 {} = .ok (((), fs'), ms') ∧
    ∀ f, OkOrFail (runFrom Tm callA fs'.blocks.toList (f + 4) (tagOps "x0" 1)
      (firstBlock "x0" fs0).term regs0 m0) fun s => CodePost R0 m0 (.ctor ciZ [] []) s.1 s.2 := by
  obtain ⟨fs', ms', hg⟩ := cases0_gen
  refine ⟨fs', ms', hg, fun f => ?_⟩
  obtain ⟨altB, hbl, hlab, hrun⟩ := sim_cases_obj (ctx := ctx0) (T := Tm) (call := callA) (R := R0)
    (pa := default) rfl (fun a m => by simp [callA]) rfl rfl rfl 1
    (fun g d hd => by simp [ObjSig, ctx0, Pg0] at hd) (sg := .signless) rfl (.ret (fv 0))
    (fun x s t h => (env0_var_inv h).2.2) env0_var (ρ := ρ0) (w := .ctor ciZ [] []) (kf := 1)
    (Nat.le_refl 1) (fun v hv => ⟨ciZ, [], [], (ρ0_find hv).2⟩) fs0 {} fs' ms' hg
  have hbs : fs'.blocks.toList = [firstBlock "x0" fs0, scBlock 1, obBlock "x0" 1, tagBlock 1 0, altB,
      dfltBlock 1] := by
    rw [hbl]; rfl
  refine hrun fs'.blocks.toList ?_ regs0 m0 ?_ ?_ ?_ (heapInv_empty _) ?_ cases0_eval f
  · rw [hbs]
    have e1 : ("entry" == nm "sc" 5) = false := by decide
    have e2 : ("entry" == nm "ob" 6) = false := by decide
    have e3 : ("entry" == nm "tag" 7) = false := by decide
    have e4 : ("entry" == nm "alt" 13) = false := by decide
    have e5 : (nm "sc" 5 == nm "ob" 6) = false := by decide
    have e6 : (nm "sc" 5 == nm "tag" 7) = false := by decide
    have e7 : (nm "sc" 5 == nm "alt" 13) = false := by decide
    have e8 : (nm "ob" 6 == nm "tag" 7) = false := by decide
    have e9 : (nm "ob" 6 == nm "alt" 13) = false := by decide
    have e10 : (nm "tag" 7 == nm "alt" 13) = false := by decide
    simp only [blockOf, List.find?_cons, hlab, firstBlock, scBlock, obBlock, tagBlock, fs0, e1, e2,
      e3, e4, e5, e6, e7, e8, e9, e10, beq_self_eq_true, Nat.reduceAdd]
    simp [ciZ]
  · intro x v hv _
    obtain ⟨rfl, rfl⟩ := ρ0_find hv
    refine ⟨"x0", .obj, .addr (.val ⟨1⟩), env0_var, by simp [regs0], ?_⟩
    show RObj R0 m0 (.ctor ciZ [] []) (1 : UInt64).toNat
    exact RObj_ctorN.mpr (.inl ⟨rfl, rfl, rfl, rfl, rfl, by decide, rfl⟩)
  · intro x s t h
    obtain ⟨-, rfl, -⟩ := env0_var_inv h
    exact ⟨"x", 0, by simp [DigitFree], by decide, rfl⟩
  · intro x v hv
    obtain ⟨-, rfl⟩ := ρ0_find hv
    trivial
  · intro q t o h
    obtain ⟨-, -, ⟨-, hh, -⟩, -⟩ := h
    obtain ⟨ob, hob, -, -, -, h2, -⟩ := hh
    simp only [m0, MemoryState.empty, Array.mem_def, List.mem_singleton] at hob
    subst hob
    simp at h2

/-! ## Runs of the generated blocks -/

/-- Generate `cases x₀ with | ci => return x₀`, run it from the first block with `x0` the pointer
    `p` in memory `m`, and read the result back as `v`. -/
def casesRun (ci : CtorInfo) (p : Nat) (m : MemoryState) (v : IVal) : String :=
  match (genCode env0 (casesBody ci)) ctx0 fs0 {} with
  | .error e => s!"compile error: {e}"
  | .ok (((), fs'), _) =>
    let regs := Regs.set (fun _ => none) "x0" (.addr (.val ⟨UInt64.ofNat p⟩))
    let labels := fs'.blocks.toList.map (·.label)
    match runFrom Tm callA fs'.blocks.toList 10 (tagOps "x0" 1) (firstBlock "x0" fs0).term regs m with
    | .ok (.addr (.val q), m') =>
      match PureVeirTest.VeirCheck.relObj default m' v q.address.toNat with
      | .ok () => s!"blocks {labels}: ok, pointer {q.address.toNat} realises {v.fmt.pretty}"
      | .error e => s!"blocks {labels}: ok, but {e}"
    | .ok _ => s!"blocks {labels}: ok, unexpected result"
    | .ub _ => s!"blocks {labels}: ub"
    | .fail _ => s!"blocks {labels}: fail"

/-- The memory after the compiled `n1._closed_0`, and the pointer to its `LN.s LN.z` object. -/
def n1Mem : Option (MemoryState × Nat) :=
  match PureVeir.Compiler.compileDecl Pg0 {} n1c0 with
  | .ok (fn, _) =>
    match runFunc Tm callA fn #[] { MemoryState.empty with heapLimit := 2 ^ 32 } with
    | .ok (m, #[.addr (.val q)]) => some (m, q.address.toNat)
    | _ => none
  | .error _ => none

def heapRun (ci : CtorInfo) (v : IVal) : String :=
  match n1Mem with
  | some (m, q) => s!"discriminant at {q}: " ++ casesRun ci q m v
  | none => "n1._closed_0 did not run"

-- The boxed path (`sc` block): `LN.z` is the pointer `1`.
/-- info: "blocks [entry, sc5, ob6, tag7, alt13, dflt14]: ok, pointer 1 realises PureVeirTest.Regress.lcnf.More.LN.z" -/
#guard_msgs in
#eval casesRun ciZ 1 m0 (.ctor ciZ [] [])

-- The heap path (`ob` block, tag byte of the header): the `LN.s LN.z` object.
/--
info: "discriminant at 65536: blocks [entry, sc5, ob6, tag7, alt13, dflt14]: ok, pointer 65536 realises (PureVeirTest.Regress.lcnf.More.LN.s PureVeirTest.Regress.lcnf.More.LN.z)"
-/
#guard_msgs in
#eval heapRun ciS (.ctor ciS [.ctor ciZ [] []] [])

-- A tag that matches no alternative: the default block, `unreachable`.
/-- info: "discriminant at 65536: blocks [entry, sc5, ob6, tag7, alt13, dflt14]: ub" -/
#guard_msgs in
#eval heapRun ciZ (.ctor ciZ [] [])

/-! ## A corpus declaration with constructors and projections: `More.Pt.swap`

`def Pt.swap p : obj := cases p : obj | Pt.mk => let x := oproj[0] p; let y := oproj[1] p;
let _x.1 := ctor_0[Pt.mk] y x; return _x.1` (`#lambda_pure PureVeirTest.Regress.lcnf.More.Pt.swap`). -/

def ciPt : CtorInfo :=
  { name := `PureVeirTest.Regress.lcnf.More.Pt.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }

def ptP : Param .impure := { fvarId := fv 0, binderName := `p, type := objE, borrow := false }

def ptAlt : Code .impure :=
  .let (letX 1 (.oproj 0 (fv 0))) <|
  .let (letX 2 (.oproj 1 (fv 0))) <|
  .let (letX 3 (.ctor ciPt #[.fvar (fv 2), .fvar (fv 1)])) <|
  .return (fv 3)

def ptBody : Code .impure :=
  .cases (.mk `PureVeirTest.Regress.lcnf.More.Pt objE (fv 0) #[.ctorAlt ciPt ptAlt])

def ptswap : Decl .impure :=
  { name := `PureVeirTest.Regress.lcnf.More.Pt.swap, levelParams := [], type := objE,
    params := #[ptP], value := .code ptBody, inlineAttr? := none }

theorem ptAlt_straight : Straight Pg0 ptAlt :=
  .let _ _ (.oproj _ _) rfl (.let _ _ (.oproj _ _) rfl
    (.let _ _ (.ctor _ _ (by decide) (by decide) (by decide) (by decide)) rfl (.ret _)))

theorem ptswap_noSelfTail : hasSelfTail ptswap.name ptBody = false := by
  simp only [hasSelfTail, ptBody]
  rw [Array.any_eq_false]
  intro i hi
  obtain rfl : i = 0 := by simp [Cases.alts] at hi; omega
  simp [Cases.alts, Alt.getCode, ptAlt, hasSelfTail, letX]

theorem ptAlt_scoped :
    CodeScoped (PureVeir.Compiler.Env.mk ((∅ : Std.HashMap FVarId (String × RTy)).insert ptP.fvarId
      (toString "x" ++ toString 0, .obj)) {} {}) ptAlt := by
  refine .let _ _ _ (by simp [LetScoped, letX, ptP]) fun r1 e1 h1 => ?_
  refine .let _ _ _ (by simp [LetScoped, letX, ptP, h1, fv]) fun r2 e2 h2 => ?_
  refine .let _ _ _ ⟨rfl, fun a ha => ?_⟩ fun r3 e3 h3 => ?_
  · simp at ha
    rcases ha with rfl | rfl <;> simp [ArgScoped, h2, h1, letX, fv]
  · exact .ret _ _ (by simp [h3, letX])

theorem ptswap_eval (v1 v2 : IVal) :
    evalCode Pg0 5 [(fv 0, .ctor ciPt [v1, v2] [])] ptBody = .ok (.ctor ciPt [v2, v1] []) := by
  rfl

/-- Constructors and projections: `More.Pt.swap`. `compileDecl` succeeds;
    the compiled function (six blocks), run by `runFuncCFG` on a pointer realising `Pt.mk v₁ v₂`
    in a memory with `HeapInv` whose headers are at even, non-null addresses, fails or returns a
    pointer realising `Pt.mk v₂ v₁`. -/
theorem ptswap_sim : ∃ fn ms', PureVeir.Compiler.compileDecl Pg0 {} ptswap = .ok (fn, ms') ∧
    ∀ (m : MemoryState) (a0 : RuntimeValue) (v1 v2 : IVal), HeapInv m →
      (∀ q t o, HeaderAt m q t o → q % 2 = 0 ∧ q ≠ 0) →
      Rv R0 m .obj (.ctor ciPt [v1, v2] []) a0 → ∀ f,
      OkOrFail (runFuncCFG Tm callA (f + 4) fn #[a0] m) fun r => Extends m r.1 ∧ HeapInv r.1 ∧
        ∃ rv, r.2 = #[rv] ∧ Rv R0 r.1 .obj (.ctor ciPt [v2, v1] []) rv := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_cases_ok (Pg := Pg0) (ms := {}) (d := ptswap) (p0 := ptP)
    rfl rfl ptAlt_straight ptswap_noSelfTail rfl rfl ptAlt_scoped
  refine ⟨fn, ms', hc, fun m a0 v1 v2 hinv hal hrel f => ?_⟩
  exact compileDecl_cases_correct (T := Tm) (call := callA) (R := R0) (pa := default) rfl
    (fun a m => by simp [callA]) (sg := .signless) rfl (d := ptswap) (p0 := ptP) rfl rfl
    ptAlt_straight ptswap_noSelfTail rfl rfl hc hrel ⟨_, _, _, rfl⟩ hinv hal
    (ptswap_eval v1 v2) (fun g d hd => by simp [ObjSig, Pg0] at hd) f

/-- info: "PureVeirTest.Regress.lcnf.More.Pt.swap: same module (5498 characters)" -/
#guard_msgs in
#eval transcriptionCheck `PureVeirTest.Regress.lcnf.More.Pt.swap ptswap

/-- A closed declaration building `Pt.mk LN.z (LN.s LN.z)` (synthetic), to make an argument. -/
def mkPtBody : Code .impure :=
  .let (letX 1 (.ctor ciZ #[])) <|
  .let (letX 2 (.ctor ciS #[.fvar (fv 1)])) <|
  .let (letX 3 (.ctor ciPt #[.fvar (fv 1), .fvar (fv 2)])) <|
  .return (fv 3)

def mkPt : Decl .impure := decl0 `PureVeirTest.mkPt mkPtBody

/-- Run `mkPt` by `runFunc`, then the compiled `Pt.swap` by `runFuncCFG` on its result. -/
def ptswapRun : String :=
  match PureVeir.Compiler.compileDecl Pg0 {} mkPt, PureVeir.Compiler.compileDecl Pg0 {} ptswap with
  | .ok (fm, _), .ok (fs, _) =>
    match runFunc Tm callA fm #[] { MemoryState.empty with heapLimit := 2 ^ 32 } with
    | .ok (m, #[a]) =>
      match runFuncCFG Tm callA 10 fs #[a] m with
      | .ok (m', #[.addr (.val q)]) =>
        let v : IVal := .ctor ciPt [.ctor ciS [.ctor ciZ [] []] [], .ctor ciZ [] []] []
        match PureVeirTest.VeirCheck.relObj default m' v q.address.toNat with
        | .ok () => s!"{fs.blocks.length} blocks: ok, pointer {q.address.toNat} realises {v.fmt.pretty}"
        | .error e => s!"ok, but {e}"
      | .ok _ => "unexpected result"
      | .ub _ => "ub"
      | .fail _ => "fail"
    | _ => "mkPt did not run"
  | _, _ => "compile error"

/--
info: "6 blocks: ok, pointer 65600 realises (PureVeirTest.Regress.lcnf.More.Pt.mk (PureVeirTest.Regress.lcnf.More.LN.s PureVeirTest.Regress.lcnf.More.LN.z) PureVeirTest.Regress.lcnf.More.LN.z)"
-/
#guard_msgs in
#eval ptswapRun

/--
info: swap_t: agree: (PureVeirTest.Regress.lcnf.More.Pt.mk (PureVeirTest.Regress.lcnf.More.LN.s (Pure …
total 1: agree 1
-/
#guard_msgs in
#veir_check PureVeirTest.Regress.lcnf.More.swap_t

end PureVeirTest.SimCasesNonVacuity
