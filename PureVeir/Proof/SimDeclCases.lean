module

public import PureVeir.Proof.SimCases
public import PureVeir.Proof.SimDecl
public import PureVeir.Proof.GenOk
import all Veir.Interpreter.Memory

/-!
# `compileDecl` for a body that is a `cases` with one constructor alternative

A declaration with one object parameter whose body is `cases` on it with one constructor
alternative, the alternative straight-line (the form of a structure function such as
`More.Pt.swap`). The compiled function has six blocks; it is run by `runFuncCFG`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

theorem compileDecl_cases_correct {R : RtCtx} [NoKinds R] {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {p0 : Param .impure} {tn : Name}
    {rt : Expr} {i : CtorInfo} {code : Code .impure}
    (hbody : d.value = .code (.cases (.mk tn rt p0.fvarId #[.ctorAlt i code])))
    (hp0 : d.params = #[p0]) (hS : Straight Pg code)
    (hself : hasSelfTail d.name (.cases (.mk tn rt p0.fvarId #[.ctorAlt i code])) = false)
    (hpt : rtyOf p0.type = .ok .obj) (hr : rtyOf d.type = .ok .obj)
    (hc : Compiler.compileDecl Pg ms d = .ok (fn, ms'))
    {v0 : IVal} {a0 : RuntimeValue} {m : MemoryState} {w : IVal} {kf : Nat}
    (hrel : Rv R m .obj v0 a0) (hctor : ∃ ci os sc, v0 = .ctor ci os sc) (hinv : HeapInv m)
    (hal : ∀ q t o, HeaderAt m q t o → q % 2 = 0 ∧ q ≠ 0)
    (hsrc : evalCode Pg (kf + 1) [(p0.fvarId, v0)] (.cases (.mk tn rt p0.fvarId #[.ctorAlt i code])) =
      .ok w)
    (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < kf → CallSpec R Pg call g k) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 4) fn #[a0] m)
      fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 .obj w rv := by
  unfold Compiler.compileDecl at hc
  simp only [hbody, hp0, hr, hself, Bool.false_eq_true, ite_false, runFn, List.toList_toArray,
    List.mapM_cons, List.mapM_nil, hpt] at hc
  simp only [bind, Except.bind, pure, Except.pure] at hc
  split at hc
  · cases hc
  rename_i res hres
  simp only [Except.ok.injEq, Prod.mk.injEq] at hc
  obtain ⟨rfl, -⟩ := hc
  split at hres
  · cases hres
  rename_i v0 hv0
  simp only [Except.ok.injEq] at hres
  subst hres
  obtain ⟨⟨u, fs'⟩, ms''⟩ := v0
  have hm : (List.mapM (fun _ => fresh "x") [RTy.obj] : GenM (List String))
      { prog := Pg, self := d.name, selfParams := [RTy.obj], selfRet := RTy.obj, loop := none }
      { curArgs := (List.map (fun k => toString "x" ++ toString k) (List.range [RTy.obj].length)).zip
                (List.map RTy.mty [RTy.obj]) } ms =
      .ok (([s!"x{0}"], { next := 1, curArgs := (List.map (fun k => toString "x" ++ toString k)
        (List.range [RTy.obj].length)).zip (List.map RTy.mty [RTy.obj]) }), ms) := rfl
  have hg := (run_bind_ok hm).symm.trans hv0
  simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil] at hg
  -- the environment of the body and the source environment
  have hfind : ∀ {y : FVarId} {v : IVal}, IEnv.find? [(p0.fvarId, v0)] y = some v →
      y = p0.fvarId ∧ v = v0 := by
    intro y v h
    simp only [IEnv.find?, List.find?_cons, List.find?_nil] at h
    split at h
    · rename_i hy; simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨(fvarId_eq_of_beq hy).symm, h.symm⟩
    · simp at h
  have hvar : ∀ {y : FVarId} {s : String} {t : RTy},
      ((∅ : Std.HashMap FVarId (String × RTy)).insert p0.fvarId (toString "x" ++ toString 0, .obj))[y]? =
        some (s, t) → s = toString "x" ++ toString 0 ∧ t = .obj := by
    intro y s t h
    simp only [Std.HashMap.getElem?_insert] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
    · simp at h
  have henv : ((∅ : Std.HashMap FVarId (String × RTy)).insert p0.fvarId
      (toString "x" ++ toString 0, .obj))[p0.fvarId]? = some (toString "x" ++ toString 0, .obj) := by
    simp
  obtain ⟨altB, hbl, hlab, hrun⟩ := sim_cases_obj hT hcall rfl rfl rfl kf hcs hT8 hS
    (fun y s t h => (hvar h).2) henv (ρ := [(p0.fvarId, v0)]) (w := w) (kf := kf) (Nat.le_refl _)
    (fun v hv => by obtain ⟨-, rfl⟩ := hfind hv; exact hctor) _ _ _ _ hg
  -- the blocks of the function
  simp only [List.length_cons, List.length_nil, List.range_one, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbl hrun
  have hbs : fs'.blocks.toList = [firstBlock (toString "x" ++ toString 0)
      { next := 1, curArgs := [(toString "x" ++ toString 0, RTy.mty .obj)] }, scBlock 1,
      obBlock (toString "x" ++ toString 0) 1, tagBlock 1 i.cidx, altB, dfltBlock 1] := by
    rw [hbl]; rfl
  have hres : blockOf fs'.blocks.toList (nm "sc" (1 + 4)) = some (scBlock 1) ∧
      blockOf fs'.blocks.toList (nm "ob" (1 + 5)) = some (obBlock (toString "x" ++ toString 0) 1) ∧
      blockOf fs'.blocks.toList (nm "tag" (1 + 6)) = some (tagBlock 1 i.cidx) ∧
      blockOf fs'.blocks.toList (nm "alt" (1 + 12)) = some altB := by
    rw [hbs]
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
    simp only [blockOf, List.find?_cons, hlab, firstBlock, scBlock, obBlock, tagBlock, e1, e2,
      e3, e4, e5, e6, e7, e8, e9, e10, beq_self_eq_true, Nat.reduceAdd]
    simp
  -- the run
  have hext1 : Extends m { m with depth := m.depth + 1 } := extends_depth m _
  have hinv1 : HeapInv { m with depth := m.depth + 1 } := heapInv_depth hinv _
  let regs0 : Regs := Regs.set (fun _ => none) (toString "x" ++ toString 0) a0
  have hrun' := hrun fs'.blocks.toList hres regs0 { m with depth := m.depth + 1 }
    (fun y v hy _ => by
      obtain ⟨rfl, rfl⟩ := hfind hy
      exact ⟨_, _, a0, henv, by simp [regs0], Rv_mono_ext hext1 hrel⟩)
    (fun y s t hy => by
      obtain ⟨rfl, -⟩ := hvar hy
      exact ⟨"x", 0, digitFree_x, by omega, rfl⟩)
    (fun y v hy => by obtain ⟨-, rfl⟩ := hfind hy; exact hrel.firstClass)
    hinv1 hal hsrc f
  simp only [runFuncCFG, hbs]
  have hb0 : bindArgs (firstBlock (toString "x" ++ toString 0)
      { next := 1, curArgs := [(toString "x" ++ toString 0, RTy.obj.mty)] }).args [a0] = some regs0 := rfl
  have hops : (firstBlock (toString "x" ++ toString 0)
      { next := 1, curArgs := [(toString "x" ++ toString 0, RTy.obj.mty)] }).ops.toList =
      tagOps (toString "x" ++ toString 0) 1 := by simp [firstBlock]
  rw [hb0]
  simp only [hops, ← hbs]
  refine hrun'.bind fun s ⟨hext, hinv', hrel'⟩ => ?_
  exact OkOrFail.ok ⟨(hext1.trans hext).trans (extends_popFrame _ _), heapInv_popFrame hinv' _,
    s.1, rfl, Rv_mono_ext (extends_popFrame _ _) hrel'⟩

/-- Progress: `compileDecl` succeeds on such a declaration when the alternative is scoped. -/
theorem compileDecl_cases_ok {Pg : IProg} {ms : ModState} {d : Decl .impure} {p0 : Param .impure}
    {tn : Name} {rt : Expr} {i : CtorInfo} {code : Code .impure}
    (hbody : d.value = .code (.cases (.mk tn rt p0.fvarId #[.ctorAlt i code])))
    (hp0 : d.params = #[p0]) (hS : Straight Pg code)
    (hself : hasSelfTail d.name (.cases (.mk tn rt p0.fvarId #[.ctorAlt i code])) = false)
    (hpt : rtyOf p0.type = .ok .obj) (hr : rtyOf d.type = .ok .obj)
    (hsc : CodeScoped (Compiler.Env.mk ((∅ : Std.HashMap FVarId (String × RTy)).insert p0.fvarId
      (toString "x" ++ toString 0, .obj)) {} {}) code) :
    ∃ fn ms', Compiler.compileDecl Pg ms d = .ok (fn, ms') := by
  have hvar : ∀ {y : FVarId} {s : String} {t : RTy},
      ((∅ : Std.HashMap FVarId (String × RTy)).insert p0.fvarId (toString "x" ++ toString 0, .obj))[y]? =
        some (s, t) → t = .obj := by
    intro y s t h
    simp only [Std.HashMap.getElem?_insert] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
    · simp at h
  have henv : ((∅ : Std.HashMap FVarId (String × RTy)).insert p0.fvarId
      (toString "x" ++ toString 0, .obj))[p0.fvarId]? = some (toString "x" ++ toString 0, .obj) := by
    simp
  let ctx1 : FnCtx := { prog := Pg, self := d.name, selfParams := [RTy.obj], selfRet := RTy.obj, loop := none }
  let fsI : FnState := { curArgs := (List.map (fun k => toString "x" ++ toString k) (List.range [RTy.obj].length)).zip (List.map RTy.mty [RTy.obj]) }
  obtain ⟨u, fs₂, ms₂, h⟩ := genCode_ok (ctx := ctx1) (Pg := Pg) rfl rfl rfl hS
    (fun y s t h => hvar h) hsc (altState (toString "x" ++ toString 0) i.cidx { fsI with next := 1 }) ms
  have hm : (List.mapM (fun _ => fresh "x") [RTy.obj] : GenM (List String)) ctx1 fsI ms =
      .ok (([s!"x{0}"], { fsI with next := 1 }), ms) := rfl
  have hg := run_bind_ok (k := fun names => genCode (Compiler.Env.mk (List.foldl
      (fun m x => m.insert x.fst.fvarId x.snd) ∅ ([p0].zip (names.zip [RTy.obj]))) {} {})
      (.cases (.mk tn rt p0.fvarId #[.ctorAlt i code]))) hm
  simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil] at hg
  rw [genCode_cases1, cases1Gen_run henv, h] at hg
  unfold Compiler.compileDecl
  simp only [hbody, hp0, hr, hself, Bool.false_eq_true, ite_false, runFn, List.toList_toArray,
    List.mapM_cons, List.mapM_nil, hpt]
  simp only [bind, Except.bind, pure, Except.pure]
  split
  · rename_i e he
    split at he
    · rename_i err herr
      exact absurd (hg.symm.trans herr) (by simp [Except.bind])
    · cases he
  · exact ⟨_, _, rfl⟩

end PureVeir.Proof
