module

public import PureVeir.Proof.ReuseInv.General
import all PureVeir.Compiler.RCReuse
import all PureVeir.Compiler.Emit
import all Init.Data.Repr

/-!
# The emitted reset and reuse are the literals for every shape

For every number of fields `n`, mask `M` and tag `t`, the emitters return the literals on which
`General.lean` proves the counting invariant: `resetMFn_eq` (`resetMFn P n M` is `resetMLitG`),
`resetFn_eq` (6c8e09c's unmasked `resetFn P n` is `resetMLitG` with the mask `0`) and `reuseFn_eq`
(`reuseFn P t n false` is `reuseLit t n`). The proofs execute the code generator `GenM`
symbolically: run lemmas of its primitives, `forIn_run`/`forIn_runL` for the loops over the fields,
and the folds `rmStep_fold`, `fill_fold`.
-/

@[expose] public section

namespace PureVeir.Proof

open PureVeir.Compiler

/-- A run of the code generator. -/
abbrev run3 {α : Type} (g : GenM α) (ctx : FnCtx) (st : FnState) (ms : ModState) :
    Except CompileError ((α × FnState) × ModState) :=
  ((g.run ctx).run st).run ms

theorem run3_bind {α β : Type} (x : GenM α) (f : α → GenM β) (ctx : FnCtx) (st : FnState)
    (ms : ModState) :
    run3 (x >>= f) ctx st ms = (run3 x ctx st ms).bind fun r => run3 (f r.1.1) ctx r.1.2 r.2 := rfl

theorem run3_pure {α : Type} (a : α) (ctx : FnCtx) (st : FnState) (ms : ModState) :
    run3 (pure a : GenM α) ctx st ms = .ok ((a, st), ms) := rfl

/-- **A loop of the generator**: if each step yields and transforms the state by `F k`, the loop
    over `ks` transforms it by the fold of `F`. -/
theorem forIn_run (ctx : FnCtx) (ms : ModState) (F : Nat → FnState → FnState)
    (body : Nat → PUnit → GenM (ForInStep PUnit))
    (hstep : ∀ k st, run3 (body k PUnit.unit) ctx st ms = .ok ((.yield PUnit.unit, F k st), ms)) :
    ∀ (ks : List Nat) (st : FnState),
      run3 (forIn ks PUnit.unit body) ctx st ms = .ok ((PUnit.unit, ks.foldl (fun s k => F k s) st), ms)
  | [], st => rfl
  | k :: ks, st => by
    rw [List.forIn_cons, run3_bind, hstep]
    exact forIn_run ctx ms F body hstep ks (F k st)

theorem x0_str : (toString "x" ++ toString (0 : Nat)) = "x0" := by simp only [toString]; rfl
theorem v1_str : (toString "v" ++ toString (1 : Nat)) = "v1" := by simp only [toString]; rfl
theorem c2_str : (toString "c" ++ toString (2 : Nat)) = "c2" := by simp only [toString]; rfl
theorem v3_str : (toString "v" ++ toString (3 : Nat)) = "v3" := by simp only [toString]; rfl

/-- The state change of one step of the loop over the fields in a path of `resetMFn`. -/
def rmStep (f : String) (b : Bool) (M : Nat) (x : String) (k : Nat) (st : FnState) : FnState :=
  if M.testBit k = b then
    { st with next := st.next + 3,
              ops := ((st.ops.push (MOp.gep s!"a{st.next}" x ((ctorObjOff k : Nat) : Int))).push
                (MOp.load s!"v{st.next + 1}" MTy.ptr s!"a{st.next}")).push
                (MOp.call s!"v{st.next + 2}" MTy.ptr f [(s!"v{st.next + 1}", MTy.ptr)]) }
  else st

theorem rmStep_fold (f : String) (b : Bool) (M : Nat) : ∀ (ks : List Nat) (st : FnState),
    ks.foldl (fun s k => rmStep f b M "x0" k s) st =
      { st with next := rmNext b M ks st.next, ops := st.ops ++ (rmOps f b M ks st.next).toArray }
  | [], st => by simp [rmNext, rmOps]
  | k :: ks, st => by
    rw [List.foldl_cons, rmStep_fold f b M ks]
    by_cases hb : M.testBit k = b
    · simp only [rmStep, hb, ite_true, rmNext, rmOps, ctorObjOff]
      congr 1
      apply Array.ext'
      simp
    · simp only [rmStep, hb, ite_false, rmNext, rmOps]

theorem loop_dec_run (ctx : FnCtx) (ms : ModState) (M : Nat) (x : String) (ks : List Nat)
    (st : FnState) :
    (((forIn ks PUnit.unit fun k (__s : PUnit) =>
        if (!M.testBit k) = true then do
          let w ← loadAt MTy.ptr x (ctorObjOff k)
          let r ← fresh
          emit (MOp.call r MTy.ptr "pg_dec" [(w, MTy.ptr)])
          pure (ForInStep.yield PUnit.unit)
        else pure (ForInStep.yield PUnit.unit) : GenM PUnit).run ctx).run st).run ms =
      .ok ((PUnit.unit, ks.foldl (fun s k => rmStep "pg_dec" false M x k s) st), ms) := by
  refine forIn_run ctx ms _ _ (fun k st => ?_) ks st
  by_cases hb : M.testBit k = false
  · have h8 : (ctorObjOff k == 0) = false := by simp [ctorObjOff]
    simp only [hb, Bool.not_false, ite_true, rmStep]
    simp only [run3, loadAt, at_, h8, fresh, emit]
    rfl
  · have hb' : M.testBit k = true := by simpa using hb
    simp only [hb', Bool.not_true, rmStep]
    rfl

theorem loop_inc_run (ctx : FnCtx) (ms : ModState) (M : Nat) (x : String) (ks : List Nat)
    (st : FnState) :
    (((forIn ks PUnit.unit fun k (__s : PUnit) =>
        if M.testBit k = true then do
          let w ← loadAt MTy.ptr x (ctorObjOff k)
          let r ← fresh
          emit (MOp.call r MTy.ptr "pg_inc" [(w, MTy.ptr)])
          pure (ForInStep.yield PUnit.unit)
        else pure (ForInStep.yield PUnit.unit) : GenM PUnit).run ctx).run st).run ms =
      .ok ((PUnit.unit, ks.foldl (fun s k => rmStep "pg_inc" true M x k s) st), ms) := by
  refine forIn_run ctx ms _ _ (fun k st => ?_) ks st
  by_cases hb : M.testBit k = true
  · have h8 : (ctorObjOff k == 0) = false := by simp [ctorObjOff]
    simp only [hb, ite_true, rmStep]
    simp only [run3, loadAt, at_, h8, fresh, emit]
    rfl
  · simp only [hb, rmStep]
    rfl

theorem range_size (n : Nat) : [:n].size = n := by
  simp [Std.Legacy.Range.size]

section prims
variable (ctx : FnCtx) (st : FnState) (ms : ModState)

theorem g_fresh_run (p : String) : (((fresh p).run ctx).run st).run ms =
    .ok ((s!"{p}{st.next}", { st with next := st.next + 1 }), ms) := rfl
theorem g_emit_run (o : MOp) : (((emit o).run ctx).run st).run ms =
    .ok (((), { st with ops := st.ops.push o }), ms) := rfl
theorem g_constI_run (w : Nat) (v : Int) : (((constI w v).run ctx).run st).run ms =
    .ok ((s!"c{st.next}",
      { st with next := st.next + 1, ops := st.ops.push (MOp.const s!"c{st.next}" (.i w) v) }), ms) :=
  rfl
theorem g_loadAt0_run (ty : MTy) (p : String) : (((loadAt ty p 0).run ctx).run st).run ms =
    .ok ((s!"v{st.next}",
      { st with next := st.next + 1, ops := st.ops.push (MOp.load s!"v{st.next}" ty p) }), ms) := rfl
theorem g_storeAt_run (v : String) (ty : MTy) (p : String) (off : Nat) (h : (off == 0) = false) :
    (((storeAt v ty p off).run ctx).run st).run ms =
    .ok (((),
      { st with next := st.next + 1,
                ops := (st.ops.push (MOp.gep s!"a{st.next}" p off)).push
                  (MOp.store v ty s!"a{st.next}") }), ms) := by
  simp only [storeAt, at_, h]; rfl
theorem g_terminate_run (t : MTerm) : (((terminate t).run ctx).run st).run ms =
    .ok (((),
      { st with blocks := st.blocks.push { label := st.cur, args := st.curArgs, ops := st.ops, term := t },
                ops := #[], cur := "dead", curArgs := [] }), ms) := rfl
theorem g_startBlock_run (l : String) (args : List MArg) :
    (((startBlock l args).run ctx).run st).run ms =
    .ok (((), { st with cur := l, curArgs := args, ops := #[] }), ms) := rfl
theorem g_boxConst_run (k : Nat) : (((boxConst k).run ctx).run st).run ms =
    .ok ((s!"v{st.next + 1}",
      { st with next := st.next + 2,
                ops := (st.ops.push (MOp.const s!"c{st.next}" (.i 64) (boxWord k))).push
                  (MOp.cast s!"v{st.next + 1}" "inttoptr" (.i 64) .ptr s!"c{st.next}") }), ms) := rfl

theorem push3 {α : Type} (l : List α) (a b c : α) :
    ((l.toArray.push a).push b).push c = (l ++ [a, b, c]).toArray := by
  apply Array.ext'; simp

theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

end prims

/-- **The emitted masked reset is the literal** for every number of fields and every mask. -/
theorem resetMFn_eq (P : PureVeir.Impure.IProg) (n M : Nat) :
    resetMFn P n M = .ok (resetMLitG (mangle (nameStr (RCB.resetMName n M))) n M) := by
  unfold resetMFn runFn
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size]
  simp only [ReaderT.run_bind, StateT.run_bind, g_fresh_run, g_emit_run, g_constI_run, g_loadAt0_run,
    g_storeAt_run _ _ _ _ _ _ _ (show (6 == 0) = false by decide), g_terminate_run, g_startBlock_run,
    g_boxConst_run, loop_dec_run, loop_inc_run, except_ok_bind]
  simp only [Nat.reduceAdd, x0_str, v1_str, c2_str, v3_str, rmStep_fold, ← List.range_eq_range']
  have hb0 : ((boxWord 0 : Nat) : Int) = 1 := by decide
  have h6 : ((6 : Nat) : Int) = 6 := rfl
  simp only [Nat.add_assoc, Nat.reduceAdd, Array.empty_append, hb0, h6, pure,
    Except.pure, except_ok_bind, resetMLitG, Except.ok.injEq, MFunc.mk.injEq, true_and, push3]
  rfl

theorem loop_dec0_run (ctx : FnCtx) (ms : ModState) (x : String) (ks : List Nat) (st : FnState) :
    (((forIn ks PUnit.unit fun k (__s : PUnit) => do
          let w ← loadAt MTy.ptr x (ctorObjOff k)
          let r ← fresh
          emit (MOp.call r MTy.ptr "pg_dec" [(w, MTy.ptr)])
          pure (ForInStep.yield PUnit.unit) : GenM PUnit).run ctx).run st).run ms =
      .ok ((PUnit.unit, ks.foldl (fun s k => rmStep "pg_dec" false 0 x k s) st), ms) := by
  refine forIn_run ctx ms _ _ (fun k st => ?_) ks st
  have h8 : (ctorObjOff k == 0) = false := by simp [ctorObjOff]
  simp only [rmStep, Nat.zero_testBit, ite_true]
  simp only [run3, loadAt, at_, h8, fresh, emit]
  rfl

/-- **6c8e09c's unmasked reset is the literal with the mask `0`** for every number of fields. -/
theorem resetFn_eq (P : PureVeir.Impure.IProg) (n : Nat) :
    resetFn P n = .ok (resetMLitG (mangle (nameStr (RCB.resetName n))) n 0) := by
  unfold resetFn runFn
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size]
  simp only [ReaderT.run_bind, StateT.run_bind, g_fresh_run, g_emit_run, g_constI_run, g_loadAt0_run,
    g_storeAt_run _ _ _ _ _ _ _ (show (6 == 0) = false by decide), g_terminate_run, g_startBlock_run,
    g_boxConst_run, loop_dec0_run, except_ok_bind]
  simp only [Nat.reduceAdd, x0_str, v1_str, c2_str, v3_str, rmStep_fold, ← List.range_eq_range']
  have hb0 : ((boxWord 0 : Nat) : Int) = 1 := by decide
  have h6 : ((6 : Nat) : Int) = 6 := rfl
  have hinc0 : ∀ c, rmOps "pg_inc" true 0 (List.range n) c = [] := by
    intro c
    generalize List.range n = ks
    induction ks generalizing c with
    | nil => rfl
    | cons k ks ih => simp [rmOps, ih]
  have hnext0 : ∀ c, rmNext true 0 (List.range n) c = c := by
    intro c
    generalize List.range n = ks
    induction ks generalizing c with
    | nil => rfl
    | cons k ks ih => simp [rmNext, ih]
  simp only [Nat.add_assoc, Nat.reduceAdd, Array.empty_append, hb0, h6, pure,
    Except.pure, except_ok_bind, resetMLitG, push3, hinc0,
    hnext0, List.nil_append]

/-! ## The emitted reuse -/

/-- **A loop of the generator over any list.** -/
theorem forIn_runL {α : Type} (ctx : FnCtx) (ms : ModState) (F : α → FnState → FnState)
    (body : α → PUnit → GenM (ForInStep PUnit))
    (hstep : ∀ a st, run3 (body a PUnit.unit) ctx st ms = .ok ((.yield PUnit.unit, F a st), ms)) :
    ∀ (ks : List α) (st : FnState),
      run3 (forIn ks PUnit.unit body) ctx st ms = .ok ((PUnit.unit, ks.foldl (fun s k => F k s) st), ms)
  | [], st => rfl
  | k :: ks, st => by
    rw [List.forIn_cons, run3_bind, hstep]
    exact forIn_runL ctx ms F body hstep ks (F k st)

theorem g_mapM_fresh_run (ctx : FnCtx) (ms : ModState) (p : String) {α : Type} :
    ∀ (l : List α) (st : FnState),
      (((l.mapM fun _ => fresh p).run ctx).run st).run ms =
        .ok (((List.range' st.next l.length).map fun k => s!"{p}{k}",
          { st with next := st.next + l.length }), ms)
  | [], st => rfl
  | a :: l, st => by
    rw [List.mapM_cons]
    have ih := g_mapM_fresh_run ctx ms p l { st with next := st.next + 1 }
    simp only [ReaderT.run_bind, StateT.run_bind, g_fresh_run, except_ok_bind, ih, ReaderT.run_pure,
      StateT.run_pure]
    simp only [List.length_cons, List.range'_succ, List.map_cons, Nat.add_assoc, Nat.add_comm 1]
    rfl

/-- The state change of one field store of the emitted reuse. -/
def fillStep (o : String) (x : String × Nat) (st : FnState) : FnState :=
  { st with next := st.next + 1,
            ops := (st.ops.push (MOp.gep s!"a{st.next}" o ((ctorObjOff x.2 : Nat) : Int))).push
              (MOp.store x.1 MTy.ptr s!"a{st.next}") }

theorem loop_fill_run (ctx : FnCtx) (ms : ModState) (o : String) (l : List (String × Nat))
    (st : FnState) :
    (((forIn l PUnit.unit fun x (__s : PUnit) => do
          storeAt x.fst MTy.ptr o (ctorObjOff x.snd)
          pure (ForInStep.yield PUnit.unit) : GenM PUnit).run ctx).run st).run ms =
      .ok ((PUnit.unit, l.foldl (fun s x => fillStep o x s) st), ms) := by
  refine forIn_runL ctx ms _ _ (fun x st => ?_) l st
  have h8 : (ctorObjOff x.2 == 0) = false := by simp [ctorObjOff]
  simp only [run3, storeAt, at_, h8, fresh, emit, fillStep]
  rfl

theorem zipIdx_xs (k0 : Nat) : ∀ m : Nat,
    ((List.range' (k0 + 1) m).map fun k => s!"x{k}").zipIdx k0 =
      (List.range' k0 m).map fun k => (s!"x{k + 1}", k)
  | 0 => rfl
  | m + 1 => by
    rw [List.range'_succ, List.map_cons, List.zipIdx_cons, List.range'_succ, List.map_cons,
      show k0 + 1 + 1 = (k0 + 1) + 1 from rfl, zipIdx_xs (k0 + 1) m]

theorem fill_fold (o : String) (j : Nat) : ∀ (m k0 : Nat) (st : FnState), st.next = j + k0 →
    ((List.range' k0 m).map fun k => (s!"x{k + 1}", k)).foldl (fun s x => fillStep o x s) st =
      { st with next := st.next + m,
                ops := st.ops ++ ((List.range' k0 m).flatMap (reuseStoreOps o j)).toArray }
  | 0, k0, st, _ => by simp
  | m + 1, k0, st, hst => by
    rw [List.range'_succ, List.map_cons, List.foldl_cons]
    rw [fill_fold o j m (k0 + 1) _ (by simp [fillStep, hst]; omega)]
    simp only [fillStep, List.flatMap_cons, reuseStoreOps, ctorObjOff, hst]
    congr 1
    · omega
    · apply Array.ext'; simp

theorem zipIdx_xs0 (m : Nat) :
    ((List.range' 1 m).map fun k => s!"x{k}").zipIdx = (List.range' 0 m).map fun k => (s!"x{k + 1}", k) :=
  zipIdx_xs 0 m

theorem fill_fold0 (o : String) (m : Nat) (st : FnState) :
    ((List.range' 0 m).map fun k => (s!"x{k + 1}", k)).foldl (fun s x => fillStep o x s) st =
      { st with next := st.next + m,
                ops := st.ops ++ ((List.range' 0 m).flatMap (reuseStoreOps o st.next)).toArray } :=
  fill_fold o st.next m 0 st (by simp)

theorem push_append2 {α : Type} (a b : α) (l : List α) : (#[].push a).push b ++ l.toArray =
    (a :: b :: l).toArray := by
  apply Array.ext'; simp

theorem push_append4 {α : Type} (a b c d : α) (l : List α) :
    ((((#[].push a).push b).push c).push d ++ l.toArray) = (a :: b :: c :: d :: l).toArray := by
  apply Array.ext'; simp

theorem reuseFn_eq (P : PureVeir.Impure.IProg) (t n : Nat) :
    reuseFn P t n false = .ok (reuseLit t n) := by
  unfold reuseFn runFn
  simp only [ReaderT.run_bind, StateT.run_bind, g_fresh_run, g_emit_run, g_constI_run,
    g_terminate_run, g_startBlock_run, except_ok_bind, g_mapM_fresh_run, Bool.false_eq_true, ite_false,
    loop_fill_run, List.length_range]
  simp only [Nat.reduceAdd, x0_str, ReaderT.run_pure, StateT.run_pure, zipIdx_xs0, fill_fold0]
  simp only [pure, Except.pure, except_ok_bind]
  have e7 : 1 + n + 1 + 1 + 1 + 1 + 1 + n = 2 * n + 6 := by omega
  have e6 : 1 + n + 1 + 1 + 1 + 1 + 1 = n + 6 := by omega
  have e5 : 1 + n + 1 + 1 + 1 + 1 = n + 5 := by omega
  have e4 : 1 + n + 1 + 1 + 1 = n + 4 := by omega
  have e3 : 1 + n + 1 + 1 = n + 3 := by omega
  have e2 : 1 + n + 1 = n + 2 := by omega
  have e1 : 1 + n = n + 1 := by omega
  have f3 : 2 * n + 6 + 1 + 1 + 1 = 2 * n + 9 := by omega
  have f2 : 2 * n + 6 + 1 + 1 = 2 * n + 8 := by omega
  have f1 : 2 * n + 6 + 1 = 2 * n + 7 := by omega
  simp only [e7]
  simp only [e6]
  simp only [e5]
  simp only [e4]
  simp only [e3]
  simp only [e2]
  simp only [e1]
  simp only [f3]
  simp only [f2]
  simp only [f1]
  simp only [reuseLit, reuseFill, reuseHW, x0_str, Except.ok.injEq, MFunc.mk.injEq, true_and,
    push_append2, push_append4, List.map_map, ← List.range_eq_range']
  refine ⟨by simp only [Function.comp_def]; rw [List.map_const', List.length_range], ?_⟩
  rfl

/-! ## The emitted functions keep the counting invariant -/

section
open Veir Veir.Data PureVeir.Impure
variable {T : MTy → TypeAttr} {call : CallOracle}

/-- **The function that `resetMFn` emits, on a unique object**, for every shape and mask. -/
theorem resetMFn_unique {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fd : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {P : IProg} {n M : Nat} {fn : MFunc} (hfn : resetMFn P n M = .ok fn)
    {U s t : List CEnt} {m : MemoryState} {Tk : List Nat} {g : CEnt}
    (h : CHeap U m (s ++ g :: t) (g.a :: Tk)) (h1 : refs (s ++ g :: t) (g.a :: Tk) g.a = 1)
    {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg ≠ 245)
    (hn : g.ws.length = n) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) fn #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m)
      fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat g.a⟩)] ∧ ∃ m₁ G', r.1 = m₁.popFrame m.depth ∧
        G'.Sublist (s ++ t) ∧ CHeap U m₁ G' (selK g M true (List.range n) ++ Tk) ∧ Token m₁ g := by
  rw [resetMFn_eq] at hfn
  cases hfn
  exact resetMLitG_unique hT8 hT hT16 hTp fd hdec hfree _ n M h h1 htg h245 hn f

/-- **The function that `resetMFn` emits, on a shared object**, for every shape and mask. -/
theorem resetMFn_shared {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fd : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {P : IProg} {n M : Nat} {fn : MFunc} (hfn : resetMFn P n M = .ok fn)
    {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {g : CEnt}
    (h : CHeap U m G (g.a :: Tk)) (hg : g ∈ G) (hcl : CClosed G (g.a :: Tk))
    {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg ≠ 245)
    (hb : total G (g.a :: Tk) + n < 2 ^ 32) (hn : g.ws.length = n)
    (h2 : refs G (g.a :: Tk) g.a ≠ 1) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) fn #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m)
      fun r => r.2 = #[.addr (.val (ptrAt 1))] ∧ ∃ m₁ G', r.1 = m₁.popFrame m.depth ∧
        G'.Sublist G ∧ CHeap U m₁ G' (selK g M true (List.range n) ++ Tk) := by
  rw [resetMFn_eq] at hfn
  cases hfn
  exact resetMLitG_shared hT8 hT hT16 hTp fi fd hinc hdec hfree _ n M h hg hcl htg h245 hb hn h2 f

/-- **The function that `reuseFn` emits, on the token of a unique reset**, for every tag below 245
    and every number of fields. -/
theorem reuseFn_inplace {P : IProg} {t : Nat} {ys : List Pointer} {fn : MFunc}
    (hfn : reuseFn P t ys.length false = .ok fn) {U G : List CEnt} {m : MemoryState}
    {Tk : List Nat} {g : CEnt} (ht : t < 245)
    (h : CHeap U m G (ys.map (·.address.toNat) ++ Tk)) (hgU : g ∈ U) (htok : Token m g)
    (hgG : ∀ e ∈ G, e.a ≠ g.a) (hT0 : Tk.count g.a = 0) (hws : ∀ e ∈ G, g.a ∉ e.ws)
    (hys : g.a ∉ ys.map (·.address.toNat)) (hlen : g.ws.length = ys.length) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) fn
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat g.a⟩) :: ys.map fun q => .addr (.val q)).toArray) m)
      fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat g.a⟩)] ∧ ∃ m₃, r.1 = m₃.popFrame m.depth ∧
        CHeap (reuseU U g (ys.map (·.address.toNat))) m₃
          ({ g with ws := ys.map (·.address.toNat) } :: G) (g.a :: Tk) := by
  rw [reuseFn_eq] at hfn
  cases hfn
  exact reuseLit_cheap ht h hgU htok hgG hT0 hws hys hlen f

/-- **The function that `reuseFn` emits, on a box** (the result of a shared reset), for every tag
    below 245 and number of fields below 256. -/
theorem reuseFn_fresh (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {P : IProg} {t : Nat} {ys : List Pointer} {fn : MFunc}
    (hfn : reuseFn P t ys.length false = .ok fn) {w : Nat} (ht : t < 245) (hn : ys.length < 256)
    (hodd : w % 2 = 1) (hw : w < 2 ^ 64) {U G : List CEnt} {m : MemoryState} {Tk : List Nat}
    (h : CHeap U m G (ys.map (·.address.toNat) ++ Tk))
    (hcl : CClosed G (ys.map (·.address.toNat) ++ Tk)) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) fn
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat w⟩) :: ys.map fun q => .addr (.val q)).toArray) m)
      fun r => ∃ (m₁ : MemoryState) (e : CEnt), r.1 = m₁.popFrame m.depth ∧
        r.2 = #[.addr (.val ⟨UInt64.ofNat e.a⟩)] ∧
        e.ws = ys.map (·.address.toNat) ∧ CHeap (e :: U) m₁ (e :: G) (e.a :: Tk) ∧
        CClosed (e :: G) (e.a :: Tk) ∧
        total (e :: G) (e.a :: Tk) = total G (ys.map (·.address.toNat) ++ Tk) + 1 := by
  rw [reuseFn_eq] at hfn
  cases hfn
  exact reuseLit_fresh_cheap hcall t ht hn hodd hw h hcl f

end

end PureVeir.Proof
