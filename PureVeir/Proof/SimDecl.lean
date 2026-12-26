module

public import PureVeir.Proof.SimBlock
import all Veir.Interpreter.Memory

/-!
# The compiled function of a declaration

`compileDecl_correct`: for a declaration whose body is straight-line code (`Straight`) with object
parameters and result and without a self tail call, the function that `compileDecl` produces,
run by `runFunc` (one frame deeper, the parameters bound to the arguments, the operations, the
returned value, the frame popped) on arguments related to the λpure argument values, fails or
returns one value related to the value that `evalCode` gives for the body, in an extended memory.

The step from `runFunc` to VeIR's `interpretSym` of the parsed module is the open hypothesis
`FuncLink`, stated per function of the compiled module.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- The names `fresh "x"` makes for the parameters. -/
theorem Triple.freshList {α : Type} (l : List α) (Q : List String → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (l.mapM fun _ => PureVeir.Compiler.fresh "x")
      (fun n r m => Q ((List.range' n l.length).map (nm "x")) (n + l.length) r m) Q := by
  induction l generalizing Q with
  | nil =>
    simp only [List.mapM_nil, List.length_nil, List.range'_zero, List.map_nil, Nat.add_zero]
    exact Triple.pure [] Q
  | cons a l ih =>
    simp only [List.mapM_cons]
    refine Triple.conseq (Triple.bind (Triple.fresh _) fun s =>
      Triple.bind (ih _) fun ss => Triple.pure (s :: ss) Q) ?_ (fun _ _ _ _ h => h)
    intro n r m h
    simp only [List.length_cons, List.range'_succ, List.map_cons] at h
    rw [show n + 1 + l.length = n + (l.length + 1) by omega]
    exact h


/-- The registers of the entry block: parameter `x(k+j)` holds argument `j`. -/
theorem bindArgs_names : ∀ (n k : Nat) (ts : List MTy) (args : List RuntimeValue),
    ts.length = n → args.length = n →
    ∃ regs, bindArgs (((List.range' k n).map (nm "x")).zip ts) args = some regs ∧
      ∀ j (hj : j < n), regs (nm "x" (k + j)) = args[j]?
  | 0, k, [], [], _, _ => ⟨fun _ => none, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, k, t :: ts, a :: args, hts, hargs => by
    obtain ⟨regs, hb, hr⟩ := bindArgs_names n (k + 1) ts args (by simpa using hts)
      (by simpa using hargs)
    refine ⟨regs.set (nm "x" k) a, ?_, fun j hj => ?_⟩
    · simp only [List.range'_succ, List.map_cons, List.zip_cons_cons, bindArgs, hb,
        Option.map_some]
    · cases j with
      | zero => simp
      | succ j =>
        have hne : nm "x" (k + (j + 1)) ≠ nm "x" k := fun he => by
          have := fresh_ne digitFree_x digitFree_x he; omega
        rw [Regs.set_other _ _ hne, show k + (j + 1) = k + 1 + j by omega, hr j (by omega)]
        simp

/-- The fold of `compileDecl` that binds the parameters. -/
def foldVars (l : List (Param .impure × (String × RTy))) (M : Std.HashMap FVarId (String × RTy)) :
    Std.HashMap FVarId (String × RTy) :=
  l.foldl (fun M (p, v) => M.insert p.fvarId v) M

theorem varState_insert {R : RtCtx} {m : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {regs : Regs} {x : FVarId} {v : IVal} {s : String} {t : RTy} {rv : RuntimeValue}
    (h : VarState R m env ρ regs) (hr : regs s = some rv) (hrel : Rv R m t v rv) :
    VarState R m { env with vars := env.vars.insert x (s, t) } ((x, v) :: ρ) regs := by
  intro y w hy hw
  rw [IEnv.find?_cons] at hy
  simp only [Std.HashMap.getElem?_insert]
  by_cases hxy : (x == y) = true
  · simp only [hxy, ite_true, Option.some.injEq] at hy ⊢
    subst hy
    exact ⟨s, t, rv, rfl, hr, hrel⟩
  · simp only [hxy, Bool.false_eq_true, ite_false] at hy ⊢
    exact h y w hy hw

/-- The environment of the parameters (`compileDecl`) and `bindParams`. -/
theorem varState_params {R : RtCtx} {m : MemoryState} {regs : Regs} :
    ∀ (ps : List (Param .impure)) (names : List String) (tys : List RTy) (vs : List IVal)
      (rvs : List RuntimeValue), names.length = ps.length → tys.length = ps.length →
      vs.length = ps.length → rvs.length = ps.length → (∀ t ∈ tys, t = .obj) →
      (∀ j (h : j < ps.length), ∃ s rv, names[j]? = some s ∧ rvs[j]? = some rv ∧
        regs s = some rv ∧ ∃ v, vs[j]? = some v ∧ Rv R m .obj v rv) →
      ∀ (M : Std.HashMap FVarId (String × RTy)) (ρacc : IEnv),
        VarState R m { vars := M } ρacc regs →
        VarState R m { vars := foldVars (ps.zip (names.zip tys)) M }
          (((ps.map (·.fvarId)).zip vs).reverse ++ ρacc) regs
  | [], _, _, _, _, _, _, _, _, _, _, M, ρacc, h => by simpa [foldVars] using h
  | p :: ps, s :: names, t :: tys, v :: vs, rv :: rvs, hn, ht, hv, hr, hobj, hj, M, ρacc, h => by
    obtain ⟨s', rv', hs', hrv', hreg, v', hv', hrel⟩ := hj 0 (by simp)
    simp at hs' hrv' hv'
    subst hs' hrv' hv'
    have ht0 : t = .obj := hobj t (by simp)
    subst ht0
    have h1 : VarState R m { vars := M.insert p.fvarId (s, .obj) } ((p.fvarId, v) :: ρacc) regs :=
      varState_insert (env := { vars := M }) h hreg hrel
    have := varState_params ps names tys vs rvs (by simpa using hn) (by simpa using ht)
      (by simpa using hv) (by simpa using hr) (fun t ht => hobj t (by simp [ht]))
      (fun j hj' => by simpa using hj (j + 1) (by simpa using hj')) _ _ h1
    simpa [foldVars, List.reverse_cons, List.append_assoc] using this


theorem objEnv_foldVars : ∀ (l : List (Param .impure × (String × RTy)))
    (M : Std.HashMap FVarId (String × RTy)), (∀ e ∈ l, e.2.2 = .obj) →
    ObjEnv { vars := M } → ObjEnv { vars := foldVars l M }
  | [], M, _, h => h
  | e :: l, M, hl, h => by
    have := objEnv_foldVars l (M.insert e.1.fvarId e.2) (fun e' he' => hl e' (by simp [he']))
      (by
        intro y s t hy
        simp only [Std.HashMap.getElem?_insert] at hy
        split at hy
        · have h2 := Option.some.inj hy
          have : t = e.2.2 := by rw [h2]
          rw [this]; exact hl e (by simp)
        · exact h y s t hy)
    simpa [foldVars] using this

theorem namesBelow_foldVars {n : Nat} : ∀ (l : List (Param .impure × (String × RTy)))
    (M : Std.HashMap FVarId (String × RTy)), (∀ e ∈ l, OldName n e.2.1) →
    NamesBelow { vars := M } n → NamesBelow { vars := foldVars l M } n
  | [], M, _, h => h
  | e :: l, M, hl, h => by
    have := namesBelow_foldVars l (M.insert e.1.fvarId e.2) (fun e' he' => hl e' (by simp [he']))
      (by
        intro y s t hy
        simp only [Std.HashMap.getElem?_insert] at hy
        split at hy
        · have h2 := Option.some.inj hy
          have : s = e.2.1 := by rw [h2]
          rw [this]; exact hl e (by simp)
        · exact h y s t hy)
    simpa [foldVars] using this

theorem mapM_rtyOf {l : List (Param .impure)} (h : ∀ p ∈ l, rtyOf p.type = .ok .obj) :
    l.mapM (fun p => rtyOf p.type) = .ok (l.map fun _ => RTy.obj) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.mapM_cons, h p (by simp), ih (fun q hq => h q (by simp [hq]))]
    rfl

theorem compileDecl_correct {R : RtCtx} [NoKinds R] {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) (hS : Straight Pg body) (hself : hasSelfTail d.name body = false)
    (hps : ∀ p ∈ d.params.toList, rtyOf p.type = .ok .obj) (hr : rtyOf d.type = .ok .obj)
    (hc : Compiler.compileDecl Pg ms d = .ok (fn, ms'))
    {vs : List IVal} {args : List RuntimeValue} {m : MemoryState} {w : IVal} {kf : Nat}
    (hlen : vs.length = d.params.size) (hargs : args.length = d.params.size)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < args.length), Rv R m .obj vs[j] args[j])
    (hinv : HeapInv m)
    (hsrc : evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w)
    (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < kf → CallSpec R Pg call g k) :
    OkOrFail (runFunc T call fn args.toArray m)
      fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 .obj w rv := by
  unfold Compiler.compileDecl at hc
  simp only [hbody, mapM_rtyOf hps, hr, hself, Bool.false_eq_true, ite_false, runFn] at hc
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
  have hrun : (((d.params.toList.map fun _ => RTy.obj).mapM (fun _ => fresh "x")) >>= fun names =>
      genCode { vars := foldVars (d.params.toList.zip (names.zip (d.params.toList.map fun _ => RTy.obj))) ∅ } body)
      { prog := Pg, self := d.name, selfParams := d.params.toList.map fun _ => RTy.obj, selfRet := .obj, loop := none }
      { curArgs := (List.map (fun k => toString "x" ++ toString k) (List.range (d.params.toList.map fun _ => RTy.obj).length)).zip (List.map RTy.mty (d.params.toList.map fun _ => RTy.obj)) }
      ms = .ok ((u, fs'), ms'') := hv0
  -- the registers of the parameters
  have hpn : (List.map (fun k => toString "x" ++ toString k) (List.range (d.params.toList.map fun _ => RTy.obj).length)) = (List.range' 0 d.params.size).map (nm "x") := by
    simp [List.range_eq_range', nm]; intros; rfl
  obtain ⟨regs0, hb0, hr0⟩ := bindArgs_names d.params.size 0
    ((d.params.toList.map fun _ => RTy.obj).map RTy.mty) args (by simp) hargs
  have hext1 : Extends m { m with depth := m.depth + 1 } := extends_depth m _
  have hinv1 : HeapInv { m with depth := m.depth + 1 } := heapInv_depth hinv _
  -- the initial variable state
  have hstate : ∀ names : List String, names = (List.range' 0 d.params.size).map (nm "x") →
      VarState R { m with depth := m.depth + 1 } { vars := foldVars (d.params.toList.zip (names.zip (d.params.toList.map fun _ => RTy.obj))) ∅ } (bindParams [] (declParams d) vs) regs0 := by
    rintro names rfl
    have := varState_params (R := R) (m := { m with depth := m.depth + 1 }) (regs := regs0)
      d.params.toList ((List.range' 0 d.params.size).map (nm "x"))
      (d.params.toList.map fun _ => RTy.obj) vs args (by simp) (by simp) (by simp [hlen])
      (by simp [hargs]) (by simp) ?_ ∅ [] (by intro y v hy; simp [IEnv.find?] at hy)
    · simpa [bindParams, declParams] using this
    · intro j hj
      have hj' : j < d.params.size := by simpa using hj
      refine ⟨nm "x" j, args[j]'(by omega), by simp [hj'], by simp, ?_, vs[j]'(by omega),
        by simp, Rv_mono_ext hext1 (hrel j (by omega) (by omega))⟩
      have := hr0 j hj'
      simp only [Nat.zero_add] at this
      rw [this]; simp
  have hnb : ∀ names : List String, names = (List.range' 0 d.params.size).map (nm "x") →
      NamesBelow { vars := foldVars (d.params.toList.zip (names.zip (d.params.toList.map fun _ => RTy.obj))) ∅ } d.params.size := by
    rintro names rfl
    refine namesBelow_foldVars _ _ (fun e he => ?_) (fun y s t hy => by simp at hy)
    have h1 := (List.of_mem_zip (List.of_mem_zip he).2).1
    simp only [List.mem_map, List.mem_range'] at h1
    obtain ⟨k, ⟨i, hi, hki⟩, hke⟩ := h1
    rw [← hke]; exact ⟨"x", k, digitFree_x, by omega, rfl⟩
  have hobj : ∀ names : List String,
      ObjEnv { vars := foldVars (d.params.toList.zip (names.zip (d.params.toList.map fun _ => RTy.obj))) ∅ } := by
    intro names
    refine objEnv_foldVars _ _ (fun e he => ?_) (fun y s t hy => by simp at hy)
    have h1 := (List.of_mem_zip (List.of_mem_zip he).2).2
    simp only [List.mem_map] at h1
    obtain ⟨_, -, h⟩ := h1; exact h.symm
  have hfc : RhoFC (bindParams [] (declParams d) vs) := by
    intro y v hy
    simp only [bindParams, IEnv.find?, List.append_nil] at hy
    obtain ⟨⟨y', v'⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hy
    have hm := List.mem_of_find?_eq_some hf
    rw [List.mem_reverse] at hm
    have hv := (List.of_mem_zip hm).2
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact (hrel j hj (by omega)).firstClass
  have hRT : RetTriple { prog := Pg, self := d.name, selfParams := d.params.toList.map fun _ => RTy.obj, selfRet := .obj, loop := none } T call
      ((((d.params.toList.map fun _ => RTy.obj).mapM (fun _ => fresh "x")) >>= fun names =>
        genCode { vars := foldVars (d.params.toList.zip (names.zip (d.params.toList.map fun _ => RTy.obj))) ∅ } body))
      (fun n r m' => n = 0 ∧ r = regs0 ∧ m' = { m with depth := m.depth + 1 })
      (CodePost R { m with depth := m.depth + 1 } w) := by
    refine RetTriple.bind (Triple.conseq (Triple.freshList (d.params.toList.map fun _ => RTy.obj)
      (fun names n r m' => names = (List.range' 0 d.params.size).map (nm "x") ∧
        n = d.params.size ∧ r = regs0 ∧ m' = { m with depth := m.depth + 1 })) ?_
      (fun _ _ _ _ h => h)) fun names => ?_
    · rintro n r m' ⟨rfl, rfl, rfl⟩; simp
    · refine RetTriple.of_forall (ι := Nat × Regs × MemoryState)
        (Pi := fun i => CodePre R Pg kf (bindParams [] (declParams d) vs) { vars := foldVars (d.params.toList.zip (names.zip (d.params.toList.map fun _ => RTy.obj))) ∅ } body w i.1 i.2.1 i.2.2)
        (Q := fun i => CodePost R i.2.2 w)
        (fun i => sim_code hT hcall rfl rfl rfl kf hcs hS _ (hobj names) _ w kf (Nat.le_refl _) i.1 i.2.1 i.2.2) ?_
      rintro n r m' ⟨hnames, rfl, rfl, rfl⟩
      exact ⟨(_, _, _), ⟨rfl, rfl, rfl, hstate names hnames, hnb names hnames, hobj names, hfc,
        hinv1, hsrc⟩, fun _ _ h => h⟩
  obtain ⟨new, v, ty, hb, hs⟩ := hRT _ _ _ _ hrun
  have hs0 := hs regs0 { m with depth := m.depth + 1 } ⟨rfl, rfl, rfl⟩
  simp only [runFunc, hb, retBlock]
  simp only [List.map_map, Function.comp_def] at hpn hb0 ⊢
  rw [hpn]
  simp only [Array.toList_push, List.nil_append, hb0, Array.toList_append]
  refine hs0.bind fun s ⟨rv, hrv, hext, hinv', hrel'⟩ => ?_
  simp only [hrv]
  refine OkOrFail.ok ⟨(hext1.trans hext).trans (extends_popFrame _ _), heapInv_popFrame hinv' _,
    rv, rfl, Rv_mono_ext (extends_popFrame _ _) hrel'⟩

end PureVeir.Proof
