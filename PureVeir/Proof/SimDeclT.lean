module

public import PureVeir.Proof.SimDecl
public import PureVeir.Proof.SimBlockT
import all Veir.Interpreter.Memory

/-!
# The compiled function of a typed straight-line declaration

`compileDeclT_correct`: `compileDecl_correct` for bodies of `StraightT` (with scalar literals and
initialisation chains), parameters and result of object type.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

theorem envTy_all_obj {env : Compiler.Env} (h : ObjEnv env) : EnvTy (fun _ => some .obj) env :=
  fun x s t hx => by rw [h x s t hx]

theorem compileDeclT_correct {R : RtCtx} [NoKinds R] {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) (hS : StraightT Pg R (fun _ => some .obj) body) (hself : hasSelfTail d.name body = false)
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
        (Pi := fun i => CodePreT R Pg kf (bindParams [] (declParams d) vs) { vars := foldVars (d.params.toList.zip (names.zip (d.params.toList.map fun _ => RTy.obj))) ∅ } body w i.1 i.2.1 i.2.2)
        (Q := fun i => CodePost R i.2.2 w)
        (fun i => sim_codeT hT hcall rfl rfl rfl kf hcs hS _ (envTy_all_obj (hobj names)) _ w kf (Nat.le_refl _) i.1 i.2.1 i.2.2) ?_
      rintro n r m' ⟨hnames, rfl, rfl, rfl⟩
      exact ⟨(_, _, _), ⟨rfl, rfl, rfl, hstate names hnames, hnb names hnames, hfc,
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
