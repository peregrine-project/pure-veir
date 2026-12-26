module

public import PureVeir.Proof.RCCode
public import PureVeir.Proof.SimDeclCfgT
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# A declaration under the counted heap

`compileDecl_cnt_correct`: the per-declaration theorem of the ownership simulation under the
counting invariant (`RCCode.sim_frag_cnt`), against `runFuncCFG` of the function that
`compileDecl` emits: object parameters, each argument holding one reference (the callee owns its
arguments), the body in the fragment `RCFragC`. The result holds one reference; the other
references are the caller's (`Tx`); the count of every live counted object is its number of
references; the objects whose count reached zero were freed.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle}

theorem foldVars_get_not : ∀ (l : List (Param .impure × (String × RTy)))
    (M : Std.HashMap FVarId (String × RTy)) (k : FVarId), k ∉ l.map (·.1.fvarId) →
    (foldVars l M)[k]? = M[k]?
  | [], M, k, _ => rfl
  | e :: l, M, k, hk => by
    simp only [List.map_cons, List.mem_cons, not_or] at hk
    have := foldVars_get_not l (M.insert e.1.fvarId e.2) k hk.2
    simp only [foldVars, List.foldl_cons] at this ⊢
    rw [this, Std.HashMap.getElem?_insert]
    have : (e.1.fvarId == k) = false := by simpa using Ne.symm hk.1
    rw [this]; rfl

theorem foldVars_get : ∀ (l : List (Param .impure × (String × RTy)))
    (M : Std.HashMap FVarId (String × RTy)), (l.map (·.1.fvarId)).Nodup →
    ∀ e ∈ l, (foldVars l M)[e.1.fvarId]? = some e.2
  | [], M, _, e, he => by cases he
  | e :: l, M, hnd, e', he' => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he' with rfl | he'
    · have := foldVars_get_not l (M.insert e'.1.fvarId e'.2) e'.1.fvarId hnd.1
      simp only [foldVars, List.foldl_cons] at this ⊢
      rw [this]; simp
    · have := foldVars_get l (M.insert e.1.fvarId e.2) hnd.2 e' he'
      simpa [foldVars] using this

theorem listRel_of_get {α β : Type} {r : α → β → Prop} :
    ∀ (O : List α) (L : List β), O.length = L.length →
      (∀ j (h1 : j < O.length) (h2 : j < L.length), r O[j] L[j]) → ListRel r O L
  | [], [], _, _ => .nil
  | x :: O, y :: L, hl, h => .cons (h 0 (by simp) (by simp))
      (listRel_of_get O L (by simpa using hl) fun j h1 h2 => h (j + 1) (by simpa using h1) (by simpa using h2))

/-- The registers of the parameters hold the argument addresses. -/
theorem varAddr_params {d : Decl .impure} {tys : List RTy} {as : List Nat} {regs : Regs}
    (htl : tys.length = d.params.size) (hobj : ∀ t ∈ tys, t = .obj) (hnd : (declParams d).Nodup)
    (hlenA : as.length = d.params.size) (has : ∀ a ∈ as, a < 2 ^ 64)
    (hr : ∀ j (hj : j < d.params.size),
      regs (nm "x" (0 + j)) = (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩))[j]?) :
    ListRel (VarAddr { vars := foldVars (d.params.toList.zip
        (((List.range' 0 d.params.size).map (nm "x")).zip tys)) ∅ } regs) (declParams d) as := by
  have hnd' : ((d.params.toList.zip (((List.range' 0 d.params.size).map (nm "x")).zip tys)).map
      (·.1.fvarId)).Nodup := by
    have e : (d.params.toList.zip (((List.range' 0 d.params.size).map (nm "x")).zip tys)).map
        (·.1.fvarId) = declParams d := by
      rw [show (fun x : Param .impure × (String × RTy) => x.1.fvarId) =
          (fun p : Param .impure => p.fvarId) ∘ Prod.fst from rfl, ← List.map_map,
        List.map_fst_zip (by simp [htl])]
      rfl
    rw [e]; exact hnd
  refine listRel_of_get _ _ (by simp [declParams, hlenA]) fun j h1 h2 => ?_
  have hj : j < d.params.size := by simpa [declParams] using h1
  have hmem : (d.params[j], (nm "x" (0 + j), tys[j]'(by omega))) ∈
      d.params.toList.zip (((List.range' 0 d.params.size).map (nm "x")).zip tys) := by
    apply List.mem_iff_getElem.mpr
    exact ⟨j, by simp [htl]; omega, by simp⟩
  have hget := foldVars_get _ ∅ hnd' _ hmem
  refine ⟨nm "x" (0 + j), ?_, ?_, has _ (List.getElem_mem h2)⟩
  · simp only [declParams, List.getElem_map, Array.getElem_toList] at hget ⊢
    rw [hget, hobj _ (List.getElem_mem _)]
  · rw [hr j hj]; simp [List.getElem?_map, List.getElem?_eq_getElem h2]

/-- `CTriple.bind` with the continuation needed only at the results `a` that a run of `g` can give
    (`S a`). -/
theorem CTriple.bindS {ctx : FnCtx} {α : Type} {g : GenM α} {k : α → GenM Unit}
    {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {Q' : List MBlock → α → Nat → Regs → MemoryState → Prop}
    {R : RuntimeValue → MemoryState → Prop} {S : α → Prop}
    (hgS : ∀ fs ms a fs' ms', g ctx fs ms = .ok ((a, fs'), ms') → S a)
    (hg : ∀ bs, Triple ctx T call g (P bs) (Q' bs))
    (hk : ∀ a, S a → CTriple ctx T call (k a) (fun bs => Q' bs a) R) :
    CTriple ctx T call (g >>= k) P R := by
  intro fs ms fs'' ms'' h
  change (do let ((a, fs'), ms') ← g ctx fs ms; k a ctx fs' ms') = _ at h
  cases hr : g ctx fs ms with
  | error e => rw [hr] at h; cases h
  | ok r =>
    obtain ⟨⟨a, fs'⟩, ms'⟩ := r
    rw [hr] at h
    change k a ctx fs' ms' = _ at h
    obtain ⟨hb1, hc1, ha1, hn1, new1, ho1, -⟩ := hg [] fs ms a fs' ms' hr
    obtain ⟨hn2, new2, term, more, hb2, hl2, hs2⟩ := hk a (hgS fs ms a fs' ms' hr) fs' ms' fs'' ms'' h
    refine ⟨Nat.le_trans hn1 hn2, new1 ++ new2, term, more, ?_, hl2.mono hn1 (Nat.le_refl _),
      fun bs hres regs m hp f => ?_⟩
    · rw [hb2, hb1]; simp only [closeBlock, hc1, ha1, ho1, Array.append_assoc,
        List.toArray_appendList]; simp
    · obtain ⟨-, -, -, -, new1', ho1', hs1⟩ := hg bs fs ms a fs' ms' hr
      have hnew : new1' = new1 := by
        rw [ho1] at ho1'
        have := congrArg Array.toList ho1'
        simp only [Array.toList_append, List.append_cancel_left_eq] at this
        simpa using this.symm
      subst hnew
      cases f with
      | zero => exact OkOrFail.fail0
      | succ f =>
        rw [runFrom_append]
        exact (hs1 regs m hp).bind fun s hq => hs2 bs hres s.1 s.2 hq (f + 1)

/-- The generator context of `compileDecl` for a declaration without self tail call. -/
def declFnCtx (Pg : IProg) (d : Decl .impure) (tys : List RTy) (N : Bool) : FnCtx :=
  { prog := Pg, self := d.name, selfParams := tys, selfRet := RTy.obj, loop := none, applyN := N }

/-- **A declaration under the counted heap from a simulation of its body**, against
    `runFuncCFG` of the function `compileDecl` emits (no self tail call): object parameters
    (distinct), each argument address holding one reference that the callee owns; the arguments
    related on a view `m₀` of `m` to the λpure arguments; the counted heap `CHeap U m G (as ++ Tx)`
    (`Tx`: the caller's other references), closed, with budget `B`; the compiled body satisfying
    the counted-heap triple from the parameters owned (`hC`). The function returns an address
    related to the λpure result on a view, holding one reference, with the counting invariant for
    the references `Tx`. -/
theorem compileDecl_cnt_of {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg}
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {tys : List RTy}
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys) (hobj : ∀ t ∈ tys, t = .obj)
    (hr : rtyOf d.type = .ok .obj) (hself : hasSelfTail d.name body = false)
    (hnd : (declParams d).Nodup) (hc : Compiler.compileDecl Pg ms d N = .ok (fn, ms'))
    {U : List CEnt} {Tx : List Nat} {B Bk : Nat} {vs : List IVal}
    (hC : ∀ k (M : MemoryState), CTriple (declFnCtx Pg d tys N) T call
      (genCode { vars := foldVars (d.params.toList.zip
        (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ } body)
      (CntPreE R M { vars := foldVars (d.params.toList.zip
        (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams d) vs) (declParams d) [] Tx B)
      (fun rv m' => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        CntPostE R M Tx Bk w rv m'))
    {as : List Nat} (hlen : vs.length = d.params.size) (hlenA : as.length = d.params.size)
    (has : ∀ a ∈ as, a < 2 ^ 64)
    {m m₀ : MemoryState} {D : List Nat} {G : List CEnt}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx)) (hb : total G (as ++ Tx) + B < 2 ^ 32)
    (f : Nat) :
    OkOrFail (runFuncCFG T call f fn
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 := by
  unfold Compiler.compileDecl at hc
  simp only [hbody, htys, hr, hself, Bool.false_eq_true, ite_false, runFn] at hc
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
  let ps := tys
  have htl : tys.length = d.params.size := by
    simpa using mapM_rtyOf_length _ _ htys
  let ctx : FnCtx := { prog := Pg, self := d.name, selfParams := ps, selfRet := RTy.obj, loop := none, applyN := N }
  let args : List RuntimeValue := as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)
  let m1 : MemoryState := { m with depth := m.depth + 1 }
  have hargs : args.length = d.params.size := by simp [args, hlenA]
  have hrelv : ∀ j (h1 : j < vs.length) (h2 : j < args.length) (h3 : j < tys.length),
      Rv R m₀ tys[j] vs[j] args[j] := by
    intro j h1 h2 h3
    rw [hobj _ (List.getElem_mem h3)]
    have h2' : j < as.length := by simpa [args] using h2
    have ha : args[j] = .addr (.val ⟨UInt64.ofNat as[j]⟩) := by simp [args]
    rw [ha]
    change RObj R m₀ vs[j] (UInt64.ofNat as[j]).toNat
    have e : (UInt64.ofNat as[j]).toNat = as[j] :=
      UInt64.toNat_ofNat_of_lt (show as[j] < 2 ^ 64 from has _ (List.getElem_mem h2'))
    rw [e]; exact hrel j h1 h2'
  obtain ⟨regs0, hb0, hvs0, hnb0, hfc0⟩ := params_setupT (m := m₀) (tys := tys) hlen hargs htl
    hrelv 0
  obtain ⟨regs0', hb0', hr0⟩ := bindArgs_names d.params.size 0 (tys.map RTy.mty) args (by simp [htl])
    hargs
  rw [hb0] at hb0'
  cases hb0'
  have hO := varAddr_params (regs := regs0) htl hobj hnd hlenA has hr0
  -- the generator as a `CTriple`
  have hCT : CTriple ctx T call ((ps.mapM fun _ => PureVeir.Compiler.fresh "x") >>= fun names =>
      genCode { vars := foldVars (d.params.toList.zip (names.zip ps)) ∅ } body)
      (fun _ n r m' => n = 0 ∧ r = regs0 ∧ m' = m1)
      (fun rv m' => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        CntPostE R m₀ Tx Bk w rv m') := by
    refine CTriple.bindS (S := fun names => ∃ k, names = (List.range' k d.params.size).map (nm "x"))
      (Q' := fun _ names n r m' => names = (List.range' 0 d.params.size).map (nm "x") ∧
        n = d.params.size ∧ r = regs0 ∧ m' = m1)
      (fun fs ms a fs' ms' h => by
        rw [mapM_fresh_run (ctx := ctx) "x" ps fs ms] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨fs.next, by rw [← h.1.1, show ps.length = d.params.size from htl]⟩)
      (fun bs => Triple.conseq (Triple.freshList ps _) ?_ (fun _ _ _ _ h => h)) fun names hS => ?_
    · rintro n r m' ⟨rfl, rfl, rfl⟩; simp [ps, htl]
    · obtain ⟨k, rfl⟩ := hS
      refine CTriple.conseq (hC k m₀) ?_ (fun _ _ h => h)
      rintro bs n r m' ⟨hk, rfl, rfl, rfl⟩
      rw [hk]
      refine ⟨U, by simpa using hnb0, as, [], hO, .nil, m₀, D, G, hv.depth _, hinv, ?_,
        hch.frame (DFrame.depth [] m _) (by simp) (by simp), hcl, hb, fun _ h => by cases h⟩
      exact ⟨hvs0, Extends.refl _, hgl⟩
  obtain ⟨-, new, term, more, hbk, hl, hs⟩ := hCT _ _ _ _ hv0
  let params : List MArg := (List.map (fun k => toString "x" ++ toString k) (List.range ps.length)).zip (List.map RTy.mty ps)
  have hbs : fs'.blocks.toList = closeBlock (FnState.mk 0 #[] "entry" params #[]) new term :: more := by
    rw [hbk]; simp only [Array.toList_append, Array.toList_push, List.toList_toArray, List.nil_append,
      List.singleton_append]
    rfl
  have hres : Resolves fs'.blocks.toList more := by
    rw [hbs]; exact resolves_entry entry_not_new hl
  have hparams : params = ((List.range' 0 d.params.size).map (nm "x")).zip
      (tys.map RTy.mty) := by
    simp only [params, ps, htl]
    congr 1
    simp [List.range_eq_range', nm]; intros; rfl
  have hs0 := hs fs'.blocks.toList hres regs0 m1 ⟨rfl, rfl, rfl⟩ f
  have hb0'' : bindArgs params (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)) =
      some regs0 := by rw [hparams]; exact hb0
  simp only [runFuncCFG]
  rw [hbs] at hs0 ⊢
  simp only [closeBlock, hb0''] at hs0 ⊢
  simp only [Array.toList_append, List.toList_toArray, List.nil_append, Array.toList_empty] at hs0 ⊢
  refine hs0.bind fun s hs => ?_
  obtain ⟨w, hev, U', p, hp, hplt, m₀', D', G', hv', hinv', ⟨hrw, hext⟩, hch', hcl', hb', -⟩ := hs
  refine OkOrFail.ok ⟨w, hev, s.1, rfl, U', p, hp, hplt, m₀'.popFrame m.depth, D', G', hv'.popFrame _,
    heapInv_popFrame hinv' _, ⟨Rv_mono_ext (extends_popFrame _ _) hrw, hext.trans (extends_popFrame _ _)⟩,
    hch'.frame (DFrame.popFrame [] _ _) (by simp) (by simp), hcl', hb', fun _ h => by cases h⟩

/-- **A declaration of the fragment under the counted heap**, against `runFuncCFG` of the function
    `compileDecl` emits (no self tail call): object parameters (distinct), each argument address
    holding one reference that the callee owns; the arguments related on a view `m₀` of `m` to the
    λpure arguments; the counted heap `CHeap U m G (as ++ Tx)` (`Tx`: the caller's other
    references), closed, with budget `B`; the body in `RCFragC` with the parameters owned. The
    function returns an address related to the λpure result on a view, holding one reference, with
    the counting invariant for the references `Tx`. -/
theorem compileDecl_cnt_correct {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg}
    {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {tys : List RTy}
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys) (hobj : ∀ t ∈ tys, t = .obj)
    (hr : rtyOf d.type = .ok .obj) (hself : hasSelfTail d.name body = false)
    (hnd : (declParams d).Nodup) (hc : Compiler.compileDecl Pg ms d N = .ok (fn, ms'))
    {U : List CEnt} {Tx : List Nat} {B : Nat} {vs : List IVal}
    (hF : ∀ k, RCFragC R Tx { vars := foldVars (d.params.toList.zip
        (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ }
      (bindParams [] (declParams d) vs) (declParams d) [] B body)
    {as : List Nat} (hlen : vs.length = d.params.size) (hlenA : as.length = d.params.size)
    (has : ∀ a ∈ as, a < 2 ^ 64)
    {m m₀ : MemoryState} {D : List Nat} {G : List CEnt}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx))
    {Bk : Nat} (hb : total G (as ++ Tx) + (B + Bk) < 2 ^ 32) (f : Nat) :
    OkOrFail (runFuncCFG T call f fn
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 :=
  compileDecl_cnt_of (B := B + Bk) hbody htys hobj hr hself hnd hc
    (fun k _ => sim_frag_cnt (ctx := declFnCtx Pg d tys N) hT8 hT hT16 hTp fi hinc hdec hfree rfl (hF k) Bk)
    hlen hlenA has hv hinv hgl hrel hch hcl hb f

end PureVeir.Proof
