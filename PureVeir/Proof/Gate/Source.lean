module

public import PureVeir.Proof.Gate.UniqTyp
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The class of source programs

`classS root ds` is a check of the source `ds`: typed code, distinct names of functions, symbols, and a size. It says nothing
about the names of variables. `classS_accepts`: after the pass `uqP` the counted program passes `cntGate`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.Uniq
open PureVeir.Proof.RcMain.Live.Reu
open PureVeir.Proof.RcMain.Live.Bor (pfT)
open PureVeir.Proof.RcRlink (Kd Cnt cntOf cntGate srcD srcB)

/-! ## What the pass keeps -/

/-- `l'` has no more calls, closures and constructor applications than `l`. -/
structure SbL (l l' : List (Code .impure)) : Prop where
  calls : ∀ f ∈ l'.flatMap RCB.callees, f ∈ l.flatMap RCB.callees
  paps : ∀ f ∈ l'.flatMap RCB.papNames, f ∈ l.flatMap RCB.papNames
  work : (l'.flatMap workC).length ≤ (l.flatMap workC).length
  dist : (∀ c ∈ l, distC c = true) → ∀ c ∈ l', distC c = true

structure Sb (c c' : Code .impure) : Prop where
  calls : ∀ f ∈ RCB.callees c', f ∈ RCB.callees c
  paps : ∀ f ∈ RCB.papNames c', f ∈ RCB.papNames c
  work : (workC c').length ≤ (workC c).length
  dist : distC c = true → distC c' = true

theorem Sb.leaf {c c' : Code .impure} (h : Leaf c') (hw : workC c' = []) (hd : distC c' = true) : Sb c c' :=
  ⟨fun f hf => (by rw [h.callees] at hf; cases hf), fun f hf => (by rw [h.pap] at hf; cases hf),
    by rw [hw]; exact Nat.zero_le _, fun _ => hd⟩

theorem Sb.skip {c k k' : Code .impure} (h : Sb k k') (h1 : RCB.callees c = RCB.callees k) (h2 : RCB.papNames c = RCB.papNames k)
    (h3 : workC c = workC k) (h4 : distC c = distC k) {c' : Code .impure} (h1' : RCB.callees c' = RCB.callees k')
    (h2' : RCB.papNames c' = RCB.papNames k') (h3' : workC c' = workC k') (h4' : distC c' = distC k') : Sb c c' :=
  ⟨by rw [h1, h1']; exact h.calls, by rw [h2, h2']; exact h.paps, by rw [h3, h3']; exact h.work, by rw [h4, h4']; exact h.dist⟩

theorem workV_rn (σ : Rn) (v : LetValue .impure) : workV (rnL σ v) = workV v := by cases v <;> rfl

theorem pap_rn {σ : Rn} {v : LetValue .impure} {f : Name} : (∃ as h, rnL σ v = .pap f as h) → ∃ as h, v = .pap f as h := by
  rintro ⟨as, h, he⟩
  cases v <;> cases he
  exact ⟨_, _, rfl⟩

theorem leaf_jmp (j : FVarId) (as : Array (Arg .impure)) : Leaf (.jmp j as) := by
  constructor <;> simp [RCB.callees, RCB.papNames, effC, RCB.rrShapes, RCB.rmShapes, RC.eraseRC]

theorem leaf_ret (x : FVarId) : Leaf (.return x) := by
  constructor <;> simp [RCB.callees, RCB.papNames, effC, RCB.rrShapes, RCB.rmShapes, RC.eraseRC]

mutual
theorem sb_uqC (σ : Rn) (n : Nat) : ∀ c : Code .impure, Sb c (uqC σ n c).1
  | .let d k => by
    have h := sb_uqC ((d.fvarId, uN n) :: σ) (n + 1) k
    rw [uqC]
    refine ⟨fun f hf => ?_, fun f hf => ?_, ?_, ?_⟩
    · rw [callees_let, List.mem_append] at hf ⊢
      rw [refV_rn] at hf
      exact hf.imp id (h.calls f)
    · rw [papNames_let] at hf ⊢
      exact hf.imp pap_rn (h.paps f)
    · rw [workC, workC, workV_rn, List.length_append, List.length_append]
      exact Nat.add_le_add_left h.work _
    · rw [distC, distC]; exact h.dist
  | .jp (.mk j b ps t v) k => by
    have h1 := sb_uqC (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) v
    have h2 := sb_uqC ((j, uN n) :: σ) (uqC (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) v).2 k
    rw [uqC]
    dsimp only
    split
    · refine ⟨fun f hf => ?_, fun f hf => ?_, ?_, ?_⟩
      · rw [RCB.callees, List.mem_append] at hf ⊢
        exact hf.imp (h1.calls f) (h2.calls f)
      · rw [RCB.papNames, List.mem_append] at hf ⊢
        exact hf.imp (h1.paps f) (h2.paps f)
      · rw [workC, workC, List.length_append, List.length_append]
        exact Nat.add_le_add h1.work h2.work
      · rw [distC, distC, Bool.and_eq_true, Bool.and_eq_true]
        exact fun h => ⟨h2.dist h.1, h1.dist h.2⟩
    · refine ⟨fun f hf => ?_, fun f hf => ?_, ?_, ?_⟩
      · rw [RCB.callees]; exact List.mem_append_right _ (h2.calls f hf)
      · rw [RCB.papNames]; exact List.mem_append_right _ (h2.paps f hf)
      · rw [workC, List.length_append]; exact Nat.le_trans h2.work (Nat.le_add_left _ _)
      · rw [distC, Bool.and_eq_true]; exact fun h => h2.dist h.1
  | .cases (.mk tn t x alts) => by
    have h := sb_uqAs σ n alts
    have ht : (uqAs σ n alts).1.toList.map ctorTag? = alts.toList.map ctorTag? := by
      obtain ⟨l⟩ := alts; rw [uqAs]; exact uqAl_tags σ l n
    rw [uqC]
    refine ⟨fun f hf => ?_, fun f hf => ?_, ?_, ?_⟩
    · rw [callees_cases] at hf ⊢
      have := h.calls f (by rw [List.flatMap_map]; exact hf)
      rw [List.flatMap_map] at this; exact this
    · rw [papNames_cases] at hf ⊢
      have := h.paps f (by rw [List.flatMap_map]; exact hf)
      rw [List.flatMap_map] at this; exact this
    · have := h.work
      rw [List.flatMap_map, List.flatMap_map] at this
      rw [workC_cases, workC_cases]; exact this
    · rw [distC_cases_eq, distC_cases_eq]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      intro ⟨h1, h2⟩
      refine ⟨ht.symm ▸ h1, fun a ha => h.dist (fun c hc => ?_) _ (List.mem_map.2 ⟨a, ha, rfl⟩)⟩
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hc
      exact h2 a' ha'
  | .return x => by rw [uqC]; exact .leaf (leaf_ret _) (by simp [workC]) (by simp [distC])
  | .jmp j as => by rw [uqC]; exact .leaf (leaf_jmp _ _) (by simp [workC]) (by simp [distC])
  | .unreach _ => by
    rw [uqC]
    refine ⟨fun f hf => ?_, fun f hf => ?_, ?_, fun _ => by simp [distC]⟩
    · rw [callees_let, (leaf_ret _).callees] at hf; cases hf
    · rw [papNames_let, (leaf_ret _).pap] at hf
      rcases hf with ⟨_, _, h⟩ | h <;> cases h
    · simp [workC, workV, erasedU]
  | .uset x i y k h => by
    rw [uqC]; exact (sb_uqC σ n k).skip (by rw [RCB.callees]) (by rw [RCB.papNames]) (by rw [workC]) (by rw [distC])
      (by rw [RCB.callees]) (by rw [RCB.papNames]) (by rw [workC]) (by rw [distC])
  | .sset x i o y t k h => by
    rw [uqC]; exact (sb_uqC σ n k).skip (by rw [RCB.callees]) (by rw [RCB.papNames]) (by rw [workC]) (by rw [distC])
      (by rw [RCB.callees]) (by rw [RCB.papNames]) (by rw [workC]) (by rw [distC])
  | .inc x m c p k h => by
    rw [uqC]; exact (sb_uqC σ n k).skip (by rw [RCB.callees]) (by rw [RCB.papNames]) (by rw [workC]) (by rw [distC])
      (by rw [RCB.callees]) (by rw [RCB.papNames]) (by rw [workC]) (by rw [distC])
  | .dec x m c p o k h => by
    rw [uqC]; exact (sb_uqC σ n k).skip (by rw [RCB.callees]) (by rw [RCB.papNames]) (by rw [workC]) (by rw [distC])
      (by rw [RCB.callees]) (by rw [RCB.papNames]) (by rw [workC]) (by rw [distC])
  | .oset .. => by rw [uqC] <;> first | exact ⟨fun _ h => h, fun _ h => h, Nat.le_refl _, id⟩ | simp
  | .setTag .. => by rw [uqC] <;> first | exact ⟨fun _ h => h, fun _ h => h, Nat.le_refl _, id⟩ | simp
  | .del .. => by rw [uqC] <;> first | exact ⟨fun _ h => h, fun _ h => h, Nat.le_refl _, id⟩ | simp
  | .fun _ _ hh => by cases hh

theorem sb_uqAs (σ : Rn) (n : Nat) : ∀ as : Array (Alt .impure),
    SbL (as.toList.map (·.getCode)) ((uqAs σ n as).1.toList.map (·.getCode))
  | ⟨l⟩ => by rw [uqAs]; exact sb_uqAl σ n l

theorem sb_uqAl (σ : Rn) (n : Nat) : ∀ l : List (Alt .impure), SbL (l.map (·.getCode)) ((uqAl σ n l).1.map (·.getCode))
  | [] => by rw [uqAl]; exact ⟨fun _ h => h, fun _ h => h, Nat.le_refl _, fun h => h⟩
  | a :: l => by
    have h1 := sb_uqA σ n a
    have h2 := sb_uqAl σ (uqA σ n a).2 l
    rw [uqAl]
    dsimp only
    rw [List.map_cons, List.map_cons]
    refine ⟨fun f hf => ?_, fun f hf => ?_, ?_, fun h c hc => ?_⟩
    · rw [List.flatMap_cons, List.mem_append] at hf ⊢; exact hf.imp (h1.calls f) (h2.calls f)
    · rw [List.flatMap_cons, List.mem_append] at hf ⊢; exact hf.imp (h1.paps f) (h2.paps f)
    · rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append]
      exact Nat.add_le_add h1.work h2.work
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact h1.dist (h _ List.mem_cons_self)
      · exact h2.dist (fun c hc => h c (List.mem_cons_of_mem _ hc)) c hc

theorem sb_uqA (σ : Rn) (n : Nat) : ∀ a : Alt .impure, Sb a.getCode (uqA σ n a).1.getCode
  | .ctorAlt _ c _ => by rw [uqA]; exact sb_uqC σ n c
  | .default c => by rw [uqA]; exact sb_uqC σ n c
  | .alt _ _ _ hh => by cases hh
end

/-! ## The erased arguments -/

theorem workV_sub (e : FVarId) (v : LetValue .impure) : workV (subL e v) = workV v := by cases v <;> rfl

theorem workC_subK (e : FVarId) : ∀ c : Code .impure, workC (subK e c) = workC c
  | .let d k => by rw [subK, workC, workC, workC_subK e k, workV_sub]
  | .jp d k => by rw [subK, workC, workC, RCPass.funWith_value, workC_subK e k, workC_subK e d.value]
  | .cases cs => by
    rw [subK_cases, workC_cases, workC_cases, toList_mapAlts]
    exact flatMap_eq fun a ha => workC_subK e a.getCode
  | .jmp j args => by rw [subK, workC, workC] <;> simp
  | .uset x i y k h => by rw [subK] <;> simp
  | .sset x i off y ty k h => by rw [subK] <;> simp
  | .inc x n c p k h => by rw [subK] <;> simp
  | .dec x n c p o k h => by rw [subK] <;> simp
  | .return x => by rw [subK] <;> simp
  | .unreach ty => by rw [subK] <;> simp
  | .fun .. => by rw [subK] <;> simp
  | .oset .. => by rw [subK] <;> simp
  | .setTag .. => by rw [subK] <;> simp
  | .del .. => by rw [subK] <;> simp
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 ha); have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

theorem workC_subB (e : FVarId) (c : Code .impure) : workC (subB e c) = workC c := by
  unfold subB
  split
  · exact workC_subK e c
  · rw [workC, workC_subK]; rfl

theorem mem_callees_subB (e : FVarId) (c : Code .impure) (f : Name) : f ∈ RCB.callees (subB e c) ↔ f ∈ RCB.callees c := by
  rw [← (effC_refs (subB e c)).mem_iff, ← (effC_refs c).mem_iff, effC_subB]

theorem mem_paps_subB (e : FVarId) (c : Code .impure) (f : Name) : f ∈ RCB.papNames (subB e c) ↔ f ∈ RCB.papNames c := by
  rw [← effC_clos, ← effC_clos, effC_subB]

/-! ## A declaration -/

/-- The variable `e` of the erased arguments is not a name of `uqP` and not a token variable. -/
def freshE (e : FVarId) : Bool := !tkB e && match e.name with | .num p _ => p != `_u | _ => true

theorem freshE_ne {e : FVarId} (h : freshE e = true) (i : Nat) : e ≠ uN i := fun he => by
  subst he; simp [freshE, uN] at h

theorem tkB_uN (i : Nat) : tkB (uN i) = false := rfl

/-- The body after `uqD`. -/
def uqB (d : Decl .impure) (b : Code .impure) : Code .impure := (uqC (rnB [] (declParams d) 0) d.params.size b).1

theorem uqD_code {d : Decl .impure} {b : Code .impure} (hv : d.value = .code b) :
    uqD d = { d with params := (rnPl d.params.toList 0).toArray, value := .code (uqB d b) } := by
  unfold uqD uqB; rw [hv]

theorem subD_code {e : FVarId} {d : Decl .impure} {b : Code .impure} (hv : d.value = .code b) :
    subD e d = { d with value := .code (subB e b) } := by
  unfold subD; rw [hv]

/-- The declaration after both passes. -/
def outD (e : FVarId) (d : Decl .impure) : Decl .impure := subD e (uqD d)

theorem outD_name (e : FVarId) (d : Decl .impure) : (outD e d).name = d.name := by
  unfold outD; rw [subD_name, uqD_name]

theorem outD_code {e : FVarId} {d : Decl .impure} {b : Code .impure} (hv : d.value = .code b) :
    outD e d = { d with params := (rnPl d.params.toList 0).toArray, value := .code (subB e (uqB d b)) } := by
  unfold outD; rw [uqD_code hv, subD_code rfl]

theorem outD_params {e : FVarId} {d : Decl .impure} {b : Code .impure} (hv : d.value = .code b) :
    declParams (outD e d) = uNs d.params.size 0 := by
  rw [outD_code hv]
  have := rnPl_ids d.params.toList 0
  rw [Array.length_toList] at this
  exact this

theorem outD_size (e : FVarId) (d : Decl .impure) : (outD e d).params.size = d.params.size := by
  unfold outD
  rw [← uqD_size d]
  unfold subD; split <;> rfl

theorem outD_body {e : FVarId} {d : Decl .impure} {b : Code .impure} (hv : d.value = .code b) :
    bodyD (outD e d) = subB e (uqB d b) := by rw [outD_code hv]; rfl

theorem mapM_types : ∀ {ps qs : List (Param .impure)}, ps.map (·.type) = qs.map (·.type) →
    ps.mapM (fun p => rtyOf p.type) = qs.mapM (fun p => rtyOf p.type) := fun {ps qs} h => by
  have key : ∀ l : List (Param .impure), l.mapM (fun p => rtyOf p.type) = (l.map (·.type)).mapM rtyOf := fun l => by
    rw [List.mapM_map]; rfl
  rw [key, key, h]

/-- The source declaration is typed code with object parameters and an object result. -/
def tyD (P : IProg) (Bs : List Name) (d : Decl .impure) : Bool :=
  match d.value with
  | .code b => d.params.toList.all (fun p => isObjTy p.type) && isObjTy d.type &&
      tyB P Bs (tParams [] (declParams d)) b && distC b
  | .extern _ => false

theorem tyD_code {P : IProg} {Bs : List Name} {d : Decl .impure} (h : tyD P Bs d = true) :
    ∃ b, d.value = .code b ∧ d.params.toList.all (fun p => isObjTy p.type) = true ∧ isObjTy d.type = true ∧
      tyB P Bs (tParams [] (declParams d)) b = true ∧ distC b = true := by
  unfold tyD at h
  split at h
  · rename_i b hv
    simp only [Bool.and_eq_true] at h
    exact ⟨b, hv, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · cases h

theorem TU.start (xs : List FVarId) : TU (rnB [] xs 0) xs.length (tParams [] xs) (tParams [] (uNs xs.length 0)) := by
  have := TU.params (xs := xs) (σ := []) (n := 0) (Γ := []) (Γ' := []) ⟨fun _ _ h => (by cases h), fun _ _ => rfl⟩
  rwa [Nat.zero_add] at this

theorem uNs_find {e : FVarId} (he : ∀ i, e ≠ uN i) (k : Nat) : TEnv.find (tParams [] (uNs k 0)) e = none := by
  rw [tParams_find, if_neg fun h => by obtain ⟨i, -, -, h⟩ := mem_uNs.1 h; exact he i h]; rfl

/-- **A typed declaration is of the class after both passes.** -/
theorem declOK_out {P P' : IProg} {Bs Bs' Cs : List Name} {e : FVarId} (hf : freshE e = true) {d : Decl .impure}
    (h : tyD P Bs d = true) (hs : ∀ f ∈ RCB.callees (bodyD (outD e d)), CalOK P P' Bs' f)
    (hC : ∀ g ∈ RCB.papNames (bodyD (outD e d)), g ∈ Cs) : DeclOK P' Cs Bs' (outD e d) (bodyD (outD e d)) := by
  obtain ⟨b, hv, hp, hr, ht, -⟩ := tyD_code h
  have he := freshE_ne hf
  have hlen : (declParams d).length = d.params.size := by unfold declParams; rw [List.length_map, Array.length_toList]
  have hT := TU.start (declParams d)
  rw [hlen] at hT
  have hB : InB d.params.size _ (binds (uqB d b)) := binds_uqC P Bs (rnB [] (declParams d) 0) d.params.size _ b ht
  have hO : okC e true (uqB d b) = true := okC_uqC P Bs he (rnB [] (declParams d) 0) d.params.size _ b ht
  have hval : (outD e d).value = .code (subB e (uqB d b)) := by rw [outD_code hv]
  have hpar := outD_params (e := e) hv
  rw [outD_body hv] at hs hC ⊢
  have hnp : ∀ y ∈ binds (uqB d b), y ∉ declParams (outD e d) := fun y hy h1 => by
    rw [hpar] at h1
    obtain ⟨i, h2, -, h3⟩ := hB.2 y hy
    obtain ⟨j, -, h4, h5⟩ := mem_uNs.1 h1
    have := uN_inj (h3.symm.trans h5); omega
  have heb : e ∉ binds (uqB d b) := fun h1 => by obtain ⟨i, -, -, h2⟩ := hB.2 e h1; exact he i h2
  have hep : e ∉ declParams (outD e d) := fun h1 => by
    rw [hpar] at h1; obtain ⟨i, -, -, h2⟩ := mem_uNs.1 h1; exact he i h2
  have hs' : ∀ f ∈ RCB.callees (uqB d b), CalOK P P' Bs' f := fun f h1 => hs f ((mem_callees_subB e _ f).2 h1)
  have hC' : ∀ g ∈ RCB.papNames (uqB d b), g ∈ Cs := fun g h1 => hC g ((mem_paps_subB e _ g).2 h1)
  have hty : rtyOf (outD e d).type = .ok .obj := by rw [outD_code hv]; exact isObjTy_sound hr
  have hprm : ∀ p ∈ (outD e d).params.toList, rtyOf p.type = .ok .obj := by rw [outD_code hv]; exact rnPl_obj hp 0
  have htp : ∀ x ∈ declParams (outD e d), tkB x = false := fun x hx => by
    rw [hpar] at hx; obtain ⟨i, -, -, rfl⟩ := mem_uNs.1 hx; rfl
  have htb : ∀ x ∈ binds (uqB d b), tkB x = false := fun x hx => by obtain ⟨i, -, -, rfl⟩ := hB.2 x hx; rfl
  have hnd : (declParams (outD e d)).Nodup := by rw [hpar]; exact uNs_nodup _ _
  by_cases hk : okC e false (uqB d b) = true
  · have hS : subB e (uqB d b) = subK e (uqB d b) := by unfold subB; rw [if_pos hk]
    rw [hS] at hval ⊢
    have hbd := binds_sub _ hO
    refine ⟨hval, hprm, hty, hnd, ?_, by rw [hbd]; exact hB.1, fun x h1 h2 => hnp x (by rw [← hbd]; exact h2) h1, htp,
      by rw [hbd]; exact htb⟩
    rw [hpar]
    refine dsyn_uqC (b := false) he _ _ _ _ hT (fun h => by cases h) b ht hk (fun y hy => ?_) hs' hC'
    rw [isObj_iff hval (hnp y hy), objVars_sub _ hO]; exact Iff.rfl
  · have hS : subB e (uqB d b) = .let (erasedLet e) (subK e (uqB d b)) := by unfold subB; rw [if_neg hk]
    rw [hS] at hval ⊢
    have hbd : binds (.let (erasedLet e) (subK e (uqB d b))) = e :: binds (uqB d b) := by
      rw [binds, binds_sub _ hO]; rfl
    refine ⟨hval, hprm, hty, hnd, ?_, by rw [hbd]; exact List.nodup_cons.2 ⟨heb, hB.1⟩, fun x h1 h2 => ?_, htp, fun x hx => ?_⟩
    · rw [hpar]
      have hT' : TU (rnB [] (declParams d) 0) d.params.size (tParams [] (declParams d))
          ((e, .obj) :: tParams [] (uNs d.params.size 0)) := by
        refine ⟨fun x t hx => ?_, fun i hi => ?_⟩
        · have h1 := hT.rel x t hx
          rw [TEnv.find_cons]
          have : (e == Rn.ap (rnB [] (declParams d) 0) x) = false :=
            beq_false_of_ne fun h2 => by rw [← h2, uNs_find he] at h1; cases h1
          rw [this]; exact h1
        · rw [TEnv.find_cons, beq_false_of_ne (he i)]; exact hT.new i hi
      refine .let _ _ _ .obj .erased rfl (uNs_find he _) ?_
        (dsyn_uqC (b := true) he _ _ _ _ hT' (fun _ => by rw [TEnv.find_cons, beq_self_eq_true]; rfl) b ht hO
          (fun y hy => ?_) hs' hC')
      · refine (isObj_iff hval hep).2 ?_
        rw [objVars_let]; exact .inl ⟨rfl, rfl⟩
      · rw [isObj_iff hval (hnp y hy), objVars_let, objVars_sub _ hO]
        exact or_iff_right fun h1 => heb (by have h2 : y = e := h1.1; subst h2; exact hy)
    · rw [hbd] at h2
      rcases List.mem_cons.1 h2 with rfl | h2
      · exact hep h1
      · exact hnp x h2 h1
    · rw [hbd] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · unfold freshE at hf; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf; exact hf.1
      · exact htb x hx

/-! ## The class -/

/-- The source for the typing rules: the functions of `Es` have their signatures. -/
def tP (Es : List MemCall) (ds : List (Decl .impure)) : IProg :=
  { progC ds with decl? := fun f => match (progC ds).decl? f with
      | some d => some d
      | none => (Es.find? (·.name == f)).map fun e => stD (exDecl e) }

/-- **The class of source programs**, on the declarations that `root` reaches:

* the names of the functions are distinct, and each called name is declared or a builtin of the list `natPrimsC`;
* each declaration is typed code with object parameters and an object result, and the alternatives of a `match` are distinct;
* the main function is declared and has no parameters; a closure is made of a function with less than 8190 parameters;
* no two names have the same symbol, and no symbol is one of the runtime, begins with `_rcb_re`, or is another
  symbol with `._clo` behind it;
* the size (calls, closures, and constructor applications twice) is below 5·10^11.

There is no condition on names of variables. `Es`: the functions that the emitter supplies; the program may call them, and no
declaration has the name or the symbol of one. -/
def classX (Es : List MemCall) (root : Name) (ds : List (Decl .impure)) : Bool :=
  let R := reachD root ds
  let Ks := keep R ds
  let Bs := (bsOf R ds).filter fun f => !(Es.any fun e => e.name == f)
  let Cs := cloN Ks
  let L := Ks.map (·.name) ++ (Bs ++ Es.map (·.name))
  decide (ds.map (·.name)).Nodup && Bs.all (fun f => decide (f ∈ natPrimsC)) &&
  Ks.all (fun d => tyD (tP Es ds) natPrimsC d && !rtSym (sy d.name) && (!Cs.contains d.name || decide (d.params.size < 8190))) &&
  Ks.any (fun d => decide (d.name = root) && decide (d.params.size = 0)) &&
  nodupS (L.map sy) && L.all (fun f => !fixSyms.contains (sy f)) &&
  Cs.all (fun g => L.all fun f => decide (sy g ++ "._clo" ≠ sy f)) &&
  decide (sizeP Ks < 500000000000) && Cs.all fun g => (Ks.map (·.name)).contains g

/-- The class for the route without arrays. -/
def classS (root : Name) (ds : List (Decl .impure)) : Bool := classX [] root ds

theorem sum_filter_le {α : Type} {p q : α → Bool} {f g : α → Nat} : ∀ {l : List α}, (∀ a ∈ l, p a = true → q a = true) →
    (∀ a ∈ l, p a = true → f a ≤ g a) → ((l.filter p).map f).sum ≤ ((l.filter q).map g).sum
  | [], _, _ => Nat.le_refl _
  | a :: l, h, h' => by
    have ih := sum_filter_le (l := l) (fun b hb => h b (List.mem_cons_of_mem _ hb)) fun b hb => h' b (List.mem_cons_of_mem _ hb)
    rw [List.filter_cons, List.filter_cons]
    by_cases hp : p a = true
    · rw [if_pos hp, if_pos (h a List.mem_cons_self hp), List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      exact Nat.add_le_add (h' a List.mem_cons_self hp) ih
    · rw [if_neg hp]
      split
      · rw [List.map_cons, List.sum_cons]; omega
      · exact ih

section
variable {e : FVarId} {root : Name} {ds : List (Decl .impure)}

theorem refsD_uq (d : Decl .impure) : ∀ g ∈ refsD (uqD d), g ∈ refsD d := fun g hg => by
  cases hv : d.value with
  | extern x =>
    have : uqD d = d := by unfold uqD; rw [hv]
    rw [this] at hg; exact hg
  | code b =>
    have h1 : (uqD d).value = .code (uqB d b) := by rw [uqD_code hv]
    exact (mem_refsD_callees hv).2 ((sb_uqC _ _ b).calls g ((mem_refsD_callees h1).1 hg))

theorem uqP_names (ds : List (Decl .impure)) : (uqP ds).map (·.name) = ds.map (·.name) := by
  unfold uqP; rw [List.map_map]; exact List.map_congr_left fun d _ => uqD_name d

/-- The pass reaches no new names. -/
theorem reachD_uq (hn : (ds.map (·.name)).Nodup) : ∀ f ∈ reachD root (uqP ds), f ∈ reachD root ds := by
  obtain ⟨h1, -, h3⟩ := reachD_closed root hn
  refine reachD_sound h1 fun f hf g hg => h3 f hf g ?_
  unfold refsN at hg ⊢
  rw [uqP_decl] at hg
  cases hd : (progC ds).decl? f with
  | none => rw [hd] at hg; cases hg
  | some d => rw [hd] at hg; exact refsD_uq d g hg

theorem srcD_uq : srcD e root (uqP ds) = (keep (reachD root (uqP ds)) ds).map (outD e) := by
  show (keep _ (uqP ds)).map (subD e) = _
  have : keep (reachD root (uqP ds)) (uqP ds) = (keep (reachD root (uqP ds)) ds).map uqD := by
    generalize reachD root (uqP ds) = R
    unfold keep uqP
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun d _ => ?_
    show R.contains (uqD d).name = _
    rw [uqD_name]
  rw [this, List.map_map]; rfl

theorem sigO_out {P P' : IProg} {f : Name} (h : P'.decl? f = (P.decl? f).map (outD e)) : sigO P' f = sigO P f := by
  unfold sigO
  rw [h]
  cases P.decl? f with
  | none => rfl
  | some d =>
    dsimp only [Option.map_some]
    cases hv : d.value with
    | extern x =>
      have : outD e d = d := by
        have h1 : uqD d = d := by unfold uqD; rw [hv]
        unfold outD subD; rw [h1, hv]
      rw [this, hv]
    | code b =>
      rw [outD_code hv]
      dsimp only
      rw [mapM_types (rnPl_types d.params.toList 0)]
      cases d.params.toList.mapM (fun p => rtyOf p.type) with
      | error _ => rfl
      | ok ps => cases rtyOf d.type with
        | error _ => rfl
        | ok t => cases t <;> rfl

/-- The names that the source calls and that it does not declare, without those of `Es`. -/
def bsX (Es : List MemCall) (root : Name) (ds : List (Decl .impure)) : List Name :=
  (bsOf (reachD root ds) ds).filter fun f => !(Es.any fun e => e.name == f)

theorem mem_bsX {Es : List MemCall} {f : Name} : f ∈ bsX Es root ds ↔
    f ∈ bsOf (reachD root ds) ds ∧ ∀ e ∈ Es, f ≠ e.name := by
  unfold bsX
  rw [List.mem_filter]
  refine and_congr_right fun _ => ?_
  simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
  exact ⟨fun h e he h1 => h e he h1.symm, fun h e he h1 => h e he h1.symm⟩

/-- **After the pass a program of the class is in the class of `infer_accepts`.** -/
theorem classX_sound {Es : List MemCall} (hE : ExOK Es) {rrd : RCB.RMode} (hf : freshE e = true) (h : classX Es root ds = true) :
    (closedB root (reachD root (uqP ds)) (uqP ds) = true ∧
      (∀ d ∈ keep (reachD root (uqP ds)) (uqP ds), okD e d = true) ∧
      root ∈ (srcD e root (uqP ds)).map (·.name)) ∧
    ProgOK Es (srcD e root (uqP ds)) root (bsX Es root (uqP ds)) rrd ∧
      SymOK (srcD e root (uqP ds)) (bsX Es root (uqP ds) ++ Es.map (·.name)) ∧
      ∀ d ∈ srcD e root (uqP ds), d.name ∈ cloN (srcD e root (uqP ds)) → d.params.size < 8190 := by
  unfold classX at h
  dsimp only at h
  rw [show ((bsOf (reachD root ds) ds).filter fun f => !(Es.any fun e => e.name == f)) = bsX Es root ds from rfl] at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq,
    List.contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hB⟩, hD⟩, hr⟩, hsy⟩, hfx⟩, hcl⟩, hk⟩, hcs⟩ := h
  have hne : ∀ d ∈ keep (reachD root ds) ds, ∀ e ∈ Es, d.name ≠ e.name := fun d hd e he h1 => by
    have := nodup_of_map (nodupS_sound hsy)
    exact (List.nodup_append.1 this).2.2 _ (List.mem_map.2 ⟨d, hd, rfl⟩) _
      (List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩)) h1
  have hi := inj_of_nodup (nodupS_sound hsy)
  have hn' : ((uqP ds).map (·.name)).Nodup := by rw [uqP_names]; exact hn
  have hsub := reachD_uq (root := root) hn
  obtain ⟨c1, -, c3⟩ := reachD_closed root hn'
  have hcB := closedB_reachD root hn'
  have hmem : ∀ d' ∈ srcD e root (uqP ds), ∃ d ∈ keep (reachD root ds) ds, d.name ∈ reachD root (uqP ds) ∧ d' = outD e d :=
    fun d' hd' => by
      rw [srcD_uq] at hd'
      obtain ⟨d, h1, rfl⟩ := List.mem_map.1 hd'
      obtain ⟨h2, h3⟩ := List.mem_filter.1 h1
      have h3 := List.contains_iff_mem.1 h3
      exact ⟨d, List.mem_filter.2 ⟨h2, List.contains_iff_mem.2 (hsub _ h3)⟩, h3, rfl⟩
  have hbs : ∀ f ∈ bsOf (reachD root (uqP ds)) (uqP ds), f ∈ bsOf (reachD root ds) ds := fun f h1 => by
    obtain ⟨h2, h3⟩ := List.mem_filter.1 h1
    refine List.mem_filter.2 ⟨hsub f h2, ?_⟩
    rw [uqP_decl] at h3
    simpa using h3
  have hbx : ∀ f ∈ bsX Es root (uqP ds), f ∈ bsX Es root ds := fun f h1 =>
    mem_bsX.2 ⟨hbs f (mem_bsX.1 h1).1, (mem_bsX.1 h1).2⟩
  have hL : ∀ f ∈ (srcD e root (uqP ds)).map (·.name) ++ (bsX Es root (uqP ds) ++ Es.map (·.name)),
      f ∈ (keep (reachD root ds) ds).map (·.name) ++ (bsX Es root ds ++ Es.map (·.name)) := fun f h1 => by
    rcases List.mem_append.1 h1 with h1 | h1
    · obtain ⟨d', h2, rfl⟩ := List.mem_map.1 h1
      obtain ⟨d, h3, -, rfl⟩ := hmem d' h2
      exact List.mem_append_left _ (List.mem_map.2 ⟨d, h3, (outD_name e d).symm⟩)
    · exact List.mem_append_right _ ((List.mem_append.1 h1).elim (fun h => List.mem_append_left _ (hbx f h))
        fun h => List.mem_append_right _ h)
  have hbody : ∀ d ∈ keep (reachD root ds) ds, ∃ b, bodyD d = b ∧ bodyD (outD e d) = subB e (uqB d b) := fun d h1 => by
    obtain ⟨b, hv, -⟩ := tyD_code (hD d h1).1.1
    exact ⟨b, by unfold bodyD; rw [hv], outD_body hv⟩
  have hclo : ∀ g ∈ cloN (srcD e root (uqP ds)), g ∈ cloN (keep (reachD root ds) ds) := fun g h1 => by
    obtain ⟨d', h2, h3⟩ := List.mem_flatMap.1 h1
    obtain ⟨d, h4, -, rfl⟩ := hmem d' h2
    obtain ⟨b, h5, h6⟩ := hbody d h4
    refine List.mem_flatMap.2 ⟨d, h4, ?_⟩
    rw [h5]; rw [h6] at h3
    exact (sb_uqC _ _ b).paps g ((mem_paps_subB e _ g).1 h3)
  have hdecl : ∀ f ∈ reachD root (uqP ds), (progC (srcD e root (uqP ds))).decl? f = ((progC ds).decl? f).map (outD e) :=
    fun f h1 => by
      show (progC (dsOf e _ (uqP ds))).decl? f = _
      rw [dsOf_decl, keep_decl h1, uqP_decl, Option.map_map]; rfl
  have hcal : ∀ d ∈ srcD e root (uqP ds), ∀ f ∈ RCB.callees (bodyD d), f ∈ reachD root (uqP ds) := fun d' h1 f h2 => by
    obtain ⟨d, h3, h4, rfl⟩ := hmem d' h1
    obtain ⟨b, hv, -⟩ := tyD_code (hD d h3).1.1
    have hd0 : uqD d ∈ uqP ds := List.mem_map.2 ⟨d, (List.mem_filter.1 h3).1, rfl⟩
    refine c3 d.name h4 f ?_
    have := refsN_of_nodup hn' _ hd0
    rw [uqD_name] at this
    rw [this]
    refine (mem_refsD_callees (b := uqB d b) (by rw [uqD_code hv])).2 ?_
    rw [outD_body hv] at h2
    exact (mem_callees_subB e _ f).1 h2
  have hroot : ∃ d ∈ srcD e root (uqP ds), d.name = root ∧ d.params.size = 0 := by
    obtain ⟨d, h1, h2, h3⟩ := hr
    refine ⟨outD e d, ?_, by rw [outD_name]; exact h2, by rw [outD_size]; exact h3⟩
    rw [srcD_uq]
    exact List.mem_map.2 ⟨d, List.mem_filter.2 ⟨(List.mem_filter.1 h1).1, List.contains_iff_mem.2 (by rw [h2]; exact c1)⟩, rfl⟩
  have hsz : sizeP (srcD e root (uqP ds)) < 500000000000 := by
    refine Nat.lt_of_le_of_lt ?_ hk
    rw [srcD_uq]
    unfold sizeP
    rw [List.map_map]
    refine sum_filter_le (fun d _ h1 => List.contains_iff_mem.2 (hsub _ (List.contains_iff_mem.1 h1))) fun d h1 h2 => ?_
    obtain ⟨b, h5, h6⟩ := hbody d (List.mem_filter.2 ⟨h1, List.contains_iff_mem.2 (hsub _ (List.contains_iff_mem.1 h2))⟩)
    show (workC (bodyD (outD e d))).length ≤ _
    rw [h5, h6, workC_subB]
    exact (sb_uqC _ _ b).work
  refine ⟨?_, ⟨fun d' h1 => ?_, fun d' h1 => ?_, ?_, fun f h1 => hB f (hbx f h1), hroot, conn_srcD hcB, fun d' h1 => ?_,
    calls_of_size hsz, hE, fun d' h1 e' he' => ?_, fun f h1 => (mem_bsX.1 h1).2, fun f h1 => ?_⟩,
    ⟨fun f h1 g h2 => hi f (hL f h1) g (hL g h2), fun g h1 f h2 => hcl g (hclo g h1) f (hL f h2),
      fun f h1 => hfx f (hL f h1)⟩, fun d' h1 h2 => ?_⟩
  · refine ⟨hcB, fun d' h1 => ?_, ?_⟩
    · obtain ⟨h2, h3⟩ := List.mem_filter.1 h1
      obtain ⟨d, h4, rfl⟩ := List.mem_map.1 h2
      have h5 := hsub _ (List.contains_iff_mem.1 h3)
      rw [uqD_name] at h5
      obtain ⟨b, hv, -, -, ht, -⟩ := tyD_code (hD d (List.mem_filter.2 ⟨h4, List.contains_iff_mem.2 h5⟩)).1.1
      have hp : e ∉ declParams (uqD d) := fun h6 => by
        have h7 := outD_params (e := e) hv
        have h8 : declParams (outD e d) = declParams (uqD d) := by rw [outD_code hv, uqD_code hv]; rfl
        rw [← h8, h7] at h6
        obtain ⟨i, -, -, h9⟩ := mem_uNs.1 h6; exact freshE_ne hf i h9
      have hO : okC e true (uqB d b) = true := okC_uqC _ _ (freshE_ne hf) _ _ _ b ht
      unfold okD
      rw [show (uqD d).value = .code (uqB d b) by rw [uqD_code hv]]
      simp [hp, hO]
    · obtain ⟨d, h1, h2, -⟩ := hroot
      exact List.mem_map.2 ⟨d, h1, h2⟩
  · obtain ⟨d, h2, -, rfl⟩ := hmem d' h1
    refine declOK_out hf (hD d h2).1.1 (fun f h3 => ?_) fun g h3 => List.mem_flatMap.2 ⟨_, h1, h3⟩
    have h4 := hcal _ h1 f h3
    have h5 := hdecl f h4
    cases h0 : (progC ds).decl? f with
    | some d0 =>
      have hm : d0 ∈ keep (reachD root ds) ds := by
        obtain ⟨h6, h7⟩ := progC_some h0
        exact List.mem_filter.2 ⟨h6, List.contains_iff_mem.2 (hsub _ (by rw [h7]; exact h4))⟩
      obtain ⟨b, hv, -⟩ := tyD_code (hD d0 hm).1.1
      have h6 : (tP Es ds).decl? f = some d0 := by unfold tP; dsimp only; rw [h0]
      have h7 : (pS Es (srcD e root (uqP ds))).decl? f = some (outD e d0) := by
        refine stP_code (b := subB e (uqB d0 b)) ?_ (by rw [outD_code hv])
        rw [pX_decl, h5, h0]; rfl
      exact ⟨sigO_out (by rw [h6, h7]; rfl), by rw [h6, h7]; simp, fun h8 => by rw [h7] at h8; cases h8⟩
    | none =>
      rw [h0, Option.map_none] at h5
      have h6 : (tP Es ds).decl? f = (Es.find? (·.name == f)).map fun e => stD (exDecl e) := by
        unfold tP; dsimp only; rw [h0]
      have h7 : (pS Es (srcD e root (uqP ds))).decl? f = (Es.find? (·.name == f)).map fun e => stD (exDecl e) := by
        show ((pX Es (srcD e root (uqP ds))).decl? f).map stD = _
        rw [pX_decl, h5]
        dsimp only
        rw [Option.map_map]; rfl
      refine ⟨by unfold sigO; rw [h6, h7], by rw [h6, h7], fun h8 => mem_bsX.2 ⟨List.mem_filter.2 ⟨h4, ?_⟩, fun e' he' h9 => ?_⟩⟩
      · rw [uqP_decl, h0]; rfl
      · rw [h7, Option.map_eq_none_iff, List.find?_eq_none] at h8
        exact h8 e' he' (by simp [h9])
  · obtain ⟨d, h2, -, rfl⟩ := hmem d' h1
    obtain ⟨b, hv, -, -, -, hd⟩ := tyD_code (hD d h2).1.1
    rw [outD_body hv, distC_subB]
    exact (sb_uqC _ _ b).dist hd
  · rw [srcD_uq, List.map_map]
    have : (fun d : Decl .impure => d.name) ∘ outD e = (·.name) := funext fun d => outD_name e d
    rw [this]
    exact (List.filter_sublist.map _).nodup hn
  · obtain ⟨d, h2, -, rfl⟩ := hmem d' h1
    rw [outD_name]; exact (hD d h2).1.2
  · obtain ⟨d, h2, -, rfl⟩ := hmem d' h1
    rw [outD_name]; exact hne d h2 e' he'
  · obtain ⟨d', h2, h3⟩ := List.mem_flatMap.1 h1
    have h4 := hcal _ h2 f (pap_callees f _ h3)
    obtain ⟨d, h5, rfl⟩ := List.mem_map.1 (hcs f (hclo f h1))
    refine List.mem_map.2 ⟨outD e d, ?_, outD_name e d⟩
    rw [srcD_uq]
    exact List.mem_map.2 ⟨d, List.mem_filter.2 ⟨(List.mem_filter.1 h5).1, List.contains_iff_mem.2 h4⟩, rfl⟩
  · obtain ⟨d, h3, -, rfl⟩ := hmem d' h1
    rw [outD_size]
    refine (hD d h3).2.resolve_left fun h4 => h4 ?_
    have := hclo _ h2
    rwa [outD_name] at this

theorem bsX_nil : bsX [] root ds = bsOf (reachD root ds) ds := by unfold bsX; simp

/-- `classX_sound` for the route without arrays. -/
theorem classS_sound {rrd : RCB.RMode} (hf : freshE e = true) (h : classS root ds = true) :
    srcB e root (uqP ds) = true ∧
    ProgOK [] (srcD e root (uqP ds)) root (bsOf (reachD root (uqP ds)) (uqP ds)) rrd ∧
      SymOK (srcD e root (uqP ds)) (bsOf (reachD root (uqP ds)) (uqP ds)) ∧
      ∀ d ∈ srcD e root (uqP ds), d.name ∈ cloN (srcD e root (uqP ds)) → d.params.size < 8190 := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := classX_sound (rrd := rrd) .nil hf h
  rw [bsX_nil] at h4 h5
  rw [List.map_nil, List.append_nil] at h5
  refine ⟨?_, h4, h5, h6⟩
  unfold srcB
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨h1, h2⟩, h4.prim⟩, h3⟩

/-- **The checks of the source and of the counted program accept every program of the class after `uqP`**, for all kinds of
    the emitter with borrowed projections. -/
theorem classS_accepts {K : Kd} (hp : K.projB = true) (hf : freshE e = true) (h : classS root ds = true) :
    srcB e root (uqP ds) = true ∧ cntGate root (cntOf e root (uqP ds) K) = true := by
  obtain ⟨h0, h1, h2, h3⟩ := classS_sound (rrd := K.rrd) hf h
  refine ⟨h0, ?_⟩
  rw [cntOf_eq]
  exact infer_accepts h1 hp h2 rfl h3

end

end PureVeir.Proof.RcMain.Gate
