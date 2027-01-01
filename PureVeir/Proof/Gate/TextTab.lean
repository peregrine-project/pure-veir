module

public import PureVeir.Proof.Gate.TextFin
public import PureVeir.Proof.Loop.Front

/-!
# A table of functions passes the checks of the text

`EntK` lists the kinds of functions of a table: the compiled declarations (`FnG`), the functions of closures, reset and reuse
(`TyF` and `InlF`, no call of themselves), the fixed functions (`finB`). `TabOK` is a table of such functions with
distinct symbols. `TabOK.checks`: it passes `loopChk` and `rcOutL`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcLink (opDef gam Sigs fnTyB blockTyB opTyB opCallB sgRt sgRC sgOf ptrN rtBodies typedRC)
open PureVeir.Proof.Loop
open PureVeir.Proof.RcTag (tagOK tagT tagOKT natTagLit_name)

/-! ## The types in a larger table -/

theorem opTyB_mono {sg sg' : Sigs} {G : String → Option MTy} {o : MOp} (h : opTyB sg G o = true)
    (h1 : ∀ s v, sg.ty s = some v → sg'.ty s = some v) (h2 : sg.ci = true → sg'.ci = true)
    (h3 : ∀ n, sg.cn n = true → sg'.cn n = true) : opTyB sg' G o = true := by
  unfold opTyB at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have h := h.2
  cases o <;> try exact h
  · rename_i r t f as
    simp only [opCallB] at h ⊢
    split at h
    · rename_i ps rt he; rw [h1 _ _ he]; exact h
    · cases h
  · rename_i r t f as
    simp only [opCallB, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨⟨h2 h.1.1, h.1.2⟩, h.2.imp id fun h => ⟨h3 _ h.1, h.2⟩⟩

/-- **The types of a function hold in a larger table.** -/
theorem fnTyB_mono {sg sg' : Sigs} {fn : MFunc} (h : fnTyB sg fn = true) (h1 : ∀ s v, sg.ty s = some v → sg'.ty s = some v)
    (h2 : sg.ci = true → sg'.ci = true) (h3 : ∀ n, sg.cn n = true → sg'.cn n = true) : fnTyB sg' fn = true := by
  unfold fnTyB at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  refine ⟨List.all_eq_true.2 fun b hb => ?_, h.2⟩
  have h4 := List.all_eq_true.1 h.1 b hb
  unfold blockTyB at h4 ⊢
  simp only [Bool.and_eq_true] at h4 ⊢
  exact ⟨⟨h4.1.1, List.all_eq_true.2 fun o ho => opTyB_mono (List.all_eq_true.1 h4.1.2 o ho) h1 h2 h3⟩, h4.2⟩

/-! ## The function of the final table -/

/-- The function that the knot runs. -/
def finF (on lp : Bool) (fn : MFunc) : MFunc := RcTag.tagFn on (inlineDec (loopFnIf lp fn))

theorem tableLT_eq (on lp : Bool) (t : List (ByteArray × MFunc)) :
    tableLT false on lp t = t.map fun q => (q.1, finF on lp q.2) := by
  simp [tableLT, tableLA, loopT, tagT, finF, Arena.alcFn, Function.comp_def]

/-- With the flag, not the symbol of a builtin with a form on tagged words. -/
def natN (on : Bool) (s : String) : Prop := on = true → ∀ g ∈ natTagPrims, mangle (nameStr g) ≠ s

theorem tagFn_id {on : Bool} {fn : MFunc} (h : natN on fn.name) : RcTag.tagFn on fn = fn := by
  cases on with
  | false => rfl
  | true =>
    show (natTagFns.find? (·.name == fn.name)).getD fn = fn
    rw [List.find?_eq_none.2]
    · rfl
    · intro g hg
      obtain ⟨x, hx, h1⟩ := List.mem_filterMap.1 hg
      rw [natTagLit_name h1]
      simpa using h rfl x hx

theorem tagOK_id {fn : MFunc} (h : natN true fn.name) : tagOK fn = true :=
  List.all_eq_true.2 fun g hg => by
    rw [Bool.or_eq_true, bne_iff_ne]; exact .inl (h rfl g hg)

theorem loopIf_keep (lp : Bool) (fn : MFunc) : (loopFnIf lp fn).name = fn.name ∧ (loopFnIf lp fn).params = fn.params ∧
    (loopFnIf lp fn).ret = fn.ret := by
  cases lp with
  | false => exact ⟨rfl, rfl, rfl⟩
  | true =>
    show (loopFn fn).name = _ ∧ (loopFn fn).params = _ ∧ (loopFn fn).ret = _
    rcases loopFn_cases fn with h | ⟨b, bs, -, h⟩ <;> rw [h] <;> exact ⟨rfl, rfl, rfl⟩

/-- The name and the types of the parameters and of the result stay. -/
def Keep (on lp : Bool) (fn : MFunc) : Prop :=
  (finF on lp fn).name = fn.name ∧ (finF on lp fn).params = fn.params ∧ (finF on lp fn).ret = fn.ret

theorem finF_id {on lp : Bool} {fn : MFunc} (h : natN on fn.name) : finF on lp fn = inlineDec (loopFnIf lp fn) :=
  tagFn_id (fn := inlineDec (loopFnIf lp fn)) (by
    rw [show (inlineDec (loopFnIf lp fn)).name = fn.name from (loopIf_keep lp fn).1]; exact h)

theorem keep_id {on lp : Bool} {fn : MFunc} (h : natN on fn.name) : Keep on lp fn := by
  unfold Keep; rw [finF_id h]; exact loopIf_keep lp fn

/-- One parameter is a pointer, and then so is the result. -/
def OneP (fn : MFunc) : Prop := fn.params.length ≠ 1 ∨ (fn.params = [.ptr] ∧ fn.ret = .ptr)

theorem OneP.of_ptrs {fn : MFunc} {n : Nat} (h : fn.params = List.replicate n .ptr) (hr : fn.ret = .ptr) : OneP fn := by
  unfold OneP
  rw [h, List.length_replicate]
  by_cases hn : n = 1
  · subst hn; exact .inr ⟨rfl, hr⟩
  · exact .inl hn

/-! ## The facts of a function -/

/-- What the checks ask of a function, for the signatures `S`; the types apart. -/
structure EntF (on lp : Bool) (fn : MFunc) : Prop where
  loop : lp = true → loopOK fn = true
  comm : lp = true → loopFn (inlineDec fn) = inlineDec (loopFn fn)
  inl : inlOK (loopFnIf lp fn) = true
  tag : on = true → tagOK (inlineDec (loopFnIf lp fn)) = true
  ne : (finF on lp fn).blocks.isEmpty = false
  one : OneP fn

variable {S : String → Option (List MTy × MTy)} {on lp : Bool}

theorem TyF.ne {f : MFunc} (h : TyF S f) : f.blocks.isEmpty = false := by
  obtain ⟨b, bs, h, -⟩ := h.entry; rw [h]; rfl

/-- From the two properties of the function with loops. -/
theorem ent_of {fn : MFunc} (h1 : TyF S (loopFnIf lp fn)) (h2 : InlF (loopFnIf lp fn)) (hN : natN on fn.name)
    (hl : lp = true → loopOK fn = true) (hc : lp = true → loopFn (inlineDec fn) = inlineDec (loopFn fn)) (ho : OneP fn) :
    EntF on lp fn ∧ ∀ sg : Sigs, (∀ s v, S s = some v → sg.ty (sym s) = some v) → fnTyB sg (finF on lp fn) = true := by
  have h3 := h1.inl h2
  refine ⟨⟨hl, hc, h2.ok, fun h => tagOK_id ?_, by rw [finF_id hN]; exact h3.ne, ho⟩, fun sg hs => ?_⟩
  · subst h
    rw [show (inlineDec (loopFnIf lp fn)).name = fn.name from (loopIf_keep lp fn).1]; exact hN
  · rw [finF_id hN]; exact h3.tyB hs

/-- **A compiled declaration.** -/
theorem ent_gen {fn : MFunc} {M : LT} (h : FnG S fn M) (hn : fn.name ≠ "pg_dec") (hS : S fn.name = some (fn.params, fn.ret))
    (hN : natN on fn.name) (ho : OneP fn) :
    EntF on lp fn ∧ ∀ sg : Sigs, (∀ s v, S s = some v → sg.ty (sym s) = some v) → fnTyB sg (finF on lp fn) = true := by
  refine ent_of ?_ ?_ hN (fun _ => h.loopOK) (fun _ => h.loop_comm hn) ho
  · cases lp with
    | false => exact h.tyF
    | true => exact h.loop_tyF hS
  · cases lp with
    | false => exact h.inlF hn
    | true => exact h.loop_inlF hn

theorem loopOK_id {fn : MFunc} (h : loopFn fn = fn) : loopOK fn = true := by
  unfold loopOK; rw [decide_eq_true h]; rfl

/-- **A function of a closure, reset or reuse.** -/
theorem ent_lit {fn : MFunc} (h1 : TyF S fn) (h2 : InlF fn) (hs : NoSelf fn) (hN : natN on fn.name) (ho : OneP fn) :
    EntF on lp fn ∧ ∀ sg : Sigs, (∀ s v, S s = some v → sg.ty (sym s) = some v) → fnTyB sg (finF on lp fn) = true := by
  obtain ⟨h3, h4⟩ := noSelf_loop h2.name hs
  have h5 : loopFnIf lp fn = fn := by cases lp <;> first | rfl | exact h3
  refine ent_of (by rw [h5]; exact h1) (by rw [h5]; exact h2) hN (fun _ => loopOK_id h3) (fun _ => by rw [h3, h4]) ho

/-- **A fixed function.** -/
theorem ent_fin {fn : MFunc} {sg : Sigs} (h : finB sg fn = true) (ho : oneB fn = true) :
    EntF on lp fn ∧ Keep on lp fn ∧ fnTyB sg (finF on lp fn) = true := by
  unfold finB at h
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  have hs : NoSelf fn := fun b hb r t as ho => by
    have := List.all_eq_true.1 (List.all_eq_true.1 h2 b hb) _ ho
    simp [isSelf] at this
  obtain ⟨h10, h11⟩ := noSelf_loop h1 hs
  have h12 : loopFnIf lp fn = fn := by cases lp <;> first | rfl | exact h10
  have h13 : finF on lp fn = RcTag.tagFn on (inlineDec fn) := by unfold finF; rw [h12]
  refine ⟨⟨fun _ => loopOK_id h10, fun _ => by rw [h10, h11], by rw [h12]; exact h4, fun _ => by rw [h12]; exact h7, ?_, ?_⟩, ?_, ?_⟩
  · rw [h13]; cases on
    · exact h3
    · exact h9
  · simpa [oneB, OneP] using ho
  · unfold Keep; rw [h13]; cases on
    · exact ⟨rfl, rfl, rfl⟩
    · exact h8
  · rw [h13]; cases on
    · exact h5
    · exact h6

/-! ## A table -/

/-- The signatures of the final table. -/
def tS (on lp : Bool) (t : List (ByteArray × MFunc)) (s : String) : Option (List MTy × MTy) :=
  sgRC (fueled 0 (tableLT false on lp t)) (sym s)

/-- The kinds of functions; `ap` is the `pg_apply_1` of the table. -/
inductive EntK (ap : MFunc) (S : String → Option (List MTy × MTy)) (on : Bool) (t : List (ByteArray × MFunc)) (fn : MFunc) : Prop
  | gen (M : LT) (h : FnG S fn M) (hN : natN on fn.name) (ho : OneP fn)
  | lit (h1 : TyF S fn) (h2 : InlF fn) (hs : NoSelf fn) (hN : natN on fn.name) (ho : OneP fn)
  | fin (x : Bool) (h : finB ⟨sgE x, false, fun _ => false⟩ fn = true) (ho : oneB fn = true)
      (hx : x = true → (sym "pg_arr_excl", ArrFn.exclFn) ∈ t ∧ (sym "pg_bytes_excl", BytFn.exclFn) ∈ t)
  | app (h : fn = ap)

/-- What makes the signatures of a table those of its functions. -/
structure TabS (ap : MFunc) (on lp : Bool) (t : List (ByteArray × MFunc)) : Prop where
  nd : (t.map (·.1)).Nodup
  key : ∀ q ∈ t, q.1 = sym q.2.name
  names : ∀ q ∈ t, q.2.name ∉ rcNames ∧ q.2.name ∉ rtNames
  keep : ∀ q ∈ t, Keep on lp q.2
  app : (sym "pg_apply_1", ap) ∈ t
  apS : ap.params = [.ptr, .ptr] ∧ ap.ret = .ptr

variable {t : List (ByteArray × MFunc)} {ap : MFunc}

theorem sgRt_no {s : String} (h : s ∉ rcNames) : sgRt (sym s) = none := by
  obtain ⟨h1, h2, h3, h4⟩ := rcNames_sound h
  simp [sgRt, h1, h2, h3, h4]

/-- **The signature of a function of the table.** -/
theorem TabS.look (h : TabS ap on lp t) {q : ByteArray × MFunc} (hq : q ∈ t) : tS on lp t q.2.name = some (q.2.params, q.2.ret) := by
  have h1 : (q.1, finF on lp q.2) ∈ tableLT false on lp t := by
    rw [tableLT_eq]; exact List.mem_map.2 ⟨q, hq, rfl⟩
  have h2 : ((tableLT false on lp t).map (·.1)).Nodup := by
    rw [tableLT_eq, List.map_map]; exact h.nd
  unfold tS sgRC
  rw [sgRt_no (h.names q hq).1, ← h.key q hq, fueled_find 0 (find_of_mem h2 h1)]
  show some ((finF on lp q.2).params, (finF on lp q.2).ret) = _
  rw [(h.keep q hq).2.1, (h.keep q hq).2.2]

theorem tS_rt {s : String} {v : List MTy × MTy} (h : sgRt (sym s) = some v) : tS on lp t s = some v := by
  unfold tS sgRC; rw [h]

theorem sgRt_vals : sgRt (sym "pg_inc") = some ([.ptr], .ptr) ∧ sgRt (sym "pg_dec") = some ([.ptr], .ptr) ∧
    sgRt (sym "pg_alloc") = some ([.i 64], .ptr) := by decide +kernel

theorem uns_no : "pg_unsupported" ∉ rtNames := by decide +kernel

/-- An external function is found behind the table. -/
theorem TabS.ext (h : TabS ap on lp t) {s : ByteArray} {v : List MTy × MTy} (h0 : sgRt s = none)
    (hs : (rtExterns.find? (fun e => sym e.name == s)).map (fun e => (e.params, e.ret)) = some v) :
    sgRC (fueled 0 (tableLT false on lp t)) s = some v := by
  obtain ⟨e, he, h1⟩ := Option.map_eq_some_iff.1 hs
  have h2 : sym e.name = s := by simpa using List.find?_some he
  have h3 : e.name ∈ rtNames := List.mem_map.2 ⟨e, List.mem_of_find?_eq_some he, rfl⟩
  have h4 : (fueled 0 (tableLT false on lp t)).find? (fun q => q.1 == s) = none := by
    rw [List.find?_eq_none]
    intro q hq
    rw [tableLT_eq] at hq
    simp only [fueled, List.map_map, List.mem_map, Function.comp_def] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    simp only [beq_iff_eq]
    intro h5
    rw [h.key p hp, ← h2] at h5
    exact (h.names p hp).2 (sym_inj h5 ▸ h3)
  have h5 : s ≠ sym "pg_unsupported" := fun h5 => uns_no (sym_inj (h2.trans h5) ▸ h3)
  unfold sgRC
  rw [h0]
  simp only [h4, h5, ite_false]
  exact hs

/-- The signatures of the fixed functions are those of the table. -/
theorem TabS.sgE_le (h : TabS ap on lp t) {x : Bool} (hx : x = true → (sym "pg_arr_excl", ArrFn.exclFn) ∈ t ∧
    (sym "pg_bytes_excl", BytFn.exclFn) ∈ t) (s : ByteArray) (v : List MTy × MTy) (hs : sgE x s = some v) :
    sgRC (fueled 0 (tableLT false on lp t)) s = some v := by
  unfold sgE at hs
  split at hs
  · rename_i y hy; cases hs; unfold sgRC; rw [hy]
  · rename_i hy
    split at hs
    · rename_i h1
      rw [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨h2, h3⟩ := hx h1.1
      cases hs
      rcases h1.2 with rfl | rfl
      · exact h.look h2
      · exact h.look h3
    · exact h.ext hy hs

theorem TabS.apN (h : TabS ap on lp t) : ap.name = "pg_apply_1" := (sym_inj (h.key _ h.app)).symm

/-- `pg_apply_1` may call through a pointer with any number of registers from three on, if every function with so many
    parameters has only pointers. -/
theorem TabS.ptrs (h : TabS ap on lp t) (h3 : ∀ q ∈ t, 3 ≤ q.2.params.length →
    q.2.params = List.replicate q.2.params.length .ptr ∧ q.2.ret = .ptr) (n : Nat) (hn : 3 ≤ n) :
    ptrN (fueled 0 (tableLT false on lp t)) n = true := by
  unfold ptrN
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true hn, List.all_eq_true.2 fun q hq => ?_⟩
  rw [tableLT_eq] at hq
  simp only [fueled, List.map_map, List.mem_map, Function.comp_def] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  have h1 := h.keep p hp
  dsimp only
  rw [h1.2.1, h1.2.2]
  by_cases h2 : p.2.params.length = n
  · subst h2
    obtain ⟨h4, h5⟩ := h3 p hp hn
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact .inr ⟨h4, h5⟩
  · simp [h2]

/-- **The checks of the text hold** for a table of such functions. -/
theorem TabS.checks (h : TabS ap on lp t) (hA : EntF on lp ap ∧
    fnTyB ⟨sgRt, true, ptrN (fueled 0 (tableLT false on lp t))⟩ (finF on lp ap) = true)
    (hE : ∀ q ∈ t, EntK ap (tS on lp t) on t q.2) :
    loopChk lp t = true ∧ rcOutL false on lp t = true := by
  have hE' : ∀ q ∈ t, EntF on lp q.2 ∧ fnTyB (sgOf (fueled 0 (tableLT false on lp t)) (finF on lp q.2)) (finF on lp q.2) = true := by
    intro q hq
    have hn := h.names q hq
    have hd : q.2.name ≠ "pg_dec" := fun e => hn.1 (by rw [e]; decide)
    have hi : q.2.name ≠ "pg_inc" := fun e => hn.1 (by rw [e]; decide)
    by_cases ha : q.2 = ap
    · rw [ha]
      refine ⟨hA.1, ?_⟩
      have h4 : (finF on lp ap).name ∈ rtBodies := by rw [(h.keep _ h.app).1, h.apN]; decide
      unfold sgOf
      rw [ite_eq_left h4]
      exact hA.2
    · have h1 : q.2.name ≠ "pg_apply_1" := fun e => by
        have h2 := RcBlink.inj_of_nodup_map h.nd hq h.app (by rw [h.key q hq, e])
        exact ha (congrArg (·.2) h2)
      have h4 : (finF on lp q.2).name ∉ rtBodies := by
        rw [(h.keep q hq).1]
        simp only [rtBodies, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨hi, hd, h1⟩
      unfold sgOf
      rw [ite_eq_right h4]
      cases hE q hq with
      | gen M hg hN ho =>
        obtain ⟨h5, h6⟩ := ent_gen (on := on) (lp := lp) hg hd (h.look hq) hN ho
        exact ⟨h5, h6 _ fun _ _ h => h⟩
      | lit h1 h2 hs hN ho =>
        obtain ⟨h5, h6⟩ := ent_lit (on := on) (lp := lp) h1 h2 hs hN ho
        exact ⟨h5, h6 _ fun _ _ h => h⟩
      | fin x hf ho hx =>
        obtain ⟨h5, -, h6⟩ := ent_fin (on := on) (lp := lp) hf ho
        exact ⟨h5, fnTyB_mono h6 (h.sgE_le hx) (fun h => by cases h) fun _ h => by cases h⟩
      | app h5 => exact absurd h5 ha
  refine ⟨?_, ?_⟩
  · unfold loopChk loopOKT
    cases lp with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact ⟨fun q hq => ⟨h.key q hq, (hE' q hq).1.loop rfl⟩, fun q hq => (hE' q hq).1.comm rfl⟩
  · unfold rcOutL typedRC tagOKT
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_false, Bool.true_or, implies_true, and_true, Bool.or_eq_true]
    refine ⟨⟨⟨fun q hq => ?_, fun q hq => ?_⟩, fun q hq => ?_⟩, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      exact (hE' p hp).1.inl
    · rw [tableLT_eq] at hq
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq'
      have h1 := h.keep p hp
      refine ⟨⟨(hE' p hp).2, ?_⟩, ?_⟩
      · rw [decide_eq_true_eq, h1.1, h.key p hp]
      · simp only [decide_eq_true_eq]
        show (finF on lp p.2).params.length ≠ 1 ∨ (finF on lp p.2).params = [.ptr] ∧ (finF on lp p.2).ret = .ptr
        rw [h1.2.1, h1.2.2]; exact (hE' p hp).1.one
    · rw [tableLT_eq] at hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      rw [(hE' p hp).1.ne]; rfl
    · cases on with
      | false => exact .inl rfl
      | true =>
        refine .inr fun q hq => ?_
        obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq'
        exact (hE' p hp).1.tag rfl

end PureVeir.Proof.RcMain.Gate
