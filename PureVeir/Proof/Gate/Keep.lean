module

public import PureVeir.Proof.Gate.Names
public import PureVeir.Proof.Gate.Reach
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The calls that the passes keep

* `code_ind`: induction on code with one case for the code without calls.
* The references of a declaration (`refsD`, `closD`) are the called names and the names in closures.
* The reset/reuse pass and the masked resets keep the calls of the source; their number grows only by the
  resets and the reuses.
* The shapes that a pass collects are the reserved names that the code calls.
* `Lin`: code without calls, join points and `cases` (the bodies of the declared functions of reset and reuse);
  the later passes do not change its form.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Bor (pfT)

variable {Y : List FVarId}

/-! ## Induction on code -/

/-- Code without a continuation: it has no calls and no shapes. -/
structure Leaf (c : Code .impure) : Prop where
  callees : RCB.callees c = []
  pap : RCB.papNames c = []
  eff : effC c = []
  rr : RCB.rrShapes c = []
  rm : RCB.rmShapes c = []
  erase : RC.eraseRC c = c

theorem code_ind {m : Code .impure → Prop} (hl : ∀ d k, m k → m (.let d k))
    (hj : ∀ d k, m d.value → m k → m (.jp d k)) (hc : ∀ cs, (∀ a ∈ cs.alts.toList, m a.getCode) → m (.cases cs))
    (hu : ∀ x i y k h, m k → m (.uset x i y k h)) (hs : ∀ x i off y ty k h, m k → m (.sset x i off y ty k h))
    (hi : ∀ x n cc pp k h, m k → m (.inc x n cc pp k h)) (hd : ∀ x n cc pp o k h, m k → m (.dec x n cc pp o k h))
    (hL : ∀ c, Leaf c → m c) : ∀ c, m c
  | .let d k => hl d k (code_ind hl hj hc hu hs hi hd hL k)
  | .jp d k => hj d k (code_ind hl hj hc hu hs hi hd hL d.value) (code_ind hl hj hc hu hs hi hd hL k)
  | .cases cs => hc cs fun a ha => code_ind hl hj hc hu hs hi hd hL a.getCode
  | .uset x i y k h => hu x i y k h (code_ind hl hj hc hu hs hi hd hL k)
  | .sset x i off y ty k h => hs x i off y ty k h (code_ind hl hj hc hu hs hi hd hL k)
  | .inc x n cc pp k h => hi x n cc pp k h (code_ind hl hj hc hu hs hi hd hL k)
  | .dec x n cc pp o k h => hd x n cc pp o k h (code_ind hl hj hc hu hs hi hd hL k)
  | .jmp _ _ => hL _ (by constructor <;> simp [RCB.callees, RCB.papNames, effC, RCB.rrShapes, RCB.rmShapes, RC.eraseRC])
  | .return _ => hL _ (by constructor <;> simp [RCB.callees, RCB.papNames, effC, RCB.rrShapes, RCB.rmShapes, RC.eraseRC])
  | .unreach _ => hL _ (by constructor <;> simp [RCB.callees, RCB.papNames, effC, RCB.rrShapes, RCB.rmShapes, RC.eraseRC])
  | .oset .. => hL _ (by constructor <;> simp [RCB.callees, RCB.papNames, effC, RCB.rrShapes, RCB.rmShapes, RC.eraseRC])
  | .setTag .. => hL _ (by constructor <;> simp [RCB.callees, RCB.papNames, effC, RCB.rrShapes, RCB.rmShapes, RC.eraseRC])
  | .del .. => hL _ (by constructor <;> simp [RCB.callees, RCB.papNames, effC, RCB.rrShapes, RCB.rmShapes, RC.eraseRC])
  | .fun _ _ h => by cases h
termination_by c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf <;> omega)
    | (have := sizeOf_value_lt d; simp_wf; omega)
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 ha); have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)

/-! ## The alternatives of a `cases` -/

theorem callees_cases (cs : Cases .impure) :
    RCB.callees (.cases cs) = cs.alts.toList.flatMap fun a => RCB.callees a.getCode := by
  rw [RCB.callees]; exact flat_attach _ _

theorem toList_mapAlts (G : Alt .impure → Code .impure) (cs : Cases .impure) {β : Type} (g : Code .impure → List β) :
    ((mapAlts G cs).alts.toList.flatMap fun a => g a.getCode) = cs.alts.toList.flatMap fun a => g (G a) := by
  unfold mapAlts
  rw [RCPass.updateAlts_alts, Array.toList_map, List.flatMap_map]
  simp only [RCPass.altWith_getCode]

theorem length_flatMap_le {α β : Type} {f g : α → List β} : ∀ {l : List α},
    (∀ a ∈ l, (f a).length ≤ (g a).length) → (l.flatMap f).length ≤ (l.flatMap g).length
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append]
    have := h a List.mem_cons_self
    have := length_flatMap_le (f := f) (g := g) (l := l) fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

/-! ## The references of a declaration -/

theorem perm_flatMap {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, (f a).Perm (g a)) →
    (l.flatMap f).Perm (l.flatMap g)
  | [], _ => .refl _
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h a List.mem_cons_self).append (perm_flatMap fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- The references of code are its called names. -/
theorem effC_refs : ∀ c : Code .impure,
    ((effC c).filterMap fun | .ref f => some f | _ => none).Perm (RCB.callees c) := by
  refine code_ind (fun d k ih => ?_) (fun d k ih1 ih2 => ?_) (fun cs ih => ?_) (fun x i y k h ih => ?_)
    (fun x i off y ty k h ih => ?_) (fun x n cc pp k h ih => ?_) (fun x n cc pp o k h ih => ?_) fun c h => ?_
  · rw [effC, callees_let, List.filterMap_append]
    refine List.Perm.append ?_ ih
    cases d.value <;> exact .refl _
  · rw [effC, RCB.callees, List.filterMap_append]
    exact (ih2.append ih1).trans List.perm_append_comm
  · rw [effC_cases_eq, callees_cases, List.filterMap_flatMap]
    exact perm_flatMap ih
  · rw [effC, RCB.callees]; exact ih
  · rw [effC, RCB.callees]; exact ih
  · rw [effC, RCB.callees]; exact ih
  · rw [effC, RCB.callees]; exact ih
  · rw [h.eff, h.callees]; exact .refl _

theorem refsD_perm {d : Decl .impure} {b : Code .impure} (hv : d.value = .code b) :
    (refsD d).Perm (RCB.callees b) := by
  unfold refsD; rw [hv]; exact effC_refs b

theorem mem_refsD_callees {d : Decl .impure} {b : Code .impure} (hv : d.value = .code b) {f : Name} :
    f ∈ refsD d ↔ f ∈ RCB.callees b := (refsD_perm hv).mem_iff

/-- The companions of code are the names in its closures. -/
theorem effC_clos (f : Name) : ∀ c : Code .impure, .clo f ∈ effC c ↔ f ∈ RCB.papNames c := by
  refine code_ind (fun d k ih => ?_) (fun d k ih1 ih2 => ?_) (fun cs ih => ?_) (fun x i y k h ih => ?_)
    (fun x i off y ty k h ih => ?_) (fun x n cc pp k h ih => ?_) (fun x n cc pp o k h ih => ?_) fun c h => ?_
  · rw [effC, papNames_let, List.mem_append, ih]
    refine or_congr ?_ Iff.rfl
    cases d.value <;> simp [effL, eq_comm]
  · rw [effC, RCB.papNames, List.mem_append, List.mem_append, ih1, ih2, or_comm]
  · rw [effC_cases_eq, RCB.papNames, mem_flatMap_alts, List.mem_flatMap]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, (ih a ha).1 h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, (ih a ha).2 h⟩⟩
  · rw [effC, RCB.papNames]; exact ih
  · rw [effC, RCB.papNames]; exact ih
  · rw [effC, RCB.papNames]; exact ih
  · rw [effC, RCB.papNames]; exact ih
  · rw [h.eff, h.pap]; simp

theorem mem_closD_pap {d : Decl .impure} {b : Code .impure} (hv : d.value = .code b) {f : Name} :
    f ∈ closD d ↔ f ∈ RCB.papNames b := (mem_closD hv).trans (effC_clos f b)

/-- The names in closures are called names. -/
theorem pap_callees (f : Name) : ∀ c : Code .impure, f ∈ RCB.papNames c → f ∈ RCB.callees c := by
  refine code_ind (fun d k ih => ?_) (fun d k ih1 ih2 => ?_) (fun cs ih => ?_) (fun x i y k h ih => ?_)
    (fun x i off y ty k h ih => ?_) (fun x n cc pp k h ih => ?_) (fun x n cc pp o k h ih => ?_) fun c h => ?_
  · rw [papNames_let, callees_let, List.mem_append]
    rintro (⟨args, _, hv⟩ | h)
    · rw [hv]; exact .inl (List.mem_singleton.2 rfl)
    · exact .inr (ih h)
  · rw [RCB.papNames, RCB.callees, List.mem_append, List.mem_append]
    exact Or.imp ih1 ih2
  · rw [RCB.papNames, RCB.callees, mem_flatMap_alts, mem_flatMap_alts]
    exact fun ⟨a, ha, h⟩ => ⟨a, ha, ih a ha h⟩
  · rw [RCB.papNames, RCB.callees]; exact ih
  · rw [RCB.papNames, RCB.callees]; exact ih
  · rw [RCB.papNames, RCB.callees]; exact ih
  · rw [RCB.papNames, RCB.callees]; exact ih
  · rw [h.pap]; intro h; cases h

/-! ## The passes keep the calls -/

/-- **The reset/reuse pass keeps the calls of the source.** -/
theorem Rr.keeps {c c' : Code .impure} (h : Rr c c') : ∀ f ∈ RCB.callees c, f ∈ RCB.callees c' := by
  induction h with
  | refl c => exact fun _ h => h
  | trans _ _ ih1 ih2 => exact fun f h => ih2 f (ih1 f h)
  | «let» d k k' _ ih =>
    intro f h
    rw [callees_let] at h ⊢
    exact (List.mem_append.1 h).elim (List.mem_append_left _) fun h => List.mem_append_right _ (ih f h)
  | jp d b' k k' _ _ ihb ihk =>
    intro f h
    rw [RCB.callees] at h
    rw [RCB.callees, RCPass.funWith_value]
    exact (List.mem_append.1 h).elim (fun h => List.mem_append_left _ (ihb f h))
      fun h => List.mem_append_right _ (ihk f h)
  | cases cs G _ ih =>
    intro f h
    rw [callees_cases, List.mem_flatMap] at h
    rw [callees_cases, toList_mapAlts, List.mem_flatMap]
    obtain ⟨a, ha, h⟩ := h
    exact ⟨a, ha, ih a ha f h⟩
  | uset x i y k k' _ _ ih | sset x i off y ty k k' _ _ ih => intro f h; rw [RCB.callees] at h ⊢; exact ih f h
  | ins z n k _ => intro f h; rw [callees_let]; exact List.mem_append_right _ h
  | repl d k ci args w hv _ _ =>
    intro f h
    rw [callees_let, hv] at h
    rw [callees_let]
    exact List.mem_append_right _ ((List.mem_append.1 h).resolve_left (by simp [refV]))

theorem Rr.length {c c' : Code .impure} (h : Rr c c') : (RCB.callees c).length ≤ (RCB.callees c').length := by
  induction h with
  | refl c => exact Nat.le_refl _
  | trans _ _ ih1 ih2 => exact Nat.le_trans ih1 ih2
  | «let» d k k' _ ih => rw [callees_let, callees_let, List.length_append, List.length_append]; omega
  | jp d b' k k' _ _ ihb ihk =>
    rw [RCB.callees, RCB.callees, RCPass.funWith_value, List.length_append, List.length_append]; omega
  | cases cs G _ ih => rw [callees_cases, callees_cases, toList_mapAlts]; exact length_flatMap_le ih
  | uset x i y k k' _ _ ih | sset x i off y ty k k' _ _ ih => rw [RCB.callees, RCB.callees]; exact ih
  | ins z n k _ => rw [callees_let, List.length_append]; omega
  | repl d k ci args w hv _ _ =>
    rw [callees_let, callees_let, hv, List.length_append, List.length_append]
    simp [refV]

/-- **The masked resets and the marked tail calls keep the calls of the source.** -/
theorem Rm.keeps {c c' : Code .impure} (h : Rm Y c c') : ∀ f ∈ RCB.callees c, ¬ RtName f → f ∈ RCB.callees c' := by
  induction h with
  | refl c => exact fun _ h _ => h
  | trans _ _ ih1 ih2 => exact fun f h hr => ih2 f (ih1 f h hr) hr
  | «let» d k k' _ _ ih =>
    intro f h hr
    rw [callees_let] at h ⊢
    exact (List.mem_append.1 h).elim (List.mem_append_left _) fun h => List.mem_append_right _ (ih f h hr)
  | letInc d x N cc pp k k' _ _ ih =>
    intro f h hr
    rw [callees_let, RCB.callees] at h ⊢
    exact (List.mem_append.1 h).elim (List.mem_append_left _) fun h => List.mem_append_right _ (ih f h hr)
  | inc x N cc pp k k' _ _ ih | dec x N cc pp o k k' _ _ ih | uset x i y k k' _ _ ih
  | sset x i off y ty k k' _ _ ih => intro f h hr; rw [RCB.callees] at h ⊢; exact ih f h hr
  | jp d b' k k' _ _ ihb ihk =>
    intro f h hr
    rw [RCB.callees] at h
    rw [RCB.callees, RCPass.funWith_value]
    exact (List.mem_append.1 h).elim (fun h => List.mem_append_left _ (ihb f h hr))
      fun h => List.mem_append_right _ (ihk f h hr)
  | cases cs G _ ih =>
    intro f h hr
    rw [callees_cases, List.mem_flatMap] at h
    rw [callees_cases, toList_mapAlts, List.mem_flatMap]
    obtain ⟨a, ha, h⟩ := h
    exact ⟨a, ha, ih a ha f h hr⟩
  | mask l is d k n M x args ha hl hr hnd hlt hM hv hY =>
    intro f h hf
    rw [callees_blkI _ _ hr.refV, callees_let, hv] at h
    rw [callees_blkP _ _ hr.refV, callees_let]
    refine List.mem_append_right _ ((List.mem_append.1 h).resolve_left fun h => hf ?_)
    exact .inl ⟨n, List.mem_singleton.1 h⟩
  | tail d x g args hv =>
    intro f h _
    rw [callees_let] at h ⊢
    unfold RC.mkInc
    rw [RCB.callees]; exact h

theorem Rm.length {c c' : Code .impure} (h : Rm Y c c') : (RCB.callees c').length ≤ (RCB.callees c).length := by
  induction h with
  | refl c => exact Nat.le_refl _
  | trans _ _ ih1 ih2 => exact Nat.le_trans ih2 ih1
  | «let» d k k' _ _ ih => rw [callees_let, callees_let, List.length_append, List.length_append]; omega
  | letInc d x N cc pp k k' _ _ ih =>
    rw [callees_let, callees_let, RCB.callees, RCB.callees, List.length_append, List.length_append]; omega
  | inc x N cc pp k k' _ _ ih | dec x N cc pp o k k' _ _ ih | uset x i y k k' _ _ ih
  | sset x i off y ty k k' _ _ ih => rw [RCB.callees, RCB.callees]; exact ih
  | jp d b' k k' _ _ ihb ihk =>
    rw [RCB.callees, RCB.callees, RCPass.funWith_value, List.length_append, List.length_append]; omega
  | cases cs G _ ih => rw [callees_cases, callees_cases, toList_mapAlts]; exact length_flatMap_le ih
  | mask l is d k n M x args ha hl hr hnd hlt hM hv hY =>
    rw [callees_blkI _ _ hr.refV, callees_blkP _ _ hr.refV, callees_let, callees_let, hv]
    simp [refV, maskD]
  | tail d x g args hv =>
    rw [callees_let, callees_let]
    unfold RC.mkInc
    rw [RCB.callees]; exact Nat.le_refl _

/-! ## The shapes -/

/-- The resets and the reuses that code calls are among its shapes. -/
theorem mem_rrShapes : ∀ c : Code .impure, (∀ n, RCB.resetName n ∈ RCB.callees c →
      RCB.resetName n ∈ RCB.papNames c ∨ (n, none) ∈ RCB.rrShapes c) ∧
    ∀ t n, RCB.reuseName t n ∈ RCB.callees c → RCB.reuseName t n ∈ RCB.papNames c ∨ (n, some t) ∈ RCB.rrShapes c := by
  refine code_ind (fun d k ih => ?_) (fun d k ih1 ih2 => ?_) (fun cs ih => ?_) (fun x i y k h ih => ?_)
    (fun x i off y ty k h ih => ?_) (fun x n cc pp k h ih => ?_) (fun x n cc pp o k h ih => ?_) fun c h => ?_
  · refine ⟨fun n h => ?_, fun t n h => ?_⟩
    all_goals
      rw [callees_let] at h
      rw [papNames_let, RCB.rrShapes]
      rcases List.mem_append.1 h with h | h
      · cases hv : d.value with
        | fap f args =>
          rw [hv] at h
          obtain rfl := List.mem_singleton.1 h
          exact .inr (List.mem_append_left _ (List.mem_singleton.2 rfl))
        | pap f args =>
          rw [hv] at h
          obtain rfl := List.mem_singleton.1 h
          exact .inl (.inl ⟨args, _, rfl⟩)
        | _ => rw [hv] at h; cases h
      · first
        | exact (ih.1 n h).imp .inr (List.mem_append_right _)
        | exact (ih.2 t n h).imp .inr (List.mem_append_right _)
  · refine ⟨fun n h => ?_, fun t n h => ?_⟩
    all_goals
      rw [RCB.callees] at h
      rw [RCB.papNames, RCB.rrShapes, List.mem_append, List.mem_append]
    · rcases List.mem_append.1 h with h | h
      · exact (ih1.1 n h).imp .inl .inl
      · exact (ih2.1 n h).imp .inr .inr
    · rcases List.mem_append.1 h with h | h
      · exact (ih1.2 t n h).imp .inl .inl
      · exact (ih2.2 t n h).imp .inr .inr
  · refine ⟨fun n h => ?_, fun t n h => ?_⟩
    all_goals
      rw [RCB.callees] at h
      obtain ⟨a, ha, h⟩ := mem_flatMap_alts.1 h
      rw [RCB.papNames, RCB.rrShapes, mem_flatMap_alts, mem_flatMap_alts]
    · exact ((ih a ha).1 n h).imp (fun h => ⟨a, ha, h⟩) fun h => ⟨a, ha, h⟩
    · exact ((ih a ha).2 t n h).imp (fun h => ⟨a, ha, h⟩) fun h => ⟨a, ha, h⟩
  · rw [RCB.callees, RCB.papNames, RCB.rrShapes]; exact ih
  · rw [RCB.callees, RCB.papNames, RCB.rrShapes]; exact ih
  · rw [RCB.callees, RCB.papNames, RCB.rrShapes]; exact ih
  · rw [RCB.callees, RCB.papNames, RCB.rrShapes]; exact ih
  · rw [h.callees]; exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩

/-- The masked resets that code calls are its shapes. -/
theorem mem_rmShapes (n M : Nat) : ∀ c : Code .impure,
    (RCB.resetMName n M ∈ RCB.callees c → RCB.resetMName n M ∈ RCB.papNames c ∨ (n, M) ∈ RCB.rmShapes c) ∧
      ((n, M) ∈ RCB.rmShapes c → RCB.resetMName n M ∈ RCB.callees c) := by
  refine code_ind (fun d k ih => ?_) (fun d k ih1 ih2 => ?_) (fun cs ih => ?_) (fun x i y k h ih => ?_)
    (fun x i off y ty k h ih => ?_) (fun x n cc pp k h ih => ?_) (fun x n cc pp o k h ih => ?_) fun c h => ?_
  · rw [callees_let, papNames_let, RCB.rmShapes, List.mem_append, List.mem_append]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with h | h
      · cases hv : d.value with
        | fap f args =>
          rw [hv] at h
          obtain rfl := List.mem_singleton.1 h
          exact .inr (.inl (List.mem_singleton.2 rfl))
        | pap f args =>
          rw [hv] at h
          obtain rfl := List.mem_singleton.1 h
          exact .inl (.inl ⟨args, _, rfl⟩)
        | _ => rw [hv] at h; cases h
      · exact (ih.1 h).imp .inr .inr
    · refine h.imp (fun h => ?_) ih.2
      split at h
      · rename_i hv
        cases List.mem_singleton.1 h
        rw [hv]; exact List.mem_singleton.2 rfl
      · cases h
  · rw [RCB.callees, RCB.papNames, RCB.rmShapes, List.mem_append, List.mem_append, List.mem_append]
    exact ⟨fun h => h.elim (fun h => (ih1.1 h).imp .inl .inl) fun h => (ih2.1 h).imp .inr .inr, Or.imp ih1.2 ih2.2⟩
  · rw [RCB.callees, RCB.papNames, RCB.rmShapes, mem_flatMap_alts, mem_flatMap_alts, mem_flatMap_alts]
    exact ⟨fun ⟨a, ha, h⟩ => ((ih a ha).1 h).imp (fun h => ⟨a, ha, h⟩) fun h => ⟨a, ha, h⟩,
      fun ⟨a, ha, h⟩ => ⟨a, ha, (ih a ha).2 h⟩⟩
  · rw [RCB.callees, RCB.papNames, RCB.rmShapes]; exact ih
  · rw [RCB.callees, RCB.papNames, RCB.rmShapes]; exact ih
  · rw [RCB.callees, RCB.papNames, RCB.rmShapes]; exact ih
  · rw [RCB.callees, RCB.papNames, RCB.rmShapes]; exact ih
  · rw [h.callees, h.rm]; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-! ## The bodies of the declared functions of reset and reuse -/

/-- Code without calls, join points and `cases`. -/
inductive Lin : Code .impure → Prop
  | ret (x : FVarId) : Lin (.return x)
  | «let» (d : LetDecl .impure) (k : Code .impure) : refV d.value = [] → Lin k → Lin (.let d k)
  | inc (x : FVarId) (n : Nat) (cc pp : Bool) (k : Code .impure) (h : Purity.impure = .impure) : Lin k →
      Lin (.inc x n cc pp k h)
  | dec (x : FVarId) (n : Nat) (cc pp : Bool) (o : Option Nat) (k : Code .impure) (h : Purity.impure = .impure) :
      Lin k → Lin (.dec x n cc pp o k h)

theorem Lin.of_erase : ∀ c : Code .impure, Lin (RC.eraseRC c) → Lin c := by
  refine code_ind (fun d k ih => ?_) (fun d k ih1 ih2 => ?_) (fun cs ih => ?_) (fun x i y k h ih => ?_)
    (fun x i off y ty k h ih => ?_) (fun x n cc pp k h ih => ?_) (fun x n cc pp o k h ih => ?_) fun c h => ?_
  · rw [RCPass.eraseRC_let]; intro h; cases h with | «let» _ _ h1 h2 => exact .let _ _ h1 (ih h2)
  · rw [RCPass.eraseRC_jp]; intro h; cases h
  · rw [eraseRC_mapAlts]; intro h; cases h
  · rw [RCPass.eraseRC_uset]; intro h; cases h
  · rw [RCPass.eraseRC_sset]; intro h; cases h
  · rw [RCPass.eraseRC_inc]; exact fun h => .inc _ _ _ _ _ _ (ih h)
  · rw [RCPass.eraseRC_dec]; exact fun h => .dec _ _ _ _ _ _ _ (ih h)
  · rw [h.erase]; exact id

theorem Lin.callees {c : Code .impure} (h : Lin c) : RCB.callees c = [] := by
  induction h with
  | ret => simp [RCB.callees]
  | «let» d k h _ ih => rw [callees_let, h, ih]; rfl
  | inc _ _ _ _ _ _ _ ih | dec _ _ _ _ _ _ _ _ ih => rw [RCB.callees, ih]

theorem Lin.distC {c : Code .impure} (h : Lin c) : RcMain.distC c = true := by
  induction h with
  | ret => simp [RcMain.distC]
  | «let» d k h _ ih => rw [RcMain.distC, ih]
  | inc _ _ _ _ _ _ _ ih | dec _ _ _ _ _ _ _ _ ih => rw [RcMain.distC, ih]

theorem Lin.rmCode {c : Code .impure} (h : Lin c) : ∀ ds, RCB.rmCode ds c = RCB.attachD ds c := by
  induction h with
  | ret => intro ds; rw [RCB.rmCode] <;> simp
  | «let» d k h _ ih =>
    intro ds
    rw [RCB.rmCode.eq_def]
    dsimp only
    split
    · rename_i hv; rw [hv] at h; cases h
    · rw [ih]; rfl
  | inc _ _ _ _ _ _ _ ih | dec _ _ _ _ _ _ _ _ ih => intro ds; rw [RCB.rmCode, ih]; rfl

theorem Lin.markTail {c : Code .impure} (self : Name) (h : Lin c) : Lin (RCB.markTail self c) := by
  induction h with
  | ret => rw [RCB.markTail] <;> first | exact .ret _ | simp
  | «let» d k h _ ih =>
    rw [RCB.markTail.eq_def]
    dsimp only
    split
    · rename_i hv _; rw [hv] at h; cases h
    · rw [if_neg (by simp)]; exact .let _ _ h ih
  | inc _ _ _ _ _ _ h ih => rw [RCB.markTail] <;> first | exact .inc _ _ _ _ _ _ h | simp
  | dec _ _ _ _ _ _ _ h ih => rw [RCB.markTail] <;> first | exact .dec _ _ _ _ _ _ _ h | simp

end PureVeir.Proof.RcMain.Gate
