module

public import PureVeir.Proof.Gate.Count
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The number of calls, as a bound on the source

`sizeP Ds`: the calls and closures of the program, and two for each constructor application. The reset/reuse pass
does not make this number larger (`work_rrCode`): it inserts at most one reset on a way where a constructor becomes
the call of a reuse. So `sizeP Ds < 500000000000` gives the bound of the class (`calls_of_size`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Reu

/-- One for a call or a closure, two for a constructor application. -/
def workV : LetValue .impure → List Unit
  | .fap .. => [()]
  | .pap .. => [()]
  | .ctor .. => [(), ()]
  | _ => []

/-- One for each call and closure of the code, two for each constructor application. -/
def workC : Code .impure → List Unit
  | .let d k => workV d.value ++ workC k
  | .jp d k => workC d.value ++ workC k
  | .cases cs => cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => workC a.getCode
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ => workC k
  | _ => []
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- **The size of a program**: its calls and closures, and two for each constructor application. -/
def sizeP (Ds : List (Decl .impure)) : Nat := (Ds.map fun d => (workC (bodyD d)).length).sum

theorem workC_cases (cs : Cases .impure) : workC (.cases cs) = cs.alts.toList.flatMap fun a => workC a.getCode := by
  rw [workC]; exact flat_attach _ _

theorem workC_cases_le {cs : Cases .impure} {G : Alt .impure → Code .impure}
    (h : ∀ a ∈ cs.alts.toList, (workC (G a)).length ≤ (workC a.getCode).length) :
    (workC (.cases (mapAlts G cs))).length ≤ (workC (.cases cs)).length := by
  rw [workC_cases, workC_cases, toList_mapAlts]; exact length_flatMap_le h

theorem flatMap_le {α β γ : Type} {f : α → List β} {g : α → List γ} : ∀ {l : List α},
    (∀ a ∈ l, (f a).length ≤ (g a).length) → (l.flatMap f).length ≤ (l.flatMap g).length
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append]
    exact Nat.add_le_add (h a List.mem_cons_self) (flatMap_le fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem callees_work :∀ c : Code .impure, (RCB.callees c).length ≤ (workC c).length := by
  refine code_ind (fun d k ih => ?_) (fun d k ih1 ih2 => ?_) (fun cs ih => ?_) (fun x i y k h ih => ?_)
    (fun x i off y ty k h ih => ?_) (fun x n cc pp k h ih => ?_) (fun x n cc pp o k h ih => ?_) fun c h => ?_
  · rw [callees_let, workC, List.length_append, List.length_append]
    have : (refV d.value).length ≤ (workV d.value).length := by cases d.value <;> simp [refV, workV]
    omega
  · rw [RCB.callees, workC, List.length_append, List.length_append]; omega
  · rw [callees_cases, workC_cases]; exact flatMap_le ih
  · rw [RCB.callees, workC]; exact ih
  · rw [RCB.callees, workC]; exact ih
  · rw [RCB.callees, workC]; exact ih
  · rw [RCB.callees, workC]; exact ih
  · rw [h.callees]; exact Nat.zero_le _

theorem shapes_callees : ∀ c : Code .impure, (RCB.rrShapes c).length ≤ (RCB.callees c).length := by
  refine code_ind (fun d k ih => ?_) (fun d k ih1 ih2 => ?_) (fun cs ih => ?_) (fun x i y k h ih => ?_)
    (fun x i off y ty k h ih => ?_) (fun x n cc pp k h ih => ?_) (fun x n cc pp o k h ih => ?_) fun c h => ?_
  · rw [callees_let, RCB.rrShapes, List.length_append, List.length_append]
    refine Nat.add_le_add ?_ ih
    split
    all_goals first
      | (rename_i hv; rw [hv]; exact Nat.le_refl _)
      | exact Nat.zero_le _
  · rw [RCB.callees, RCB.rrShapes, List.length_append, List.length_append]; omega
  · rw [callees_cases, RCB.rrShapes, flat_attach]; exact flatMap_le ih
  · rw [RCB.callees, RCB.rrShapes]; exact ih
  · rw [RCB.callees, RCB.rrShapes]; exact ih
  · rw [RCB.callees, RCB.rrShapes]; exact ih
  · rw [RCB.callees, RCB.rrShapes]; exact ih
  · rw [h.rr]; exact Nat.zero_le _

/-- One if a constructor was replaced. -/
def found (b : Bool) : Nat := if b then 1 else 0

theorem flatMap_found {f g : Alt .impure → List Unit} {p : Alt .impure → Bool} : ∀ {l : List (Alt .impure)},
    (∀ a ∈ l, (f a).length + found (p a) ≤ (g a).length) → (l.flatMap f).length + found (l.any p) ≤ (l.flatMap g).length
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    have h1 := h a List.mem_cons_self
    have h2 := flatMap_found (f := f) (g := g) (p := p) (l := l) fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [List.flatMap_cons, List.flatMap_cons, List.any_cons, List.length_append, List.length_append]
    have h3 : ∀ x y, found (x || y) ≤ found x + found y := by decide
    have := h3 (p a) (l.any p)
    omega

theorem work_rrS (jr : Bool) (w : FVarId) (n : Nat) : ∀ (B : List FVarId) (c : Code .impure),
    (workC (RCB.rrS jr w n B c).1).length + found (RCB.rrS jr w n B c).2 ≤ (workC c).length
  | B, .let d k => by
    have ih := work_rrS jr w n B k
    rcases rrS_let jr w n B d k with e | ⟨ci, args, hv, -, -, -, e⟩
    · rw [e]; dsimp only; rw [workC, workC, List.length_append, List.length_append]; omega
    · rw [e, workC, workC, hv]; simp [workV, found]
  | B, .jp d k => by
    obtain ⟨b, hb, e⟩ := rrS_jp jr w n B d k
    have ihb : (workC b.1).length + found b.2 ≤ (workC d.value).length := by
      rcases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact work_rrS jr w n B d.value
      · exact Nat.le_refl _
    have ihk := work_rrS jr w n (RCB.needJ (b.2 || RCB.jmpsTo B d.value) d.fvarId B) k
    have h3 : ∀ x y, found (x || y) ≤ found x + found y := by decide
    rw [e]; dsimp only
    rw [workC, workC, RCPass.funWith_value, List.length_append, List.length_append]
    refine Nat.le_trans (Nat.add_le_add_left (h3 _ _) _) ?_
    omega
  | B, .cases cs => by
    rw [rrS_cases, rrS_any, workC_cases, workC_cases, toList_mapAlts]
    exact flatMap_found fun a ha => work_rrS jr w n B a.getCode
  | _, .jmp _ _ => by rw [RCB.rrS] <;> first | exact Nat.le_refl _ | simp
  | _, .return _ => by rw [RCB.rrS] <;> first | exact Nat.le_refl _ | simp
  | _, .unreach _ => by rw [RCB.rrS] <;> first | exact Nat.le_refl _ | simp
  | _, .uset .. => by rw [RCB.rrS] <;> first | exact Nat.le_refl _ | simp
  | _, .sset .. => by rw [RCB.rrS] <;> first | exact Nat.le_refl _ | simp
  | _, .inc .. => by rw [RCB.rrS] <;> first | exact Nat.le_refl _ | simp
  | _, .dec .. => by rw [RCB.rrS] <;> first | exact Nat.le_refl _ | simp
  | _, .oset .. => by rw [RCB.rrS] <;> first | exact Nat.le_refl _ | simp
  | _, .setTag .. => by rw [RCB.rrS] <;> first | exact Nat.le_refl _ | simp
  | _, .del .. => by rw [RCB.rrS] <;> first | exact Nat.le_refl _ | simp
  | _, .fun _ _ h => by cases h
termination_by _ c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf; omega)
    | (have := sizeOf_value_lt d; simp_wf; omega)
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 ha); have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)

theorem work_tryReset {rrd : RCB.RMode} (z : FVarId) (n : Nat) (c : Code .impure) :
    (workC (RCB.tryReset false z n c rrd)).length ≤ (workC c).length := by
  unfold RCB.tryReset
  split
  · have := work_rrS rrd.jp z n [] c; omega
  · dsimp only
    split
    · rename_i h
      have := work_rrS rrd.jp ⟨.str z.name "rcbw"⟩ n [] c
      rw [h] at this
      rw [if_neg (by simp), workC, List.length_append]
      simp only [workV, List.length_singleton, found, ite_true] at this ⊢
      omega
    · exact Nat.le_refl _

variable {rrd : RCB.RMode}

theorem work_rrD (z : FVarId) (n : Nat) : ∀ (J : FVarId → List FVarId) (c : Code .impure),
    (workC (RCB.rrD false z n J rrd c)).length ≤ (workC c).length
  | J, .let d k => by
    rw [RCB.rrD]
    split
    · exact Nat.le_refl _
    · split
      · have := work_rrD z n J k
        rw [workC, workC, List.length_append, List.length_append]; omega
      · exact work_tryReset z n _
  | J, .jp d k => by
    rw [RCB.rrD]
    dsimp only
    split
    · split
      · rw [workC, workC, RCPass.funWith_value, List.length_append, List.length_append]
        exact Nat.add_le_add (work_rrD z n J d.value) (work_rrD z n _ k)
      · exact Nat.le_refl _
    · split
      · rw [workC, workC, List.length_append, List.length_append]
        exact Nat.add_le_add_left (work_rrD z n _ k) _
      · exact work_tryReset z n _
  | J, .cases cs => by
    rw [RCB.rrD]
    split
    · rw [mapAlts_attach fun a => RCB.rrD false z n J rrd a.getCode]
      exact workC_cases_le fun a ha => work_rrD z n J a.getCode
    · exact work_tryReset z n _
  | J, .jmp _ _ => by grind [RCB.rrD, work_tryReset]
  | J, .return _ => by grind [RCB.rrD, work_tryReset]
  | J, .unreach _ => by grind [RCB.rrD, work_tryReset]
  | J, .uset .. => by grind [RCB.rrD, work_tryReset]
  | J, .sset .. => by grind [RCB.rrD, work_tryReset]
  | J, .inc .. => by grind [RCB.rrD, work_tryReset]
  | J, .dec .. => by grind [RCB.rrD, work_tryReset]
  | J, .oset .. => by grind [RCB.rrD, work_tryReset]
  | J, .setTag .. => by grind [RCB.rrD, work_tryReset]
  | J, .del .. => by grind [RCB.rrD, work_tryReset]
  | _, .fun _ _ h => by cases h
termination_by _ c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf; omega)
    | (have := sizeOf_value_lt d; simp_wf; omega)
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 ha); have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)

/-- **The reset/reuse pass does not make the size larger.** -/
theorem work_rrCode (isObj : FVarId → Bool) : ∀ (J : FVarId → List FVarId) (c : Code .impure),
    (workC (RCB.rrCode false isObj J rrd c)).length ≤ (workC c).length
  | J, .let d k => by
    have := work_rrCode isObj J k
    rw [RCB.rrCode, workC, workC, List.length_append, List.length_append]; omega
  | J, .jp d k => by
    rw [RCB.rrCode, workC, workC, RCPass.funWith_value, List.length_append, List.length_append]
    exact Nat.add_le_add (work_rrCode isObj J d.value) (work_rrCode isObj _ k)
  | J, .cases cs => by
    rw [rrCode_cases]
    refine workC_cases_le fun a ha => ?_
    have := work_rrCode isObj J a.getCode
    unfold rrAlt
    dsimp only
    split
    · split
      · exact Nat.le_trans (work_rrD _ _ J _) this
      · exact this
    · exact this
  | J, .uset x i y k h => by rw [RCB.rrCode, workC, workC]; exact work_rrCode isObj J k
  | J, .sset x i off y ty k h => by rw [RCB.rrCode, workC, workC]; exact work_rrCode isObj J k
  | J, .jmp _ _ => by rw [RCB.rrCode] <;> first | exact Nat.le_refl _ | simp
  | J, .return _ => by rw [RCB.rrCode] <;> first | exact Nat.le_refl _ | simp
  | J, .unreach _ => by rw [RCB.rrCode] <;> first | exact Nat.le_refl _ | simp
  | J, .inc .. => by rw [RCB.rrCode] <;> first | exact Nat.le_refl _ | simp
  | J, .dec .. => by rw [RCB.rrCode] <;> first | exact Nat.le_refl _ | simp
  | J, .oset .. => by rw [RCB.rrCode] <;> first | exact Nat.le_refl _ | simp
  | J, .setTag .. => by rw [RCB.rrCode] <;> first | exact Nat.le_refl _ | simp
  | J, .del .. => by rw [RCB.rrCode] <;> first | exact Nat.le_refl _ | simp
  | _, .fun _ _ h => by cases h
termination_by _ c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf <;> omega)
    | (have := sizeOf_value_lt d; simp_wf; omega)
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 ha); have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)

/-! ## The program -/

variable {Es : List MemCall} {Ds : List (Decl .impure)} {root : Name}

theorem length_flatMap_sum {α β : Type} {f : α → List β} : ∀ l : List α, (l.flatMap f).length = (l.map fun a => (f a).length).sum
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, List.length_append, length_flatMap_sum l]; rfl

theorem callsRr_le : callsRr Ds rrd ≤ sizeP Ds :=
  sum_map_le fun _ _ => Nat.le_trans (callees_work _) (work_rrCode _ _ _)

theorem shs_le : (shs Es Ds root rrd).length ≤ callsRr Ds rrd := by
  have hs : ∀ q ∈ shs Es Ds root rrd, q ∈ Ds.flatMap fun d => RCB.rrShapes (rrB (progC Ds) rrd d (bodyD d)) := by
    intro q hq
    rw [p1_shapes, List.mem_eraseDups, List.mem_flatMap] at hq
    obtain ⟨f, hf, hq⟩ := hq
    split at hq
    · rename_i d' b hb
      obtain ⟨h1, h2⟩ := bodyOf_decl hb
      replace h1 : trRr Es Ds root rrd f = some d' := h1
      unfold trRr at h1
      cases hd : (pX Es Ds).decl? f with
      | none => rw [hd] at h1; cases h1
      | some d =>
        rw [hd, Option.map_some, if_pos (List.contains_iff_mem.2 hf)] at h1
        rcases pX_some hd with ⟨hm, -⟩ | ⟨e, -, -, rfl⟩
        case inr => cases h1; cases h2
        refine List.mem_flatMap.2 ⟨d, hm, ?_⟩
        unfold bodyD
        cases hv : d.value with
        | code b0 =>
          rw [hv] at h1
          cases h1
          cases h2
          exact hq
        | extern x =>
          rw [hv] at h1
          cases h1
          rw [hv] at h2; cases h2
    · cases hq
  refine Nat.le_trans (List.Nodup.length_le_of_subset (nodup_dups _) hs) ?_
  rw [length_flatMap_sum]
  exact sum_map_le fun d _ => shapes_callees _

/-- **A program of size below 5·10^11 satisfies the bound of the class.** -/
theorem calls_of_size (h : sizeP Ds < 500000000000) :
    1 + (RCB.rrProg (pX Es Ds) [root] false rrd).2.length + callsRr Ds rrd ≤ maxNames := by
  have h1 := shs_le (Es := Es) (Ds := Ds) (root := root) (rrd := rrd)
  have h2 := callsRr_le (Ds := Ds) (rrd := rrd)
  have h3 : (RCB.rrProg (pX Es Ds) [root] false rrd).2.length ≤ callsRr Ds rrd := h1
  unfold maxNames
  omega

end PureVeir.Proof.RcMain.Gate
