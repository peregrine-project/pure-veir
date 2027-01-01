module

public import PureVeir.Proof.Gate.Reuse
public import PureVeir.Proof.Gate.Congr
public import PureVeir.Proof.RcMain.EmitEff
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# What the reset/reuse pass does not change

`Rr c c'`: `c'` is `c` with resets inserted and constructors replaced by reuses. `rr_rrCode`: the pass is of
this form. The projections are the same, no variable is bound anew except token variables, the alternatives
stay distinct.

`DSynR.addY`: the conditions on the borrowed variables `Y` and the borrowed parameters `Yp` are added to a
typing without them, from conditions on the projections, the other binders and the returned variables.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Bor (pfT)
open PureVeir.Proof.RcMain.Live.Reu (Sp spOf)

variable {Pg : IProg} {io : FVarId → Bool} {Cs Bs : List Name} {sp : Name → Option Sp} {tk : FVarId → Bool}
  {Y Yp : List FVarId} {JT : JTok} {Γ : TEnv} {T : List (FVarId × Nat)} {rrd : RCB.RMode}

/-- `let tokN z := reset z`. -/
def resetD (z : FVarId) (n : Nat) : LetDecl .impure :=
  { fvarId := tokN z, binderName := `w, type := RCB.objTy, value := .fap (RCB.resetName n) #[.fvar z] }

/-- `c'` is `c` with resets inserted and constructors replaced by reuses. -/
inductive Rr : Code .impure → Code .impure → Prop
  | refl (c : Code .impure) : Rr c c
  | trans {a b c : Code .impure} : Rr a b → Rr b c → Rr a c
  | «let» (d : LetDecl .impure) (k k' : Code .impure) : Rr k k' → Rr (.let d k) (.let d k')
  | jp (d : FunDecl .impure) (b' k k' : Code .impure) : Rr d.value b' → Rr k k' →
      Rr (.jp d k) (.jp (RC.funWith d b') k')
  | cases (cs : Cases .impure) (G : Alt .impure → Code .impure) :
      (∀ a ∈ cs.alts.toList, Rr a.getCode (G a)) → Rr (.cases cs) (.cases (mapAlts G cs))
  | uset (x : FVarId) (i : Nat) (y : FVarId) (k k' : Code .impure) (h : Purity.impure = .impure) : Rr k k' →
      Rr (.uset x i y k h) (.uset x i y k' h)
  | sset (x : FVarId) (i off : Nat) (y : FVarId) (ty : Expr) (k k' : Code .impure)
      (h : Purity.impure = .impure) : Rr k k' → Rr (.sset x i off y ty k h) (.sset x i off y ty k' h)
  | ins (z : FVarId) (n : Nat) (k : Code .impure) : 0 < n → (∃ t, RCB.reuseName t n ∈ RCB.callees k) →
      Rr k (.let (resetD z n) k)
  | repl (d : LetDecl .impure) (k : Code .impure) (ci : CtorInfo) (args : Array (Arg .impure)) (w : FVarId) :
      d.value = .ctor ci args → ci.cidx < 245 → 0 < ci.size →
      Rr (.let d k) (.let { d with value := .fap (RCB.reuseName ci.cidx ci.size) (#[.fvar w] ++ args) } k)

theorem Rr.jpk (d : FunDecl .impure) {k k' : Code .impure} (h : Rr k k') : Rr (.jp d k) (.jp d k') := by
  have : RC.funWith d d.value = d := by cases d; rfl
  have h1 := Rr.jp d d.value k k' (.refl _) h
  rwa [this] at h1

theorem rr_rrS (jr : Bool) (w : FVarId) {n : Nat} (hn : 0 < n) : ∀ (B : List FVarId) (c : Code .impure), Rr c (RCB.rrS jr w n B c).1
  | B, .let d k => by
    rcases rrS_let jr w n B d k with h | ⟨ci, args, hv, rfl, ht, -, h⟩
    · rw [h]; exact .let d _ _ (rr_rrS jr w hn B k)
    · rw [h]; exact .repl d k ci args w hv ht hn
  | B, .jp d k => by
    obtain ⟨b, hb, e⟩ := rrS_jp jr w n B d k
    rw [e]
    refine .jp d _ _ _ ?_ (rr_rrS jr w hn _ k)
    rcases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact rr_rrS jr w hn B d.value
    · exact .refl _
  | B, .cases cs => by rw [rrS_cases]; exact .cases cs _ fun a ha => rr_rrS jr w hn B a.getCode
  | _, .jmp _ _ => by rw [RCB.rrS] <;> first | exact .refl _ | simp
  | _, .return _ => by rw [RCB.rrS] <;> first | exact .refl _ | simp
  | _, .unreach _ => by rw [RCB.rrS] <;> first | exact .refl _ | simp
  | _, .uset .. => by rw [RCB.rrS] <;> first | exact .refl _ | simp
  | _, .sset .. => by rw [RCB.rrS] <;> first | exact .refl _ | simp
  | _, .inc .. => by rw [RCB.rrS] <;> first | exact .refl _ | simp
  | _, .dec .. => by rw [RCB.rrS] <;> first | exact .refl _ | simp
  | _, .oset .. => by rw [RCB.rrS] <;> first | exact .refl _ | simp
  | _, .setTag .. => by rw [RCB.rrS] <;> first | exact .refl _ | simp
  | _, .del .. => by rw [RCB.rrS] <;> first | exact .refl _ | simp
  | _, .fun _ _ h => by cases h
termination_by _ c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf; omega)
    | (have := sizeOf_value_lt d; simp_wf; omega)
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 ha); have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)

/-- A list over the alternatives of a `cases`. -/
theorem mem_flatMap_alts {β : Type} {cs : Cases .impure} {g : Code .impure → List β} {z : β} :
    (z ∈ cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => g a.getCode) ↔ ∃ a ∈ cs.alts.toList, z ∈ g a.getCode := by
  constructor
  · intro h
    obtain ⟨⟨a, ha⟩, -, hz⟩ := List.mem_flatMap.1 h
    exact ⟨a, Array.mem_toList_iff.2 ha, hz⟩
  · rintro ⟨a, ha, hz⟩
    exact List.mem_flatMap.2 ⟨⟨a, Array.mem_toList_iff.1 ha⟩, Array.mem_toList_iff.2 (Array.mem_attach _ _), hz⟩

/-- **A reset comes with a reuse**: the pass has found a constructor of the size `n`. -/
theorem rrS_found (jr : Bool) (w : FVarId) (n : Nat) : ∀ (B : List FVarId) (c : Code .impure), (RCB.rrS jr w n B c).2 = true →
    ∃ t, RCB.reuseName t n ∈ RCB.callees (RCB.rrS jr w n B c).1
  | B, .let d k => by
    rcases rrS_let jr w n B d k with e | ⟨ci, args, -, -, -, -, e⟩
    · rw [e]
      intro h
      obtain ⟨t, ht⟩ := rrS_found jr w n B k h
      exact ⟨t, by rw [callees_let]; exact List.mem_append_right _ ht⟩
    · rw [e]
      intro _
      exact ⟨ci.cidx, by rw [callees_let]; exact List.mem_append_left _ (List.mem_singleton.2 rfl)⟩
  | B, .jp d k => by
    obtain ⟨b, hb, e⟩ := rrS_jp jr w n B d k
    rw [e]
    intro h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · rcases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩
      case inr => cases h
      obtain ⟨t, ht⟩ := rrS_found jr w n B d.value h
      exact ⟨t, by rw [RCB.callees, RCPass.funWith_value]; exact List.mem_append_left _ ht⟩
    · obtain ⟨t, ht⟩ := rrS_found jr w n _ k h
      exact ⟨t, by rw [RCB.callees]; exact List.mem_append_right _ ht⟩
  | B, .cases cs => by
    intro h
    rw [rrS_any] at h
    obtain ⟨a, ha, h2⟩ := List.any_eq_true.1 h
    obtain ⟨t, ht⟩ := rrS_found jr w n B a.getCode h2
    refine ⟨t, ?_⟩
    rw [rrS_cases, RCB.callees]
    exact mem_flatMap_alts.2 ⟨_, mem_mapAlts.2 ⟨a, ha, rfl⟩, by rw [RCPass.altWith_getCode]; exact ht⟩
  | _, .jmp _ _ => by rw [RCB.rrS] <;> simp
  | _, .return _ => by rw [RCB.rrS] <;> simp
  | _, .unreach _ => by rw [RCB.rrS] <;> simp
  | _, .uset .. => by rw [RCB.rrS] <;> simp
  | _, .sset .. => by rw [RCB.rrS] <;> simp
  | _, .inc .. => by rw [RCB.rrS] <;> simp
  | _, .dec .. => by rw [RCB.rrS] <;> simp
  | _, .oset .. => by rw [RCB.rrS] <;> simp
  | _, .setTag .. => by rw [RCB.rrS] <;> simp
  | _, .del .. => by rw [RCB.rrS] <;> simp
  | _, .fun _ _ h => by cases h
termination_by _ c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf; omega)
    | (have := sizeOf_value_lt d; simp_wf; omega)
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 ha); have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)

theorem rr_tryReset (z : FVarId) {n : Nat} (hn : 0 < n) (c : Code .impure) :
    Rr c (RCB.tryReset false z n c rrd) := by
  unfold RCB.tryReset
  split
  · exact rr_rrS _ z hn [] c
  · dsimp only
    split
    · rename_i h
      exact (rr_rrS _ (tokN z) hn [] c).trans (.ins z n _ hn (rrS_found _ _ n [] c h))
    · exact .refl _

theorem rr_rrD (z : FVarId) {n : Nat} (hn : 0 < n) : ∀ (J : FVarId → List FVarId) (c : Code .impure),
    Rr c (RCB.rrD false z n J rrd c)
  | J, .let d k => by
    rw [RCB.rrD]
    split
    · exact .refl _
    · split
      · exact .let d _ _ (rr_rrD z hn J k)
      · exact rr_tryReset z hn _
  | J, .jp d k => by
    rw [RCB.rrD]
    dsimp only
    split
    · split
      · exact .jp d _ _ _ (rr_rrD z hn J d.value) (rr_rrD z hn _ k)
      · exact .refl _
    · split
      · exact (rr_rrD z hn _ k).jpk d
      · exact rr_tryReset z hn _
  | J, .cases cs => by
    rw [RCB.rrD]
    split
    · rw [mapAlts_attach fun a => RCB.rrD false z n J rrd a.getCode]
      exact .cases cs _ fun a ha => rr_rrD z hn J a.getCode
    · exact rr_tryReset z hn _
  | J, .jmp _ _ => by grind [RCB.rrD, rr_tryReset, Rr]
  | J, .return _ => by grind [RCB.rrD, rr_tryReset, Rr]
  | J, .unreach _ => by grind [RCB.rrD, rr_tryReset, Rr]
  | J, .uset .. => by grind [RCB.rrD, rr_tryReset, Rr]
  | J, .sset .. => by grind [RCB.rrD, rr_tryReset, Rr]
  | J, .inc .. => by grind [RCB.rrD, rr_tryReset, Rr]
  | J, .dec .. => by grind [RCB.rrD, rr_tryReset, Rr]
  | J, .oset .. => by grind [RCB.rrD, rr_tryReset, Rr]
  | J, .setTag .. => by grind [RCB.rrD, rr_tryReset, Rr]
  | J, .del .. => by grind [RCB.rrD, rr_tryReset, Rr]
  | _, .fun _ _ h => by cases h
termination_by _ c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf; omega)
    | (have := sizeOf_value_lt d; simp_wf; omega)
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 ha); have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)

/-- **The reset/reuse pass** inserts resets and replaces constructors. -/
theorem rr_rrCode (isObj : FVarId → Bool) : ∀ (J : FVarId → List FVarId) (c : Code .impure),
    Rr c (RCB.rrCode false isObj J rrd c)
  | J, .let d k => by rw [RCB.rrCode]; exact .let d _ _ (rr_rrCode isObj J k)
  | J, .jp d k => by
    rw [RCB.rrCode]
    exact .jp d _ _ _ (rr_rrCode isObj J d.value) (rr_rrCode isObj _ k)
  | J, .cases cs => by
    rw [rrCode_cases]
    refine .cases cs _ fun a ha => ?_
    unfold rrAlt
    dsimp only
    split
    · rename_i n hs
      have hn : 0 < n := by
        unfold RCB.altObjSize at hs
        split at hs
        · split at hs
          · rename_i h
            cases hs
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            exact h.1.1.1
          · cases hs
        · cases hs
      split
      · exact (rr_rrCode isObj J a.getCode).trans (rr_rrD _ hn J _)
      · exact rr_rrCode isObj J a.getCode
    · exact rr_rrCode isObj J a.getCode
  | J, .uset x i y k h => by rw [RCB.rrCode]; exact .uset _ _ _ _ _ _ (rr_rrCode isObj J k)
  | J, .sset x i off y ty k h => by rw [RCB.rrCode]; exact .sset _ _ _ _ _ _ _ _ (rr_rrCode isObj J k)
  | J, .jmp _ _ => by rw [RCB.rrCode] <;> first | exact .refl _ | simp
  | J, .return _ => by rw [RCB.rrCode] <;> first | exact .refl _ | simp
  | J, .unreach _ => by rw [RCB.rrCode] <;> first | exact .refl _ | simp
  | J, .inc .. => by rw [RCB.rrCode] <;> first | exact .refl _ | simp
  | J, .dec .. => by rw [RCB.rrCode] <;> first | exact .refl _ | simp
  | J, .oset .. => by rw [RCB.rrCode] <;> first | exact .refl _ | simp
  | J, .setTag .. => by rw [RCB.rrCode] <;> first | exact .refl _ | simp
  | J, .del .. => by rw [RCB.rrCode] <;> first | exact .refl _ | simp
  | _, .fun _ _ h => by cases h
termination_by _ c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf <;> omega)
    | (have := sizeOf_value_lt d; simp_wf; omega)
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 ha); have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)

/-! ## The projections and the other binders -/

theorem mem_flatMap_mapAlts {β : Type} {cs : Cases .impure} {g : Code .impure → List β} {G : Alt .impure → Code .impure}
    {z : β} (h : ∀ a ∈ cs.alts.toList, z ∈ g (G a) → z ∈ g a.getCode)
    (hz : z ∈ (mapAlts G cs).alts.attach.toList.flatMap fun ⟨a, _⟩ => g a.getCode) :
    z ∈ cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => g a.getCode := by
  obtain ⟨a', ha', hz⟩ := mem_flatMap_alts.1 hz
  obtain ⟨a, ha, rfl⟩ := mem_mapAlts.1 ha'
  rw [RCPass.altWith_getCode] at hz
  exact mem_flatMap_alts.2 ⟨a, ha, h a ha hz⟩

/-- The binders that are no projections and no names of join points. -/
def npB : Code .impure → List FVarId
  | .let d k => (if isProjV d.value then [] else [d.fvarId]) ++ npB k
  | .jp d k => jpParams d ++ (npB d.value ++ npB k)
  | .cases cs => cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => npB a.getCode
  | _ => []
termination_by c => sizeOf c
decreasing_by
  · simp_wf; omega
  · have := sizeOf_value_lt d; simp_wf; omega
  · simp_wf; omega
  · rename_i hm
    have := Array.sizeOf_lt_of_mem hm; have := Alt.sizeOf_getCode_lt a
    have := Cases.sizeOf_alts_lt cs; simp_wf; omega

theorem Rr.projs {c c' : Code .impure} (h : Rr c c') : ∀ e ∈ RCB.projs c', e ∈ RCB.projs c := by
  induction h with
  | refl c => exact fun _ h => h
  | trans _ _ ih1 ih2 => exact fun e h => ih1 e (ih2 e h)
  | «let» d k k' _ ih =>
    intro e h
    rw [RCB.projs] at h ⊢
    exact (List.mem_append.1 h).elim (List.mem_append_left _) fun h => List.mem_append_right _ (ih e h)
  | jp d b' k k' _ _ ihb ihk =>
    intro e h
    rw [RCB.projs, RCPass.funWith_value] at h
    rw [RCB.projs]
    exact (List.mem_append.1 h).elim (fun h => List.mem_append_left _ (ihb e h))
      fun h => List.mem_append_right _ (ihk e h)
  | cases cs G _ ih =>
    intro e h
    rw [RCB.projs] at h ⊢
    exact mem_flatMap_mapAlts (fun a ha h => ih a ha e h) h
  | uset x i y k k' _ _ ih | sset x i off y ty k k' _ _ ih => intro e h; rw [RCB.projs] at h ⊢; exact ih e h
  | ins z n k _ _ => intro e h; rw [RCB.projs] at h; exact h
  | repl d k ci args w hv _ _ => intro e h; rw [RCB.projs] at h ⊢; rw [hv]; exact h

theorem Rr.npB {c c' : Code .impure} (h : Rr c c') : ∀ y ∈ npB c', y ∈ npB c ∨ ∃ z, y = tokN z := by
  induction h with
  | refl c => exact fun _ h => .inl h
  | trans _ _ ih1 ih2 => exact fun e h => (ih2 e h).elim (ih1 e) .inr
  | «let» d k k' _ ih =>
    intro e h
    rw [Gate.npB] at h ⊢
    rcases List.mem_append.1 h with h | h
    · exact .inl (List.mem_append_left _ h)
    · exact (ih e h).imp (List.mem_append_right _) id
  | jp d b' k k' _ _ ihb ihk =>
    intro e h
    have e1 : jpParams (RC.funWith d b') = jpParams d := by cases d; rfl
    rw [Gate.npB, RCPass.funWith_value, e1] at h
    rw [Gate.npB]
    rcases List.mem_append.1 h with h | h
    · exact .inl (List.mem_append_left _ h)
    · rcases List.mem_append.1 h with h | h
      · exact (ihb e h).imp (fun h => List.mem_append_right _ (List.mem_append_left _ h)) id
      · exact (ihk e h).imp (fun h => List.mem_append_right _ (List.mem_append_right _ h)) id
  | cases cs G _ ih =>
    intro e h
    rw [Gate.npB] at h ⊢
    obtain ⟨a', ha', h⟩ := mem_flatMap_alts.1 h
    obtain ⟨a, ha, rfl⟩ := mem_mapAlts.1 ha'
    rw [RCPass.altWith_getCode] at h
    exact (ih a ha e h).imp (fun h => mem_flatMap_alts.2 ⟨a, ha, h⟩) id
  | uset | sset =>
    intro e h
    rw [Gate.npB] at h
    · cases h
    all_goals simp
  | ins z n k _ _ =>
    intro e h
    rw [Gate.npB] at h
    rcases List.mem_append.1 h with h | h
    · exact .inr ⟨z, by simpa [isProjV, resetD] using h⟩
    · exact .inl h
  | repl d k ci args w hv _ _ =>
    intro e h
    rw [Gate.npB] at h ⊢
    rw [hv]
    exact .inl h

theorem ctorTags_mapAlts (G : Alt .impure → Code .impure) (cs : Cases .impure) :
    (mapAlts G cs).alts.toList.map ctorTag? = cs.alts.toList.map ctorTag? := by
  unfold mapAlts
  rw [RCPass.updateAlts_alts, Array.toList_map, List.map_map]
  exact List.map_congr_left fun a _ => Free.Bor.ctorTag_altWith a _

theorem distC_mapAlts {G : Alt .impure → Code .impure} {cs : Cases .impure}
    (h : ∀ a ∈ cs.alts.toList, distC a.getCode = true → distC (G a) = true) (hd : distC (.cases cs) = true) :
    distC (.cases (mapAlts G cs)) = true := by
  rw [distC] at hd ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd ⊢
  refine ⟨by rw [ctorTags_mapAlts]; exact hd.1, List.all_eq_true.2 fun a' _ => ?_⟩
  obtain ⟨a', ha'⟩ := a'
  obtain ⟨a, ha, rfl⟩ := mem_mapAlts.1 (Array.mem_toList_iff.2 ha')
  rw [RCPass.altWith_getCode]
  exact h a ha (List.all_eq_true.1 hd.2 ⟨a, Array.mem_toList_iff.1 ha⟩ (Array.mem_toList_iff.2 (Array.mem_attach _ _)))

theorem Rr.distC {c c' : Code .impure} (h : Rr c c') : RcMain.distC c = true → RcMain.distC c' = true := by
  induction h with
  | refl c => exact id
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)
  | «let» d k k' _ ih => intro h; rw [RcMain.distC] at h ⊢; exact ih h
  | jp d b' k k' _ _ ihb ihk =>
    intro h
    rw [RcMain.distC] at h ⊢
    rw [RCPass.funWith_value]
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨ihk h.1, ihb h.2⟩
  | cases cs G _ ih => exact distC_mapAlts ih
  | uset x i y k k' _ _ ih | sset x i off y ty k k' _ _ ih => intro h; rw [RcMain.distC] at h ⊢; exact ih h
  | ins z n k _ _ => intro h; rw [RcMain.distC]; exact h
  | repl d k ci args w hv _ _ => intro h; rw [RcMain.distC] at h ⊢; exact h

theorem Rr.papNames {c c' : Code .impure} (h : Rr c c') : ∀ f ∈ RCB.papNames c', f ∈ RCB.papNames c := by
  induction h with
  | refl c => exact fun _ h => h
  | trans _ _ ih1 ih2 => exact fun e h => ih1 e (ih2 e h)
  | «let» d k k' _ ih =>
    intro e h
    rw [RCB.papNames] at h ⊢
    exact (List.mem_append.1 h).elim (List.mem_append_left _) fun h => List.mem_append_right _ (ih e h)
  | jp d b' k k' _ _ ihb ihk =>
    intro e h
    rw [RCB.papNames, RCPass.funWith_value] at h
    rw [RCB.papNames]
    exact (List.mem_append.1 h).elim (fun h => List.mem_append_left _ (ihb e h))
      fun h => List.mem_append_right _ (ihk e h)
  | cases cs G _ ih =>
    intro e h
    rw [RCB.papNames] at h ⊢
    exact mem_flatMap_mapAlts (fun a ha h => ih a ha e h) h
  | uset x i y k k' _ _ ih | sset x i off y ty k k' _ _ ih => intro e h; rw [RCB.papNames] at h ⊢; exact ih e h
  | ins z n k _ _ => intro e h; rw [RCB.papNames] at h; exact h
  | repl d k ci args w hv _ _ => intro e h; rw [RCB.papNames] at h ⊢; rw [hv]; exact h

/-- The numbers of object fields of the constructors of code. -/
def szs : Code .impure → List Nat
  | .let d k => (match d.value with | .ctor ci _ _ => [ci.size] | _ => []) ++ szs k
  | .jp d k => szs d.value ++ szs k
  | .cases cs => cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => szs a.getCode
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => szs k
  | _ => []
termination_by c => sizeOf c
decreasing_by
  · simp_wf; omega
  · have := sizeOf_value_lt d; simp_wf; omega
  · simp_wf; omega
  · rename_i hm
    have := Array.sizeOf_lt_of_mem hm; have := Alt.sizeOf_getCode_lt a
    have := Cases.sizeOf_alts_lt cs; simp_wf; omega
  · simp_wf <;> omega
  · simp_wf <;> omega

theorem Rr.szs {c c' : Code .impure} (h : Rr c c') : ∀ n ∈ szs c', n ∈ szs c := by
  induction h with
  | refl c => exact fun _ h => h
  | trans _ _ ih1 ih2 => exact fun e h => ih1 e (ih2 e h)
  | «let» d k k' _ ih =>
    intro e h
    rw [Gate.szs] at h ⊢
    exact (List.mem_append.1 h).elim (List.mem_append_left _) fun h => List.mem_append_right _ (ih e h)
  | jp d b' k k' _ _ ihb ihk =>
    intro e h
    rw [Gate.szs, RCPass.funWith_value] at h
    rw [Gate.szs]
    exact (List.mem_append.1 h).elim (fun h => List.mem_append_left _ (ihb e h))
      fun h => List.mem_append_right _ (ihk e h)
  | cases cs G _ ih =>
    intro e h
    rw [Gate.szs] at h ⊢
    exact mem_flatMap_mapAlts (fun a ha h => ih a ha e h) h
  | uset x i y k k' _ _ ih | sset x i off y ty k k' _ _ ih => intro e h; rw [Gate.szs] at h ⊢; exact ih e h
  | ins z n k _ _ => intro e h; rw [Gate.szs] at h; exact h
  | repl d k ci args w hv _ _ => intro e h; rw [Gate.szs] at h ⊢; exact List.mem_append_right _ h

/-- A constructor of the size `n` or a reuse of that size is in the code. -/
def SzIn (n : Nat) (c : Code .impure) : Prop := n ∈ Gate.szs c ∨ ∃ t, RCB.reuseName t n ∈ RCB.callees c

theorem SzIn.mono {n : Nat} {c c' : Code .impure} (h : SzIn n c) (h1 : ∀ n ∈ Gate.szs c, n ∈ Gate.szs c')
    (h2 : ∀ f ∈ RCB.callees c, f ∈ RCB.callees c') : SzIn n c' := h.imp (h1 n) fun ⟨t, h⟩ => ⟨t, h2 _ h⟩

/-- The called names: those of the source, resets and reuses for a constructor of the source. -/
theorem Rr.callees {c c' : Code .impure} (h : Rr c c') : ∀ f ∈ RCB.callees c', f ∈ RCB.callees c ∨
    (∃ n, SzIn n c ∧ f = RCB.resetName n) ∨ ∃ t n, t < 245 ∧ 0 < n ∧ n ∈ Gate.szs c ∧ f = RCB.reuseName t n := by
  induction h with
  | refl c => exact fun _ h => .inl h
  | trans h1 _ ih1 ih2 =>
    intro e h
    rcases ih2 e h with h | ⟨n, hs, h⟩ | ⟨t, n, ht, hn, hs, h⟩
    · exact ih1 e h
    · refine .inr (.inl ⟨n, ?_, h⟩)
      rcases hs with hs | ⟨t, hs⟩
      · exact .inl (h1.szs n hs)
      · rcases ih1 _ hs with h | ⟨m, -, h⟩ | ⟨t', m, -, -, hs, h⟩
        · exact .inr ⟨t, h⟩
        · simp [RCB.reuseName, RCB.resetName] at h
        · simp only [RCB.reuseName, Name.num.injEq] at h
          rw [h.2]; exact .inl hs
    · exact .inr (.inr ⟨t, n, ht, hn, h1.szs n hs, h⟩)
  | «let» d k k' _ ih =>
    intro e h
    rw [callees_let] at h
    have m1 : ∀ n ∈ Gate.szs k, n ∈ Gate.szs (.let d k) := fun n h => by rw [Gate.szs]; exact List.mem_append_right _ h
    have m2 : ∀ f ∈ RCB.callees k, f ∈ RCB.callees (.let d k) := fun n h => by
      rw [callees_let]; exact List.mem_append_right _ h
    rcases List.mem_append.1 h with h | h
    · exact .inl (by rw [callees_let]; exact List.mem_append_left _ h)
    · exact (ih e h).imp (m2 e) (Or.imp (fun ⟨n, hs, h⟩ => ⟨n, hs.mono m1 m2, h⟩) fun ⟨t, n, ht, hn, hs, h⟩ =>
        ⟨t, n, ht, hn, m1 n hs, h⟩)
  | jp d b' k k' _ _ ihb ihk =>
    intro e h
    rw [RCB.callees, RCPass.funWith_value] at h
    have m1 : ∀ n ∈ Gate.szs k, n ∈ Gate.szs (.jp d k) := fun n h => by rw [Gate.szs]; exact List.mem_append_right _ h
    have m2 : ∀ f ∈ RCB.callees k, f ∈ RCB.callees (.jp d k) := fun n h => by
      rw [RCB.callees]; exact List.mem_append_right _ h
    have m3 : ∀ n ∈ Gate.szs d.value, n ∈ Gate.szs (.jp d k) := fun n h => by
      rw [Gate.szs]; exact List.mem_append_left _ h
    have m4 : ∀ f ∈ RCB.callees d.value, f ∈ RCB.callees (.jp d k) := fun n h => by
      rw [RCB.callees]; exact List.mem_append_left _ h
    rcases List.mem_append.1 h with h | h
    · exact (ihb e h).imp (m4 e) (Or.imp (fun ⟨n, hs, h⟩ => ⟨n, hs.mono m3 m4, h⟩) fun ⟨t, n, ht, hn, hs, h⟩ =>
        ⟨t, n, ht, hn, m3 n hs, h⟩)
    · exact (ihk e h).imp (m2 e) (Or.imp (fun ⟨n, hs, h⟩ => ⟨n, hs.mono m1 m2, h⟩) fun ⟨t, n, ht, hn, hs, h⟩ =>
        ⟨t, n, ht, hn, m1 n hs, h⟩)
  | cases cs G _ ih =>
    intro e h
    rw [RCB.callees] at h
    obtain ⟨a', ha', h⟩ := mem_flatMap_alts.1 h
    obtain ⟨a, ha, rfl⟩ := mem_mapAlts.1 ha'
    rw [RCPass.altWith_getCode] at h
    have m1 : ∀ n ∈ Gate.szs a.getCode, n ∈ Gate.szs (.cases cs) := fun n h => by
      rw [Gate.szs]; exact (mem_flatMap_alts (g := Gate.szs)).2 ⟨a, ha, h⟩
    have m2 : ∀ f ∈ RCB.callees a.getCode, f ∈ RCB.callees (.cases cs) := fun n h => by
      rw [RCB.callees]; exact mem_flatMap_alts.2 ⟨a, ha, h⟩
    exact (ih a ha e h).imp (m2 e) (Or.imp (fun ⟨n, hs, h⟩ => ⟨n, hs.mono m1 m2, h⟩) fun ⟨t, n, ht, hn, hs, h⟩ =>
      ⟨t, n, ht, hn, m1 n hs, h⟩)
  | uset x i y k k' _ _ ih | sset x i off y ty k k' _ _ ih =>
    intro e h; unfold SzIn; rw [RCB.callees] at h ⊢; rw [Gate.szs]; exact ih e h
  | ins z n k _ hs =>
    intro e h
    rw [callees_let] at h
    rcases List.mem_append.1 h with h | h
    · exact .inr (.inl ⟨n, .inr hs, List.mem_singleton.1 h⟩)
    · exact .inl h
  | repl d k ci args w hv ht hn =>
    intro e h
    rw [callees_let] at h ⊢
    rw [Gate.szs, hv]
    rcases List.mem_append.1 h with h | h
    · exact .inr (.inr ⟨_, _, ht, hn, List.mem_append_left _ (List.mem_singleton.2 rfl), List.mem_singleton.1 h⟩)
    · exact .inl (List.mem_append_right _ h)

/-! ## Distinct binders -/

theorem count_flatMap_le {α : Type} {f g : α → List FVarId} {y : FVarId} : ∀ (l : List α),
    (∀ a ∈ l, (f a).count y ≤ (g a).count y) → (l.flatMap f).count y ≤ (l.flatMap g).count y
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, List.count_append, List.count_append]
    have := h a List.mem_cons_self
    have := count_flatMap_le l fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

/-- The projections and the other binders are binders, each once. -/
theorem count_binds {pf : Name → Option (List Bool)} (y : FVarId) {c : Code .impure} (hd : DSynP Pg io pf Cs Bs Γ c) :
    ((RCB.projs c).map Prod.fst ++ npB c).count y ≤ (binds c).count y := by
  induction hd with
  | «let» Γ d k t _ _ _ _ _ ih =>
    rw [RCB.projs, npB, binds]
    simp only [List.map_append, List.count_append, List.count_cons] at ih ⊢
    cases hv : d.value <;> simp [isProjV, List.count_cons] at ih ⊢ <;> omega
  | jp Γ d k ps _ _ _ _ _ _ _ _ _ ihb ihk =>
    rw [RCB.projs, npB, binds]
    simp only [List.map_append, List.count_append, List.count_cons] at *
    omega
  | casesO Γ cs _ _ _ ih | casesS Γ cs _ _ _ _ ih =>
    rw [RCB.projs, npB, binds, List.map_flatMap, List.count_append]
    have h1: ∀ (l : List { a // a ∈ cs.alts }), (∀ a ∈ l,
        ((RCB.projs a.1.getCode).map Prod.fst ++ npB a.1.getCode).count y ≤ (binds a.1.getCode).count y) →
        (l.flatMap fun a => (RCB.projs a.1.getCode).map Prod.fst).count y +
          (l.flatMap fun a => npB a.1.getCode).count y ≤ (l.flatMap fun a => binds a.1.getCode).count y := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a l ih =>
        intro h
        have := h a List.mem_cons_self
        have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
        simp only [List.flatMap_cons, List.count_append] at *
        omega
    exact h1 _ fun a _ => ih a.1 (Array.mem_toList_iff.2 a.2)
  | ret | jmp => simp [RCB.projs, npB]

theorem pair_unique {l : List (FVarId × FVarId)} (h : ∀ y, (l.map Prod.fst).count y ≤ 1) {y x x' : FVarId}
    (h1 : (y, x) ∈ l) (h2 : (y, x') ∈ l) : x = x' := by
  induction l with
  | nil => cases h1
  | cons p l ih =>
    have hl : ∀ z, (l.map Prod.fst).count z ≤ 1 := fun z => by
      have := h z; rw [List.map_cons, List.count_cons] at this; omega
    have hp : ∀ z, (p.1, z) ∉ l := fun z hz => by
      have h3 := h p.1
      rw [List.map_cons, List.count_cons] at h3
      have := List.count_pos_iff.2 (List.mem_map.2 ⟨_, hz, rfl⟩ : p.1 ∈ l.map Prod.fst)
      simp at h3
      omega
    rcases List.mem_cons.1 h1 with h1 | h1 <;> rcases List.mem_cons.1 h2 with h2 | h2
    · rw [← h1] at h2; exact (Prod.mk.inj h2).2.symm
    · subst h1; exact absurd (by assumption) (hp x')
    · subst h2; exact absurd (by assumption) (hp x)
    · exact ih hl h1 h2

/-! ## The borrowed variables -/

/-- **The borrowed variables added to a typing.** -/
theorem DSynR.addY {c : Code .impure} (hd : DSynR Pg io Cs Bs sp tk [] [] JT Γ T c) : ∀ (rj : List FVarId),
    (∀ e ∈ RCB.projs c, e.1 ∈ Y ↔ e.2 ∈ Y) → (∀ y ∈ npB c, y ∉ Y) → (∀ x ∈ RCB.rets rj c, x ∉ Yp) →
    DSynR Pg io Cs Bs sp tk Y Yp JT Γ T c := by
  induction hd with
  | ret Γ T x hx ht _ =>
    intro rj _ _ h3; rw [RCB.rets] at h3; exact .ret _ _ _ hx ht (h3 x (List.mem_singleton.2 rfl))
  | jmp Γ T j args xs ha hx ht hs => intro rj _ _ _; exact .jmp _ _ _ _ xs ha hx ht hs
  | «let» Γ T d k t hsp hv hty hy hio hyt hvt _ _ ih =>
    intro rj h1 h2 h3
    rw [RCB.projs] at h1
    rw [npB] at h2
    rw [RCB.rets] at h3
    refine .let _ _ _ _ t hsp hv hty hy hio hyt hvt ?_ (ih rj (fun e h => h1 e (List.mem_append_right _ h))
      (fun y h => h2 y (List.mem_append_right _ h)) h3)
    unfold YOK
    split
    · rename_i i x _ hv'
      exact h1 (d.fvarId, x) (List.mem_append_left _ (by rw [hv']; exact List.mem_singleton.2 rfl))
    · rename_i hv'
      refine h2 _ (List.mem_append_left _ ?_)
      have : isProjV d.value = false := by
        cases hv2 : d.value with
        | oproj i x h => exact absurd hv2 (hv' i x h)
        | _ => rfl
      rw [this]; exact List.mem_singleton.2 rfl
  | reset Γ T d k f x n fd hval hsp hs hty hx hxt hy hio hyt hyn _ hn _ ih =>
    intro rj h1 h2 h3
    rw [RCB.projs] at h1
    rw [npB] at h2
    rw [RCB.rets] at h3
    exact .reset _ _ _ _ f x n fd hval hsp hs hty hx hxt hy hio hyt hyn
      (h2 _ (List.mem_append_left _ (by rw [hval]; exact List.mem_singleton.2 rfl))) hn
      (ih rj (fun e h => h1 e (List.mem_append_right _ h)) (fun y h => h2 y (List.mem_append_right _ h)) h3)
  | reuse Γ T T₁ d k f args w₀ ys t fd ps hval hsp hs hps hl ha hty hx hyst hT₁ hy hio hyt _ _ ih =>
    intro rj h1 h2 h3
    rw [RCB.projs] at h1
    rw [npB] at h2
    rw [RCB.rets] at h3
    exact .reuse _ _ T₁ _ _ f args w₀ ys t fd ps hval hsp hs hps hl ha hty hx hyst hT₁ hy hio hyt
      (h2 _ (List.mem_append_left _ (by rw [hval]; exact List.mem_singleton.2 rfl)))
      (ih rj (fun e h => h1 e (List.mem_append_right _ h)) (fun y h => h2 y (List.mem_append_right _ h)) h3)
  | casesO Γ T cs hx hxt ht _ ih =>
    intro rj h1 h2 h3
    rw [RCB.projs] at h1
    rw [npB] at h2
    rw [RCB.rets] at h3
    exact .casesO _ _ _ hx hxt ht fun a ha => ih a ha rj (fun e h => h1 e (mem_flatMap_alts.2 ⟨a, ha, h⟩))
      (fun y h => h2 y (mem_flatMap_alts.2 ⟨a, ha, h⟩))
      fun x h => h3 x (mem_flatMap_alts (g := RCB.rets rj) |>.2 ⟨a, ha, h⟩)
  | casesS Γ T cs u hx hxt ht _ ih =>
    intro rj h1 h2 h3
    rw [RCB.projs] at h1
    rw [npB] at h2
    rw [RCB.rets] at h3
    exact .casesS _ _ _ u hx hxt ht fun a ha => ih a ha rj (fun e h => h1 e (mem_flatMap_alts.2 ⟨a, ha, h⟩))
      (fun y h => h2 y (mem_flatMap_alts.2 ⟨a, ha, h⟩))
      fun x h => h3 x (mem_flatMap_alts (g := RCB.rets rj) |>.2 ⟨a, ha, h⟩)
  | jp Γ T d k ps hps hpo hnd hpio hpn hpt _ hjt hj hu hsT _ _ ihb ihk =>
    intro rj h1 h2 h3
    rw [RCB.projs] at h1
    rw [npB] at h2
    rw [RCB.rets] at h3
    exact .jp _ _ _ _ ps hps hpo hnd hpio hpn hpt (fun p hp => h2 p (List.mem_append_left _ hp)) hjt hj hu hsT
      (ihb rj (fun e h => h1 e (List.mem_append_left _ h))
        (fun y h => h2 y (List.mem_append_right _ (List.mem_append_left _ h))) fun x h => h3 x (List.mem_append_left _ h))
      (ihk _ (fun e h => h1 e (List.mem_append_right _ h))
        (fun y h => h2 y (List.mem_append_right _ (List.mem_append_right _ h))) fun x h => h3 x (List.mem_append_right _ h))

/-! ## The object variables that the counting pass reads off the types -/

/-- The object variables of typed code are objects in the typing. -/
theorem objVars_io {c : Code .impure} (hd : DSynR Pg io Cs Bs sp tk Y Yp JT Γ T c) :
    ∀ y ∈ RC.objVarsCode c, io y = true := by
  have letc : ∀ {d : LetDecl .impure} {k : Code .impure} {t : RTy}, rtyOf d.type = .ok t →
      io d.fvarId = (t == .obj) → (∀ y ∈ RC.objVarsCode k, io y = true) →
      ∀ y ∈ RC.objVarsCode (.let d k), io y = true := by
    intro d k t hty hio ih y hy
    rw [RC.objVarsCode] at hy
    rcases List.mem_append.1 hy with hy | hy
    · rw [hty] at hy
      split at hy
      · rename_i h
        cases h
        rw [List.mem_singleton.1 hy, hio]; rfl
      · cases hy
    · exact ih y hy
  induction hd with
  | ret | jmp => intro y hy; simp [RC.objVarsCode] at hy
  | «let» Γ T d k t _ _ hty _ hio _ _ _ _ ih => exact letc hty hio ih
  | reset Γ T d k f x n fd _ _ _ hty _ _ _ hio _ _ _ _ _ ih => exact letc hty (by rw [hio]; rfl) ih
  | reuse Γ T T₁ d k f args w₀ ys t fd ps _ _ _ _ _ _ hty _ _ _ _ hio _ _ _ ih => exact letc hty (by rw [hio]; rfl) ih
  | casesO Γ T cs _ _ _ _ ih | casesS Γ T cs u _ _ _ _ ih =>
    intro y hy
    rw [RC.objVarsCode] at hy
    obtain ⟨a, ha, hy⟩ := mem_flatMap_alts.1 hy
    exact ih a ha y hy
  | jp Γ T d k ps _ _ _ hpio _ _ _ _ _ _ _ _ _ ihb ihk =>
    intro y hy
    rw [RC.objVarsCode] at hy
    rcases List.mem_append.1 hy with hy | hy
    · rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨p, hp, hy⟩ := List.mem_filterMap.1 hy
        split at hy
        · cases hy; exact hpio _ (List.mem_map.2 ⟨p, hp, rfl⟩)
        · cases hy
      · exact ihb y hy
    · exact ihk y hy

end PureVeir.Proof.RcMain.Gate
