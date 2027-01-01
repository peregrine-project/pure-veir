module

public import PureVeir.Proof.Gate.Full
public import PureVeir.Proof.ArrFront.Src
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# Constructor names and tags of alternatives through the passes

Both routes ask of the code that no alternative has the tag 250 or one from `2^63` on (`altRB`), and the route with arrays that
no constructor is `Array.mk` or `ByteArray.mk` (`nmkB`). `sqB false` is the first condition, `sqB true` is both. `sqB_fw`: code
that follows such code has the property. `sqB_outD`: `uqP` and `subD e` keep it. `classR_tags`: so `tagsRB` accepts the counted
program if the source has no such tag.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.Uniq
open PureVeir.Proof.RcMain.ArrF (nmkV nmkB)
open PureVeir.Proof.RcMain.Free.Reu (altRB)
open PureVeir.Proof.RcBig (tagNB)
open PureVeir.Proof.RcRlink (altKS Szs)

/-- No alternative has the tag 250 or one from `2^63` on, and with `q` no constructor is `Array.mk` or `ByteArray.mk`. -/
def sqB (q : Bool) (c : Code .impure) : Bool := (!q || nmkB c) && altRB c

variable {q : Bool}

theorem sqB_let {d : LetDecl .impure} {k : Code .impure} :
    sqB q (.let d k) = true ↔ (q = true → nmkV d.value = true) ∧ sqB q k = true := by
  unfold sqB; rw [nmkB, altRB]; cases q <;> simp [and_assoc]

theorem sqB_jp {d : FunDecl .impure} {k : Code .impure} :
    sqB q (.jp d k) = true ↔ sqB q d.value = true ∧ sqB q k = true := by
  unfold sqB; rw [nmkB, altRB]
  cases q
  · simp
  · simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true]
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

theorem all_attach {l : Array (Alt .impure)} {p : Alt .impure → Bool} :
    (l.attach.toList.all fun ⟨a, _⟩ => p a) = true ↔ ∀ a ∈ l.toList, p a = true := by
  rw [List.all_eq_true]
  exact ⟨fun h a ha => h ⟨a, Array.mem_toList_iff.1 ha⟩ (Array.mem_toList_iff.2 (Array.mem_attach _ _)),
    fun h a _ => h a.1 (Array.mem_toList_iff.2 a.2)⟩

theorem sqB_cases {cs : Cases .impure} :
    sqB q (.cases cs) = true ↔ ∀ a ∈ cs.alts.toList, tagNB a = true ∧ sqB q a.getCode = true := by
  unfold sqB
  rw [nmkB, altRB, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, all_attach (p := fun a => nmkB a.getCode),
    all_attach (p := fun a => altRB a.getCode), List.all_eq_true]
  simp only [Bool.and_eq_true, Bool.or_eq_true]
  exact ⟨fun h a ha => ⟨h.2.1 a ha, h.1.imp id fun h1 => h1 a ha, h.2.2 a ha⟩,
    fun h => ⟨by cases q with
      | false => exact .inl rfl
      | true => exact .inr fun a ha => (h a ha).2.1.resolve_left (by simp),
      fun a ha => (h a ha).1, fun a ha => (h a ha).2.2⟩⟩

/-! ## The code that the emitter gets -/

theorem tagNB_altKS {a a' : Alt .impure} (h : altKS a' = altKS a) (ht : tagNB a = true) : tagNB a' = true := by
  have key : ∀ b : Alt .impure, ctorTag? b = (match altKS b with | some (some q) => some q.1 | _ => none) := by
    intro b; cases b <;> rfl
  unfold tagNB at ht ⊢
  rw [key] at ht ⊢
  rw [h]; exact ht

theorem sqB_fw {rrd : Bool} {V : FVarId → Bool} {J : RcRlink.Crd} {Γ : Szs} {T : List FVarId} {cr : Nat}
    {c c' : Code .impure} (h : Fw rrd V J Γ T cr c c') :
    sqB q c = true → sqB q c' = true := by
  induction h with
  | ret | jmp => exact fun h => h
  | inc Γ T cr c k' x n cc pp h _ ih | dec Γ T cr c k' x n cc pp o h _ ih =>
    intro hc
    have := ih hc
    unfold sqB at this ⊢
    rw [nmkB, altRB]; exact this
  | tok Γ T cr c d' k' n M args x h1 h2 _ _ _ _ ih =>
    intro hc
    exact sqB_let.2 ⟨fun _ => by rw [h2]; rfl, ih hc⟩
  | «let» Γ T cr d d' k k' _ _ h3 _ _ _ ih =>
    intro hc
    obtain ⟨h4, h5⟩ := sqB_let.1 hc
    refine sqB_let.2 ⟨?_, ih h5⟩
    generalize d.value = v at h3 h4
    generalize d'.value = v' at h3
    cases h3 with
    | same => exact h4
    | reuse => exact fun _ => rfl
  | jp Γ T cr m d d' k k' _ _ _ _ _ ih1 ih2 =>
    intro hc
    obtain ⟨h4, h5⟩ := sqB_jp.1 hc
    exact sqB_jp.2 ⟨ih1 h4, ih2 h5⟩
  | cases Γ T cr cs cs' _ _ _ h3 _ ih =>
    intro hc
    refine sqB_cases.2 fun a' ha' => ?_
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ha'
    have h4 := congrArg (·[i]?) h3
    simp only [List.getElem?_map, hi, Option.map_some] at h4
    obtain ⟨a, ha, h5⟩ := Option.map_eq_some_iff.1 h4.symm
    obtain ⟨h6, h7⟩ := sqB_cases.1 hc a (List.mem_of_getElem? ha)
    exact ⟨tagNB_altKS h5.symm h6, ih i a a' ha hi h7⟩

/-! ## The passes on the source -/

theorem nmkV_rnL (σ : Rn) (v : LetValue .impure) : nmkV (rnL σ v) = nmkV v := by cases v <;> rfl

theorem nmkV_subL (e : FVarId) (v : LetValue .impure) : nmkV (subL e v) = nmkV v := by cases v <;> rfl

theorem sqB_leaf {c : Code .impure} (h1 : nmkB c = true) (h2 : altRB c = true) : sqB q c = true := by
  unfold sqB; rw [h1, h2]; cases q <;> rfl

mutual
theorem sqB_uqC (σ : Rn) (n : Nat) : ∀ c : Code .impure, sqB q c = true → sqB q (uqC σ n c).1 = true
  | .let d k, h => by
    obtain ⟨h1, h2⟩ := sqB_let.1 h
    rw [uqC]
    exact sqB_let.2 ⟨fun hq => (nmkV_rnL _ _).trans (h1 hq),sqB_uqC _ (n + 1) k h2⟩
  | .jp (.mk j b ps t v) k, h => by
    obtain ⟨h1, h2⟩ := sqB_jp.1 h
    have h3 := sqB_uqC (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) v h1
    have h4 := sqB_uqC ((j, uN n) :: σ) (uqC (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) v).2 k h2
    rw [uqC]
    dsimp only
    split
    · exact sqB_jp.2 ⟨h3, h4⟩
    · exact h4
  | .cases (.mk _ _ x alts), h => by
    rw [uqC]
    exact sqB_cases.2 (sqB_uqAs σ n alts (sqB_cases.1 h))
  | .return x, _ => by rw [uqC]; exact sqB_leaf (by rw [nmkB] <;> simp) (by rw [altRB] <;> simp)
  | .jmp j as, _ => by rw [uqC]; exact sqB_leaf (by rw [nmkB] <;> simp) (by rw [altRB] <;> simp)
  | .unreach _, _ => by
    rw [uqC]
    exact sqB_let.2 ⟨fun _ => rfl,sqB_leaf (by rw [nmkB] <;> simp) (by rw [altRB] <;> simp)⟩
  | .uset .., _ => by rw [uqC]; exact sqB_leaf (by rw [nmkB] <;> simp) (by rw [altRB] <;> simp)
  | .sset .., _ => by rw [uqC]; exact sqB_leaf (by rw [nmkB] <;> simp) (by rw [altRB] <;> simp)
  | .inc x m c p k h, hc => by
    rw [uqC]
    have h1 : sqB q k = true := by unfold sqB at hc ⊢; rw [nmkB, altRB] at hc; exact hc
    have := sqB_uqC σ n k h1
    unfold sqB at this ⊢; rw [nmkB, altRB]; exact this
  | .dec x m c p o k h, hc => by
    rw [uqC]
    have h1 : sqB q k = true := by unfold sqB at hc ⊢; rw [nmkB, altRB] at hc; exact hc
    have := sqB_uqC σ n k h1
    unfold sqB at this ⊢; rw [nmkB, altRB]; exact this
  | .oset .., h => by rw [uqC] <;> first | exact h | simp
  | .setTag .., h => by rw [uqC] <;> first | exact h | simp
  | .del .., h => by rw [uqC] <;> first | exact h | simp
  | .fun _ _ hh, _ => by cases hh

theorem sqB_uqAs (σ : Rn) (n : Nat) : ∀ as : Array (Alt .impure), (∀ a ∈ as.toList, tagNB a = true ∧ sqB q a.getCode = true) →
    ∀ a ∈ (uqAs σ n as).1.toList, tagNB a = true ∧ sqB q a.getCode = true
  | ⟨l⟩, h => by rw [uqAs]; exact sqB_uqAl σ n l h

theorem sqB_uqAl (σ : Rn) (n : Nat) : ∀ l : List (Alt .impure), (∀ a ∈ l, tagNB a = true ∧ sqB q a.getCode = true) →
    ∀ a ∈ (uqAl σ n l).1, tagNB a = true ∧ sqB q a.getCode = true
  | [], _ => by rw [uqAl]; intro a ha; cases ha
  | a :: l, h => by
    rw [uqAl]
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact sqB_uqA σ n a (h a List.mem_cons_self)
    · exact sqB_uqAl σ _ l (fun c hc => h c (List.mem_cons_of_mem _ hc)) b hb

theorem sqB_uqA (σ : Rn) (n : Nat) : ∀ a : Alt .impure, tagNB a = true ∧ sqB q a.getCode = true →
    tagNB (uqA σ n a).1 = true ∧ sqB q (uqA σ n a).1.getCode = true
  | .ctorAlt _ c _, h => by rw [uqA]; exact ⟨h.1, sqB_uqC σ n c h.2⟩
  | .default c, h => by rw [uqA]; exact ⟨h.1, sqB_uqC σ n c h.2⟩
  | .alt _ _ _ hh, _ => by cases hh
end

theorem tagNB_altWith (a : Alt .impure) (c : Code .impure) : tagNB (RC.altWith a c) = tagNB a := by cases a <;> rfl

theorem sqB_subK (e : FVarId) : ∀ c : Code .impure, sqB q c = true → sqB q (subK e c) = true := by
  refine code_ind' (fun d k ih => ?_) (fun d k ih1 ih2 => ?_) (fun cs ih => ?_) (fun x n cc pp k h _ => ?_)
    (fun x n cc pp o k h _ => ?_) (fun j as => ?_) (fun x => ?_) fun c ho => ?_
  · intro h
    obtain ⟨h1, h2⟩ := sqB_let.1 h
    rw [subK]; exact sqB_let.2 ⟨fun hq => (nmkV_subL _ _).trans (h1 hq), ih h2⟩
  · intro h
    obtain ⟨h1, h2⟩ := sqB_jp.1 h
    rw [subK]; exact sqB_jp.2 ⟨by rw [RCPass.funWith_value]; exact ih1 h1, ih2 h2⟩
  · intro h
    rw [subK_cases]
    refine sqB_cases.2 fun a' ha' => ?_
    obtain ⟨a, ha, rfl⟩ := mem_mapAlts.1 ha'
    obtain ⟨h1, h2⟩ := sqB_cases.1 h a ha
    exact ⟨by rw [tagNB_altWith]; exact h1, by rw [RCPass.altWith_getCode]; exact ih a ha h2⟩
  · intro hc; rw [subK] <;> first | exact hc | simp
  · intro hc; rw [subK] <;> first | exact hc | simp
  · intro _; rw [subK]; exact sqB_leaf (by rw [nmkB] <;> simp) (by rw [altRB] <;> simp)
  · intro hc; rw [subK_return]; exact hc
  · intro hc; cases c <;> first | exact absurd ho id | (rw [subK] <;> first | exact hc | simp)

/-- **The two passes on the source keep the names of constructors and the tags.** -/
theorem sqB_outD {e : FVarId} {d : Decl .impure} {b : Code .impure} (hv : d.value = .code b) (h : sqB q b = true) :
    sqB q (bodyD (outD e d)) = true := by
  rw [outD_body hv]
  have h1 : sqB q (uqB d b) = true := sqB_uqC _ _ b h
  unfold subB
  split
  · exact sqB_subK e _ h1
  · exact sqB_let.2 ⟨fun _ => rfl,sqB_subK e _ h1⟩

/-! ## The tags of the counted program -/

/-- No alternative of a `match` in the functions that `root` reaches has the tag 250 or one from `2^63` on. -/
def tagsS (root : Name) (ds : List (Decl .impure)) : Bool := (keep (reachD root ds) ds).all fun d => sqB false (bodyD d)

/-- **`tagsRB` accepts the counted program** of every program of the class whose source has no such tag. -/
theorem classR_tags {e : FVarId} {root : Name} {ds : List (Decl .impure)} {K : RcRlink.Kd} (hp : K.projB = true)
    (hf : freshE e = true) (h : classR root ds = true) (ht : tagsS root ds = true) :
    Free.Reu.tagsRB (RcRlink.cntOf e root (uqP ds) K).dr = true := by
  have hS : classS root ds = true := by unfold classR at h; exact (Bool.and_eq_true _ _ ▸ h).1
  obtain ⟨-, h1, -, -⟩ := classS_sound (rrd := K.rrd) hf hS
  have hj := classR_jumps (e := e) h
  have hsrc : ∀ d ∈ RcRlink.srcD e root (uqP ds), sqB false (bodyD d) = true := fun d' hd' => by
    unfold classS classX at hS
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hS
    have hn : (ds.map (·.name)).Nodup := hS.1.1.1.1.1.1.1.1
    rw [srcD_uq] at hd'
    obtain ⟨d, h2, rfl⟩ := List.mem_map.1 hd'
    obtain ⟨h3, h4⟩ := List.mem_filter.1 h2
    have hm : d ∈ keep (reachD root ds) ds :=
      List.mem_filter.2 ⟨h3, List.contains_iff_mem.2 (reachD_uq hn _ (List.contains_iff_mem.1 h4))⟩
    obtain ⟨b, hv, -⟩ := tyD_code (hS.1.1.1.1.1.1.2 d hm).1.1
    have h5 := List.all_eq_true.1 ht d hm
    unfold bodyD at h5
    rw [hv] at h5
    exact sqB_outD hv h5
  rw [cntOf_eq]
  refine List.all_eq_true.2 fun d' hd' => ?_
  rw [h1.dr_eq hp] at hd'
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
  exact sqB_fw (h1.follows hj hd) (hsrc d hd)

/-! ## Closures -/

/-- The reset/reuse pass keeps the closures. -/
theorem Rr.paps {c c' : Code .impure} (h : Rr c c') : ∀ f ∈ RCB.papNames c, f ∈ RCB.papNames c' := by
  induction h with
  | refl c => exact fun _ h => h
  | trans _ _ ih1 ih2 => exact fun e h => ih2 e (ih1 e h)
  | «let» d k k' _ ih => exact fun e h => (papNames_let e).2 (((papNames_let e).1 h).imp id (ih e))
  | jp d b' k k' _ _ ihb ihk =>
    intro e h
    rw [RCB.papNames, RCPass.funWith_value]
    rw [RCB.papNames] at h
    exact (List.mem_append.1 h).elim (fun h => List.mem_append_left _ (ihb e h))
      fun h => List.mem_append_right _ (ihk e h)
  | cases cs G _ ih =>
    intro e h
    rw [RCB.papNames] at h ⊢
    obtain ⟨a, ha, hz⟩ := mem_flatMap_alts.1 h
    exact mem_flatMap_alts.2 ⟨_, mem_mapAlts.2 ⟨a, ha, rfl⟩, by rw [RCPass.altWith_getCode]; exact ih a ha e hz⟩
  | uset x i y k k' _ _ ih | sset x i off y ty k k' _ _ ih => intro e h; rw [RCB.papNames] at h ⊢; exact ih e h
  | ins z n k _ _ => exact fun e h => (papNames_let e).2 (.inr h)
  | repl d k ci args w hv _ _ =>
    intro e h
    refine (papNames_let e).2 (.inr (((papNames_let e).1 h).resolve_left fun ⟨_, _, h1⟩ => ?_))
    rw [hv] at h1; cases h1

end PureVeir.Proof.RcMain.Gate
