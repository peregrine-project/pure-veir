module

public import PureVeir.Compiler.MSLay

/-!
# The layout check is sound, and the flattening lays out well-labelled code

* `layB_sound`, `layFB_sound`: the Boolean checks `layB`/`layFB` imply `Lay`/`LayF`
  (`PureVeir.Compiler.MSLay`).
* `flatten_lay`: the flattening of a well-labelled structured function (`WellLabelled`) lays it
  out: `LayF (flatten s) s`.
-/

public section

namespace PureVeir.Compiler

/-- **Soundness of the check.** -/
theorem layB_sound (bs : List MBlock) :
    ∀ (n : Nat) (env : List String) (R : List SBlock) (L : String) (A : List MArg)
      (pre : Array MOp) (t : STerm), layB bs n env R L A pre t = true → Lay bs env R L A pre t := by
  intro n
  induction n with
  | zero => intro env R L A pre t h; simp [layB] at h
  | succ n ih =>
    intro env R L A pre t h
    cases t with
    | ret v => exact .ret (of_decide_eq_true h)
    | unreachable => exact .unreachable (of_decide_eq_true h)
    | branch k args =>
      simp only [layB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .branch h.1 h.2
    | branchIf c k args els elsArgs =>
      simp only [layB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hk, h⟩ := h
      cases hf : SRegion.find? R els with
      | none => simp [hf] at h
      | some b =>
        rw [hf] at h
        simp only at h
        by_cases hm : mb L A pre (.condBr c (env.getD k "") args els elsArgs) ∈ bs
        · simp only [hm, ↓reduceIte] at h
          exact .branchIf hk hm hf (ih _ _ _ _ _ _ h)
        · simp only [hm, ↓reduceIte] at h
          match b, h with
          | .mk l [] o (.branch k₂ a₂), h =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hk2⟩, hm2⟩ := h
            exact .branchIfThr hk hk2 hm2 hf
    | branchTable v ty cases dflt =>
      simp only [layB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      exact .branchTable h.1.1 h.1.2 h.2
    | block r inputs succ =>
      match r, h with
      | .mk (e :: rest), h =>
        simp only [layB, Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        cases hf : SRegion.find? R succ with
        | none => simp [hf] at h2
        | some b =>
          rw [hf] at h2
          have hs := ih _ _ _ _ _ _ h2
          by_cases hm : mb L A pre (.br e.label inputs) ∈ bs
          · simp only [hm, decide_true, ↓reduceIte] at h1
            exact .blockJmp hm (ih _ _ _ _ _ _ h1) hf hs
          · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
              decide_eq_true_eq] at h1
            obtain ⟨⟨rfl, he⟩, h1⟩ := h1
            exact .blockIn he (ih _ _ _ _ _ _ h1) hf hs
    | loop r inputs =>
      match r, h with
      | .mk (e :: rest), h =>
        simp only [layB, Bool.and_eq_true, decide_eq_true_eq] at h
        exact .loop h.1 (ih _ _ _ _ _ _ h.2)
    | ifte c t e succ =>
      match t, e, h with
      | .mk (et :: ts), .mk (ee :: es), h =>
        simp only [layB, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨hm, h1⟩, h2⟩, h3⟩ := h
        cases hf : SRegion.find? R succ with
        | none => simp [hf] at h3
        | some b =>
          rw [hf] at h3
          exact .ifte hm (ih _ _ _ _ _ _ h1) (ih _ _ _ _ _ _ h2) hf (ih _ _ _ _ _ _ h3)

/-- **Soundness of the check of a function.** -/
theorem layFB_sound (f : MFunc) (s : SFunc) (h : layFB f s = true) : LayF f s := by
  unfold layFB at h
  unfold LayF
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, h4, ?_⟩
  split at h5
  · exact of_decide_eq_true h5
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
    exact ⟨h5.1, layB_sound _ _ _ _ _ _ _ _ h5.2⟩

/-! ## The flattening lays out well-labelled code -/

mutual
theorem labels_flattenT (env : List String) (t : STerm) :
    (flattenT env t).map (·.label) = labelsT t := by
  match t with
  | .block (.mk bs) _ succ => simp only [flattenT, labelsT]; exact labels_flattenBs _ bs
  | .loop (.mk bs) _ => simp only [flattenT, labelsT]; exact labels_flattenBs _ bs
  | .ifte _ (.mk ts) (.mk es) succ =>
    simp only [flattenT, labelsT, List.map_append]
    rw [labels_flattenBs _ ts, labels_flattenBs _ es]
  | .ret _ | .unreachable | .branch .. | .branchIf .. | .branchTable .. => rfl
termination_by structural t

theorem labels_flattenBs (env : List String) (bs : List SBlock) :
    (flattenBs env bs).map (·.label) = labelsBs bs := by
  match bs with
  | [] => rfl
  | .mk l a os t :: bs =>
    simp only [flattenBs, labelsBs, List.map_cons, List.map_append]
    rw [labels_flattenT env t, labels_flattenBs env bs]
termination_by structural bs
end

theorem map_label_sublist : ∀ (bs : List SBlock), List.Sublist (bs.map (·.label)) (labelsBs bs)
  | [] => List.Sublist.slnil
  | .mk l a os t :: bs => by
    simp only [List.map_cons, labelsBs]
    exact ((map_label_sublist bs).trans (List.sublist_append_right _ _)).cons_cons _

/-- A lookup in the blocks after a block finds the same block in the region, when the region's
    labels are distinct. -/
theorem find?_cons_of_nodup {b : SBlock} {post : List SBlock} {l : String} {x : SBlock}
    (hnd : ((b :: post).map (·.label)).Nodup) (h : SRegion.find? post l = some x) :
    SRegion.find? (b :: post) l = some x := by
  unfold SRegion.find? at h ⊢
  have hx := List.mem_of_find?_eq_some h
  have hl := List.find?_some h
  simp only [beq_iff_eq] at hl
  rw [List.find?_cons_of_neg]
  · exact h
  · simp only [beq_iff_eq]
    intro hb
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    exact hnd.1 ⟨x, hx, hl.trans hb.symm⟩

mutual
theorem lay_flattenT (FB : List MBlock) (env : List String) (R post : List SBlock) (t : STerm)
    (L : String) (A : List MArg) (pre : Array MOp)
    (hm : mb L A pre (flatTerm env t) ∈ FB) (hsub : List.Sublist (flattenT env t) FB)
    (hwl : wlT env.length post t = true)
    (hpost : ∀ b ∈ post, Lay FB env R b.label b.args b.ops b.term)
    (hfind : ∀ l x, SRegion.find? post l = some x → SRegion.find? R l = some x)
    (hnd : (FB.map (·.label)).Nodup) :
    Lay FB env R L A pre t := by
  have hsucc : ∀ succ, (SRegion.find? post succ).isSome = true →
      ∃ b, SRegion.find? R succ = some b ∧ Lay FB env R b.label b.args b.ops b.term := by
    intro succ hs
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨b, hfind _ _ hb, hpost b (List.mem_of_find?_eq_some hb)⟩
  match t with
  | .ret v => exact .ret hm
  | .unreachable => exact .unreachable hm
  | .branch k args =>
    simp only [wlT, decide_eq_true_eq] at hwl
    exact .branch hwl hm
  | .branchIf c k args els elsArgs =>
    simp only [wlT, Bool.and_eq_true, decide_eq_true_eq] at hwl
    obtain ⟨b, hb, hl⟩ := hsucc els hwl.2
    exact .branchIf hwl.1 hm hb hl
  | .branchTable v ty cases dflt =>
    simp only [wlT, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwl
    exact .branchTable hwl.1 hwl.2 hm
  | .block (.mk []) inputs succ => simp [wlT] at hwl
  | .block (.mk (e :: rest)) inputs succ =>
    simp only [wlT, Bool.and_eq_true] at hwl
    obtain ⟨⟨-, h2⟩, h3⟩ := hwl
    obtain ⟨b, hb, hl⟩ := hsucc succ h3
    have hs : List.Sublist (flattenBs (succ :: env) (e :: rest)) FB := hsub
    exact .blockJmp hm (lay_flattenBs FB (succ :: env) (e :: rest) (e :: rest) hs h2
      (fun _ _ h => h) hnd e (List.mem_cons_self ..)) hb hl
  | .loop (.mk []) inputs => simp [wlT] at hwl
  | .loop (.mk (e :: rest)) inputs =>
    simp only [wlT, Bool.and_eq_true] at hwl
    have hs : List.Sublist (flattenBs (e.label :: env) (e :: rest)) FB := hsub
    exact .loop hm (lay_flattenBs FB (e.label :: env) (e :: rest) (e :: rest) hs hwl.2
      (fun _ _ h => h) hnd e (List.mem_cons_self ..))
  | .ifte c (.mk (et :: ts)) (.mk (ee :: es)) succ =>
    simp only [wlT, Bool.and_eq_true] at hwl
    obtain ⟨⟨⟨⟨-, -⟩, h1⟩, h2⟩, h3⟩ := hwl
    obtain ⟨b, hb, hl⟩ := hsucc succ h3
    have hs : List.Sublist (flattenBs (succ :: env) (et :: ts) ++ flattenBs (succ :: env) (ee :: es))
      FB := hsub
    exact .ifte hm
      (lay_flattenBs FB (succ :: env) (et :: ts) (et :: ts) ((List.sublist_append_left _ _).trans hs)
        h1 (fun _ _ h => h) hnd et (List.mem_cons_self ..))
      (lay_flattenBs FB (succ :: env) (ee :: es) (ee :: es) ((List.sublist_append_right _ _).trans hs)
        h2 (fun _ _ h => h) hnd ee (List.mem_cons_self ..)) hb hl
  | .ifte c (.mk []) (.mk _) succ => simp [wlT] at hwl
  | .ifte c (.mk (_ :: _)) (.mk []) succ => simp [wlT] at hwl
termination_by structural t

theorem lay_flattenBs (FB : List MBlock) (env : List String) (R bs : List SBlock)
    (hsub : List.Sublist (flattenBs env bs) FB) (hwl : wlBs env.length bs = true)
    (hfind : ∀ l x, SRegion.find? bs l = some x → SRegion.find? R l = some x)
    (hnd : (FB.map (·.label)).Nodup) :
    ∀ b ∈ bs, Lay FB env R b.label b.args b.ops b.term := by
  match bs with
  | [] => intro b hb; cases hb
  | .mk l a os t :: post =>
    simp only [wlBs, Bool.and_eq_true] at hwl
    have hs : List.Sublist ({ label := l, args := a, ops := os, term := flatTerm env t } ::
      (flattenT env t ++ flattenBs env post)) FB := hsub
    have hs1 : List.Sublist (flattenT env t) FB :=
      ((List.sublist_append_left _ _).trans (List.sublist_cons_self _ _)).trans hs
    have hs2 : List.Sublist (flattenBs env post) FB :=
      ((List.sublist_append_right _ _).trans (List.sublist_cons_self _ _)).trans hs
    have hndb : ((SBlock.mk l a os t :: post).map (·.label)).Nodup := by
      have h1 := (hnd.sublist (hsub.map (·.label)))
      rw [labels_flattenBs] at h1
      exact h1.sublist (map_label_sublist _)
    have hfp : ∀ l' x, SRegion.find? post l' = some x → SRegion.find? R l' = some x :=
      fun l' x h => hfind l' x (find?_cons_of_nodup hndb h)
    have ihp := lay_flattenBs FB env R post hs2 hwl.2 hfp hnd
    have hb : Lay FB env R l a os t :=
      lay_flattenT FB env R post t l a os (hs.subset (List.mem_cons_self ..)) hs1 hwl.1 ihp hfp hnd
    intro b hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hb
    · exact ihp b hmem
termination_by structural bs
end

/-- **The flattening lays out well-labelled code.** -/
theorem flatten_lay (s : SFunc) (h : WellLabelled s) : LayF (flatten s) s := by
  obtain ⟨name, params, ret, ⟨bs⟩⟩ := s
  obtain ⟨hnd, hwl⟩ := h
  simp only [SRegion.blocks] at hnd hwl
  have hnd' : ((flattenBs [] bs).map (·.label)).Nodup := by rw [labels_flattenBs]; exact hnd
  refine ⟨rfl, rfl, rfl, hnd', ?_⟩
  simp only [flatten, SRegion.blocks]
  match bs, hnd', hwl with
  | [], _, _ => rfl
  | .mk l a os t :: rest, hnd', hwl =>
    refine ⟨rfl, ?_⟩
    exact lay_flattenBs (flattenBs [] (.mk l a os t :: rest)) [] (.mk l a os t :: rest)
      (.mk l a os t :: rest) (List.Sublist.refl _) hwl (fun _ _ h => h) hnd' _ (List.mem_cons_self ..)

/-! ## Witnesses -/

/-- `msWitness` (a nested `block`/`loop`) is well-labelled. -/
theorem msWitness_wellLabelled : WellLabelled msWitness := ⟨by decide, by decide⟩

/-- Its flattening lays it out. -/
theorem msWitness_flatten_lay : LayF (flatten msWitness) msWitness :=
  flatten_lay _ msWitness_wellLabelled

/-- The emitter's layout of `msWitness`: the body of the `block` continues the entry block (the
    flat code has no block `b`), and the `branch_if` to the block's level is a `condBr` to `done`. -/
def msWitnessFlat : MFunc :=
  { name := "w", params := [.i 64], ret := .i 64, blocks := [
      { label := "entry", args := [("x0", .i 64)], ops := #[], term := .br "h" [("x0", .i 64)] },
      { label := "h", args := [("n", .i 64)], ops := #[.const "z" (.i 64) 0, .icmp "c" 0 (.i 64) "n" "z"],
        term := .condBr "c" "done" [] "dec" [] },
      { label := "dec", args := [], ops := #[.const "one" (.i 64) 1, .binop "n1" "sub" (.i 64) "n" "one"],
        term := .br "h" [("n1", .i 64)] },
      { label := "done", args := [], ops := #[], term := .ret ("x0", .i 64) }] }

theorem msWitness_layInline : layFB msWitnessFlat msWitness = true := by decide

theorem msWitness_layInline' : LayF msWitnessFlat msWitness :=
  layFB_sound _ _ msWitness_layInline

/-- The check fails on a flat function whose loop branches to the wrong label. -/
theorem msWitness_layBad :
    layFB { msWitnessFlat with blocks := msWitnessFlat.blocks.map fun b =>
      if b.label == "dec" then { b with term := .br "entry" [("n1", .i 64)] } else b } msWitness = false := by
  decide

end PureVeir.Compiler
