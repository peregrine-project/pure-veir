module

public import PureVeir.Proof.Gate.Out
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The check of the counted program accepts the output of the passes

`infer_accepts`: for a program of the class (`ProgOK`, `SymOK`) the check `cntGate` of the counted program that
`cntOf` builds holds, for all kinds with borrowed projections. No run of the passes is needed.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Reu
open PureVeir.Proof.RcBlink (auxNamesB)
open PureVeir.Proof.RcRlink (Kd shSk shNm skL passR Cnt cntOf cntGate rdOK codeOK all2)

/-! ## Lists -/

theorem nodupS_complete : ∀ {xs : List String}, xs.Nodup → nodupS xs = true
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    simp only [nodupS, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨by simpa using h.1, nodupS_complete h.2⟩

theorem nodup_map_on {α β : Type} {f : α → β} : ∀ {l : List α}, l.Nodup →
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, hi => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_on h.2 fun b hb c hc => hi b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    exact h.1 (hi b (List.mem_cons_of_mem _ hb) a List.mem_cons_self e ▸ hb)

theorem nodup_dups {α : Type} [BEq α] [LawfulBEq α] : ∀ l : List α, l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.2 ⟨?_, nodup_dups _⟩
    intro h
    rw [List.mem_eraseDups, List.mem_filter] at h
    simp at h
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- The value of a key that has one value. -/
theorem lookup_unique {β : Type} {k : Name} {v : β} : ∀ {l : List (Name × β)}, (k, v) ∈ l →
    (∀ v', (k, v') ∈ l → v' = v) → l.lookup k = some v
  | [], h, _ => by cases h
  | (k', v') :: l, h, hu => by
    rw [List.lookup_cons]
    by_cases e : k = k'
    · subst e
      rw [beq_self_eq_true]
      exact congrArg some (hu v' List.mem_cons_self)
    · rw [beq_false_of_ne e]
      refine lookup_unique ((List.mem_cons.1 h).resolve_left fun h => e (congrArg Prod.fst h)) fun v' hv' =>
        hu v' (List.mem_cons_of_mem _ hv')

theorem all2_filterMap {α β : Type} {p : β → α → Bool} {g : α → Option β} : ∀ {l : List α},
    (∀ a ∈ l, ∃ b, g a = some b ∧ p b a = true) → all2 p (l.filterMap g) l = true
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨b, h1, h2⟩ := h a List.mem_cons_self
    rw [List.filterMap_cons_some h1, all2, h2, all2_filterMap fun x hx => h x (List.mem_cons_of_mem _ hx)]
    rfl

theorem mem_selF_zipIdx {g : Param .impure × Nat → Bool} : ∀ (l : List (Param .impure)) (n i : Nat) (p : Param .impure),
    (p, i) ∈ l.zipIdx n → g (p, i) = false → p.fvarId ∈ selF ((l.zipIdx n).map g) (l.map (·.fvarId))
  | [], _, _, _, h, _ => by cases h
  | q :: l, n, i, p, h, hg => by
    simp only [List.zipIdx_cons, List.map_cons, selF] at h ⊢
    rcases List.mem_cons.1 h with h | h
    · cases h; rw [hg]; exact List.mem_cons_self
    · have := mem_selF_zipIdx l (n + 1) i p h hg
      split
      · exact this
      · exact List.mem_cons_of_mem _ this

theorem isObjTy_complete {t : Expr} (h : rtyOf t = .ok .obj) : isObjTy t = true := by
  unfold isObjTy; rw [h]

/-! ## The counted program -/

variable {Es : List MemCall} {Ds : List (Decl .impure)} {root : Name} {Bs : List Name} {K : Kd}

/-- **The counted program** of the declarations `Ds` that `root` reaches, with the functions `Es` that the emitter
    supplies: `cntOf` for `Es = []` (`cntOf_eq`), `cntOfA` for the array functions. -/
def cntX (Es : List MemCall) (Ds : List (Decl .impure)) (root : Name) (K : Kd) : Cnt :=
  let r1 := RCB.rrProg (pX Es Ds) [root] false K.rrd
  let P1 := r1.1
  let roots := [root] ++ r1.2.map shNm
  let S := inferX Es P1 roots K.projB
  let P2 := RCB.rcProgB P1 S true K.projB
  let r3 := if K.mask && !K.rrd then RCB.rmProg P2 (RCB.reach P1 roots) else (P2, [])
  let r3 := (RCB.tailProg r3.1, r3.2)
  let dr := Ds.filterMap fun d => r3.1.decl? d.name
  let used := dr.flatMap refsD
  let sk := skL K.rrd r1.2 r3.2
  let ss := sk.filter fun s => used.contains (skName s)
  { dr, rd := ss.filterMap fun s => r3.1.decl? (skName s), ss, sk
    mok := r3.2.all fun q => q.2 != 0
    no := (used.filter fun f => (r3.1.decl? f).isNone).eraseDups
    fl := (Ds.filterMap fun d => (P1.decl? d.name).map fun _ =>
        (d.name, (RCB.paramFlagsB P1 S d.name).getD [])) ++
      (ss.filterMap fun | .reuseD t n => some (RCB.reuseName t n, List.replicate (n + 1) true) | _ => none) ++
      Es.map fun e => (e.name, e.fl)
    ys := Ds.filterMap fun d => (P1.decl? d.name).map fun d1 =>
        (d.name, match d1.value with | .code b => RCB.borVars K.projB S d.name d1 b | _ => []) }

theorem cntOf_eq (e : FVarId) (root : Name) (ds : List (Decl .impure)) (K : Kd) :
    cntOf e root ds K = cntX [] (dsOf e (reachD root ds) ds) root K := by
  unfold cntX
  simp only [pX_nil, inferX_nil, List.map_nil, List.append_nil]
  rfl

/-- The called names of the output. -/
abbrev usedN (Es : List MemCall) (Ds : List (Decl .impure)) (root : Name) (K : Kd) : List Name :=
  (Ds.map (oD Es Ds root K)).flatMap refsD
/-- The functions of reset and reuse that the output calls. -/
abbrev ssN (Es : List MemCall) (Ds : List (Decl .impure)) (root : Name) (K : Kd) : List Sk :=
  (sks Es Ds root K).filter fun s => (usedN Es Ds root K).contains (skName s)

/-- **The symbols of the program** do not clash. -/
structure SymOK (Ds : List (Decl .impure)) (Bs : List Name) : Prop where
  /-- Different names have different symbols. -/
  inj : ∀ f ∈ Ds.map (·.name) ++ Bs, ∀ g ∈ Ds.map (·.name) ++ Bs, sy f = sy g → f = g
  /-- No symbol is that of a companion. -/
  clo : ∀ g ∈ cloN Ds, ∀ f ∈ Ds.map (·.name) ++ Bs, sy g ++ "._clo" ≠ sy f
  /-- No symbol is one of the runtime. -/
  fix : ∀ f ∈ Ds.map (·.name) ++ Bs, sy f ∉ fixSyms

theorem filterMap_all_some {α β : Type} {g : α → Option β} {f : α → β} : ∀ {l : List α}, (∀ a ∈ l, g a = some (f a)) →
    l.filterMap g = l.map f
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons_some (h a List.mem_cons_self), List.map_cons,
      filterMap_all_some fun b hb => h b (List.mem_cons_of_mem _ hb)]

section
variable (h : ProgOK Es Ds root Bs K.rrd) (hp : K.projB = true)
include h hp

omit h in
/-- The parts of the counted program, by the passes of `Out.lean`. -/
theorem cntX_eq : cntX Es Ds root K =
    { dr := Ds.filterMap fun d => (p4 Es Ds root K).decl? d.name
      rd := ((sks Es Ds root K).filter fun s => ((Ds.filterMap fun d => (p4 Es Ds root K).decl? d.name).flatMap refsD).contains
        (skName s)).filterMap fun s => (p4 Es Ds root K).decl? (skName s)
      ss := (sks Es Ds root K).filter fun s => ((Ds.filterMap fun d => (p4 Es Ds root K).decl? d.name).flatMap refsD).contains
        (skName s)
      sk := sks Es Ds root K
      mok := (r3 Es Ds root K).2.all fun q => q.2 != 0
      no := (((Ds.filterMap fun d => (p4 Es Ds root K).decl? d.name).flatMap refsD).filter fun f =>
        ((p4 Es Ds root K).decl? f).isNone).eraseDups
      fl := (Ds.filterMap fun d => ((p1 Es Ds root K.rrd).decl? d.name).map fun _ =>
          (d.name, flS (p1 Es Ds root K.rrd) (sg Es Ds root K.rrd) d.name)) ++
        (((sks Es Ds root K).filter fun s => ((Ds.filterMap fun d => (p4 Es Ds root K).decl? d.name).flatMap refsD).contains
          (skName s)).filterMap fun
            | .reuseD t n => some (RCB.reuseName t n, List.replicate (n + 1) true) | _ => none) ++
        Es.map fun e => (e.name, e.fl)
      ys := Ds.filterMap fun d => ((p1 Es Ds root K.rrd).decl? d.name).map fun d1 =>
        (d.name, match d1.value with
          | .code b => RCB.borVars true (sg Es Ds root K.rrd) d.name d1 b | _ => []) } := by
  unfold cntX
  rw [hp]
  rfl

theorem ProgOK.dr_src : (Ds.filterMap fun d => (p4 Es Ds root K).decl? d.name) = Ds.map (oD Es Ds root K) :=
  filterMap_all_some fun _ hd => h.p4_src hd

theorem ProgOK.dr_eq : (cntX Es Ds root K).dr = Ds.map (oD Es Ds root K) := by rw [cntX_eq hp]; exact h.dr_src hp

theorem ProgOK.sk_eq : (cntX Es Ds root K).sk = sks Es Ds root K := by rw [cntX_eq hp]

theorem ProgOK.ss_eq : (cntX Es Ds root K).ss = ssN Es Ds root K := by rw [cntX_eq hp]; dsimp only; rw [h.dr_src hp]

theorem ProgOK.rd_eq : (cntX Es Ds root K).rd = (ssN Es Ds root K).filterMap fun s =>
    (p4 Es Ds root K).decl? (skName s) := by rw [cntX_eq hp]; dsimp only; rw [h.dr_src hp]

theorem ProgOK.no_eq : (cntX Es Ds root K).no =
    ((usedN Es Ds root K).filter fun f => ((p4 Es Ds root K).decl? f).isNone).eraseDups := by
  rw [cntX_eq hp]; dsimp only; rw [h.dr_src hp]

theorem ProgOK.fl_src : (cntX Es Ds root K).fl = (Ds.map fun d =>
      (d.name, flS (s1 Es Ds root K.rrd) (sg Es Ds root K.rrd) d.name)) ++
    ((ssN Es Ds root K).filterMap fun
      | .reuseD t n => some (RCB.reuseName t n, List.replicate (n + 1) true) | _ => none) ++
    Es.map fun e => (e.name, e.fl) := by
  rw [cntX_eq hp]
  dsimp only
  rw [h.dr_src hp]
  congr 2
  exact filterMap_all_some fun d hd => by rw [h.p1_src hd, Option.map_some, flS_st]

theorem ProgOK.ys_eq : (cntX Es Ds root K).ys = Ds.map fun d =>
    (d.name, yvD (pS Es Ds) K.rrd (sg Es Ds root K.rrd) d (bodyD d)) := by
  rw [cntX_eq hp]
  exact filterMap_all_some fun d hd => by rw [h.p1_src hd]; rfl

/-- The entries of the flags. -/
theorem ProgOK.mem_fl {f : Name} {fl : List Bool} (hv : (f, fl) ∈ (cntX Es Ds root K).fl) :
    (∃ d ∈ Ds, d.name = f ∧ fl = flS (s1 Es Ds root K.rrd) (sg Es Ds root K.rrd) f) ∨
    (∃ t n, Sk.reuseD t n ∈ ssN Es Ds root K ∧ RCB.reuseName t n = f ∧ fl = List.replicate (n + 1) true) ∨
      ∃ e ∈ Es, e.name = f ∧ fl = e.fl := by
  rw [h.fl_src hp] at hv
  rcases List.mem_append.1 hv with hv | hv
  · rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨d', hd', e⟩ := List.mem_map.1 hv
      cases e; exact .inl ⟨d', hd', rfl, rfl⟩
    · obtain ⟨s, hs, e⟩ := List.mem_filterMap.1 hv
      split at e
      · cases e; exact .inr (.inl ⟨_, _, hs, rfl, rfl⟩)
      · cases e
  · obtain ⟨e, he, h1⟩ := List.mem_map.1 hv
    cases h1; exact .inr (.inr ⟨e, he, rfl, rfl⟩)

/-- The flags of a declaration of the source. -/
theorem ProgOK.F_src {d : Decl .impure} (hd : d ∈ Ds) :
    (cntX Es Ds root K).F d.name = flS (s1 Es Ds root K.rrd) (sg Es Ds root K.rrd) d.name := by
  unfold Cnt.F
  rw [lookup_unique (v := flS (s1 Es Ds root K.rrd) (sg Es Ds root K.rrd) d.name)]
  · rfl
  · rw [h.fl_src hp]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))
  · intro v' hv
    rcases h.mem_fl hp hv with ⟨-, -, -, e⟩ | ⟨t, n, -, h1, -⟩ | ⟨e, he, h1, -⟩
    · exact e
    · exact absurd h1.symm (h.src_ne hd (.inr (.inl ⟨t, n, rfl⟩)))
    · exact absurd h1.symm (h.exD d hd e he)

/-- The flags of a function of `Es`. -/
theorem ProgOK.F_ex {e : MemCall} (he : e ∈ Es) : (cntX Es Ds root K).F e.name = e.fl := by
  have huq : ∀ e' ∈ Es, e'.name = e.name → e' = e := fun e' he' h1 => by
    have h2 := h.pX_ex he'
    have h3 := find_exSig h.ex.nd he
    have key : ∀ {l : List MemCall}, (l.map (·.name)).Nodup → e ∈ l → e' ∈ l → e' = e := by
      intro l
      induction l with
      | nil => intro _ h; cases h
      | cons a l ih =>
        intro hn h3 h4
        rw [List.map_cons, List.nodup_cons] at hn
        rcases List.mem_cons.1 h3 with h5 | h5 <;> rcases List.mem_cons.1 h4 with h6 | h6
        · rw [h5, h6]
        · exact absurd (List.mem_map.2 ⟨e', h6, by rw [← h5, h1]⟩) hn.1
        · exact absurd (List.mem_map.2 ⟨e, h5, by rw [← h6, h1]⟩) hn.1
        · exact ih hn.2 h5 h6
    exact key h.ex.nd he he'
  unfold Cnt.F
  rw [lookup_unique (v := e.fl)]
  · rfl
  · rw [h.fl_src hp]
    exact List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩)
  · intro v' hv
    rcases h.mem_fl hp hv with ⟨d, hd, h1, -⟩ | ⟨t, n, -, h1, -⟩ | ⟨e', he', h1, h2⟩
    · exact absurd h1 (h.exD d hd e he)
    · exact absurd h1 (h.exRt (.inr (.inl ⟨t, n, rfl⟩)) e he)
    · rw [h2, huq e' he' h1]

/-- The flags of a reuse without a reset. -/
theorem ProgOK.F_reuseD {t n : Nat} (hs : Sk.reuseD t n ∈ ssN Es Ds root K) :
    (cntX Es Ds root K).F (RCB.reuseName t n) = List.replicate (n + 1) true := by
  have hr : RtName (RCB.reuseName t n) := .inr (.inl ⟨t, n, rfl⟩)
  unfold Cnt.F
  rw [lookup_unique (v := List.replicate (n + 1) true)]
  · rfl
  · rw [h.fl_src hp]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.2 ⟨_, hs, rfl⟩))
  · intro v' hv
    rcases h.mem_fl hp hv with ⟨d, hd, h1, -⟩ | ⟨t', n', -, h1, h2⟩ | ⟨e', he', h1, -⟩
    · exact absurd h1 (h.src_ne hd hr)
    · simp only [RCB.reuseName, Name.num.injEq, true_and] at h1
      rw [h2, h1.2]
    · exact absurd h1.symm (h.exRt hr e' he')

/-- The borrowed variables of a declaration of the source. -/
theorem ProgOK.Yv_src {d : Decl .impure} (hd : d ∈ Ds) :
    (cntX Es Ds root K).Yv d.name = yvD (pS Es Ds) K.rrd (sg Es Ds root K.rrd) d (bodyD d) := by
  unfold Cnt.Yv
  rw [h.ys_eq hp, lookup_unique (v := yvD (pS Es Ds) K.rrd (sg Es Ds root K.rrd) d (bodyD d))]
  · rfl
  · exact List.mem_map.2 ⟨d, hd, rfl⟩
  · intro v' hv
    obtain ⟨d', hd', e⟩ := List.mem_map.1 hv
    have h1 : d'.name = d.name := congrArg Prod.fst e
    have h2 := pX_mem (Es := Es) h.nd hd'
    rw [h1, pX_mem (Es := Es) h.nd hd] at h2
    cases h2; cases e; rfl

/-! ## All declarations -/

omit hp in
theorem ProgOK.used_iff {f : Name} : f ∈ usedN Es Ds root K ↔ ∃ d ∈ Ds, f ∈ RCB.callees (oB Es Ds root K d) := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨d', hd', hf⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    exact ⟨d, hd, (mem_refsD_callees (b := oB Es Ds root K d) rfl).1 hf⟩
  · rintro ⟨d, hd, hf⟩
    exact ⟨_, List.mem_map.2 ⟨d, hd, rfl⟩, (mem_refsD_callees (b := oB Es Ds root K d) rfl).2 hf⟩

omit h hp in
theorem mem_ssN {s : Sk} : s ∈ ssN Es Ds root K ↔ s ∈ sks Es Ds root K ∧ skName s ∈ usedN Es Ds root K := by
  rw [List.mem_filter, List.contains_iff_mem]

theorem ProgOK.mem_all {d' : Decl .impure} (hd : d' ∈ (cntX Es Ds root K).all) :
    (∃ d ∈ Ds, d' = oD Es Ds root K d) ∨ ∃ s ∈ ssN Es Ds root K, ∃ b, SigSk d' s ∧ d'.value = .code b ∧ Lin b ∧
      hasSelfTail d'.name b = false := by
  rcases List.mem_append.1 hd with hd | hd
  · rw [h.dr_eq hp] at hd
    obtain ⟨d, h1, rfl⟩ := List.mem_map.1 hd
    exact .inl ⟨d, h1, rfl⟩
  · rw [h.rd_eq hp] at hd
    obtain ⟨s, hs, h1⟩ := List.mem_filterMap.1 hd
    obtain ⟨d, b, h2, h3, h4⟩ := h.p4_sk (mem_ssN.1 hs).1
    rw [h2] at h1; cases h1
    exact .inr ⟨s, hs, b, h3, h4⟩

theorem ProgOK.src_all {d : Decl .impure} (hd : d ∈ Ds) : oD Es Ds root K d ∈ (cntX Es Ds root K).all :=
  List.mem_append_left _ (by rw [h.dr_eq hp]; exact List.mem_map.2 ⟨d, hd, rfl⟩)

theorem ProgOK.sk_all {s : Sk} (hs : s ∈ ssN Es Ds root K) : ∃ d ∈ (cntX Es Ds root K).all, d.name = skName s := by
  obtain ⟨d, b, h2, h3, -⟩ := h.p4_sk (mem_ssN.1 hs).1
  exact ⟨d, List.mem_append_right _ (by rw [h.rd_eq hp]; exact List.mem_filterMap.2 ⟨s, hs, h2⟩), h3.name⟩

omit hp in
/-- The functions of reset and reuse are listed once. -/
theorem ProgOK.sks_nodup : (sks Es Ds root K).Nodup := by
  have n1 : (shs Es Ds root K.rrd).Nodup := by rw [p1_shapes]; exact nodup_dups _
  have n2 : (r3 Es Ds root K).2.Nodup := by
    unfold r3
    split
    · exact nodup_dups _
    · exact List.nodup_nil
  refine List.nodup_append.2 ⟨nodup_map_on n1 fun q _ q' _ e => ?_, nodup_map_on n2 fun q _ q' _ e => ?_,
    fun a ha b hb e => ?_⟩
  · exact shNm_inj (by rw [← shSk_name (rrd := K.rrd), ← shSk_name (rrd := K.rrd), e])
  · cases q; cases q'; cases e; rfl
  · obtain ⟨⟨n, _ | t⟩, -, rfl⟩ := List.mem_map.1 ha
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hb
      have := h.mask_ne q' hq'
      exact this (Sk.reset.inj (show Sk.reset n 0 = .reset q'.1 q'.2 from e)).2.symm
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hb
      revert e; unfold shSk; cases K.rrd.d <;> simp

omit h hp in
theorem sk_name_inj {s s' : Sk} (hs : s ∈ sks Es Ds root K) (hs' : s' ∈ sks Es Ds root K) (e : skName s = skName s') : s = s' :=
  sk_inj (sks_ok s hs) (sks_ok s' hs') (by rw [e])

omit hp in
theorem ProgOK.ss_names : ((ssN Es Ds root K).map skName).Nodup :=
  nodup_map_on (h.sks_nodup.filter _) fun _ ha _ hb e => sk_name_inj (mem_ssN.1 ha).1 (mem_ssN.1 hb).1 e

theorem ProgOK.rd_names : (cntX Es Ds root K).rd.map (·.name) = (ssN Es Ds root K).map skName := by
  rw [h.rd_eq hp]
  have : ∀ l : List Sk, (∀ s ∈ l, s ∈ sks Es Ds root K) →
      (l.filterMap fun s => (p4 Es Ds root K).decl? (skName s)).map (·.name) = l.map skName := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons s l ih =>
      intro hl
      obtain ⟨d, b, h2, h3, -⟩ := h.p4_sk (hl s List.mem_cons_self)
      rw [List.filterMap_cons_some (f := fun s => (p4 Es Ds root K).decl? (skName s)) h2,
        List.map_cons, List.map_cons, h3.name,
        ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
  exact this _ fun s hs => (mem_ssN.1 hs).1

omit h in
theorem dr_names (h : ProgOK Es Ds root Bs K.rrd) : (cntX Es Ds root K).dr.map (·.name) = Ds.map (·.name) := by
  rw [h.dr_eq hp, List.map_map]; rfl

/-- **The declarations have distinct names.** -/
theorem ProgOK.all_nodup : ((cntX Es Ds root K).all.map (·.name)).Nodup := by
  rw [Cnt.all, List.map_append, dr_names hp h, h.rd_names hp]
  refine List.nodup_append.2 ⟨h.nd, h.ss_names, fun a ha b hb e => ?_⟩
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hb
  exact h.src_ne hd (rtName_sk s) e

/-! ## The reached names -/

theorem ProgOK.refs_src {d : Decl .impure} (hd : d ∈ Ds) :
    refsN (cntX Es Ds root K).all d.name = refsD (oD Es Ds root K d) :=
  refsN_of_nodup (h.all_nodup hp) _ (h.src_all hp hd)

theorem ProgOK.root_R : root ∈ (cntX Es Ds root K).R root := (reachD_closed root (h.all_nodup hp)).1

theorem ProgOK.closed_R : ∀ f ∈ (cntX Es Ds root K).R root, ∀ g ∈ refsN (cntX Es Ds root K).all f,
    g ∈ (cntX Es Ds root K).R root := (reachD_closed root (h.all_nodup hp)).2.2

/-- Every declaration of the source is reached. -/
theorem ProgOK.src_R : ∀ d ∈ Ds, d.name ∈ (cntX Es Ds root K).R root := by
  refine h.conn (· ∈ (cntX Es Ds root K).R root) (h.root_R hp) fun d hd hR g hg => ?_
  refine h.closed_R hp _ hR g ?_
  rw [h.refs_src hp hd]
  exact (mem_refsD_callees (b := oB Es Ds root K d) rfl).2 (h.outKeeps hd g hg)

theorem ProgOK.used_R {f : Name} (hf : f ∈ usedN Es Ds root K) : f ∈ (cntX Es Ds root K).R root := by
  obtain ⟨d', hd', hf⟩ := List.mem_flatMap.1 hf
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
  exact h.closed_R hp _ (h.src_R hp d hd) f (by rw [h.refs_src hp hd]; exact hf)

theorem ProgOK.R_sub : ∀ f ∈ (cntX Es Ds root K).R root, f = root ∨ f ∈ usedN Es Ds root K := by
  refine reachD_sound (M := fun f => f = root ∨ f ∈ usedN Es Ds root K) (.inl rfl) fun f _ g hg => .inr ?_
  unfold refsN at hg
  split at hg
  · rename_i d' hd'
    rcases h.mem_all hp (progC_some hd').1 with ⟨d, hd, rfl⟩ | ⟨s, -, b, -, h1, h2, -⟩
    · exact List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨d, hd, rfl⟩, hg⟩
    · rw [mem_refsD_callees h1, h2.callees] at hg; cases hg
  · cases hg

theorem ProgOK.R_cases {f : Name} (hf : f ∈ (cntX Es Ds root K).R root) :
    (∃ d ∈ Ds, d.name = f) ∨ ((pX Es Ds).decl? f = none ∧ f ∈ Bs) ∨ (∃ s ∈ ssN Es Ds root K, skName s = f) ∨
      ∃ e ∈ Es, e.name = f := by
  rcases h.R_sub hp f hf with rfl | hf
  · obtain ⟨d, hd, h1, -⟩ := h.root_in; exact .inl ⟨d, hd, h1⟩
  · obtain ⟨d, hd, h1⟩ := h.used_iff.1 hf
    rcases h.outCalled hd f h1 with ⟨h2, -⟩ | ⟨s, hs, rfl, -⟩
    · exact (h.srcCalled hd f h2).imp id (Or.imp id .inr)
    · exact .inr (.inr (.inl ⟨s, mem_ssN.2 ⟨hs, hf⟩, rfl⟩))

/-- **The number of reached names** is at most the number of calls. -/
theorem ProgOK.R_length : ((cntX Es Ds root K).R root).length ≤ maxNames := by
  have h1 := nodup_length_le (R := root :: usedN Es Ds root K) (reachD_closed root (h.all_nodup hp)).2.1 fun f hf =>
    (h.R_sub hp f hf).elim (fun e => List.mem_cons.2 (.inl e)) (List.mem_cons_of_mem _)
  have h2 : (usedN Es Ds root K).length ≤ callsRr Ds K.rrd := by
    unfold usedN callsRr
    rw [List.length_flatMap, List.map_map]
    refine sum_map_le fun d hd => ?_
    show (refsD (oD Es Ds root K d)).length ≤ _
    rw [(refsD_perm (b := oB Es Ds root K d) rfl).length_eq]
    exact h.outLength hd
  have h3 := h.calls
  rw [List.length_cons] at h1
  show (reachD root _).length ≤ _
  omega

/-- A name of `R` without a declaration is a builtin of the source. -/
theorem ProgOK.mem_Bs (hE : Es = []) {f : Name} : f ∈ (cntX Es Ds root K).Bs root ↔
    f ∈ (cntX Es Ds root K).R root ∧ (pX Es Ds).decl? f = none ∧ f ∈ Bs := by
  unfold Cnt.Bs bsOf
  rw [List.mem_filter, Option.isNone_iff_eq_none]
  refine and_congr_right fun hR => ⟨fun hn => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · rcases h.R_cases hp hR with ⟨d, hd, rfl⟩ | h1 | ⟨s, hs, rfl⟩ | ⟨e, he, -⟩
    case inr.inr.inr => rw [hE] at he; cases he
    · have := progC_mem (h.all_nodup hp) (h.src_all hp hd)
      rw [show (oD Es Ds root K d).name = d.name from rfl, hn] at this; cases this
    · exact h1
    · obtain ⟨d, hd, h1⟩ := h.sk_all hp hs
      have := progC_mem (h.all_nodup hp) hd
      rw [h1, hn] at this; cases this
  · cases hd : (progC (cntX Es Ds root K).all).decl? f with
    | none => rfl
    | some d' =>
      obtain ⟨h3, h4⟩ := progC_some hd
      rcases h.mem_all hp h3 with ⟨d, hdm, rfl⟩ | ⟨s, -, b, h5, -⟩
      · have := pX_mem (Es := Es) h.nd hdm
        rw [show d.name = f from h4, h1] at this; cases this
      · exact absurd (h4 ▸ h5.name ▸ rtName_sk s) (h.bsRt h2)

/-- A companion of the output is a declaration of the source with parameters, in a closure of the source. -/
theorem ProgOK.mem_Cs {g : Name} (hg : g ∈ (cntX Es Ds root K).Cs root) : ∃ d ∈ Ds,
    g ∈ RCB.papNames (rrB (pS Es Ds) K.rrd d (bodyD d)) := by
  unfold Cnt.Cs csOf at hg
  rw [List.mem_eraseDups, List.mem_flatMap] at hg
  obtain ⟨d', hd', hg⟩ := hg
  rcases h.mem_all hp (List.mem_filter.1 hd').1 with ⟨d, hd, rfl⟩ | ⟨s, -, b, -, h1, h2, -⟩
  · rw [mem_closD_pap (b := oB Es Ds root K d) rfl] at hg
    exact ⟨d, hd, (h.decl d hd).outPap h.env (h.rtIn hd) (h.s1_src hd) (h.rets hd) g hg⟩
  · rw [mem_closD_pap h1] at hg
    have := pap_callees g b hg
    rw [h2.callees] at this; cases this

theorem ProgOK.pap_Cs {d : Decl .impure} (hd : d ∈ Ds) {g : Name} (hg : g ∈ RCB.papNames (oB Es Ds root K d)) :
    g ∈ (cntX Es Ds root K).Cs root := by
  unfold Cnt.Cs csOf
  rw [List.mem_eraseDups, List.mem_flatMap]
  exact ⟨_, List.mem_filter.2 ⟨h.src_all hp hd, List.contains_iff_mem.2 (h.src_R hp d hd)⟩,
    (mem_closD_pap (b := oB Es Ds root K d) rfl).2 hg⟩

/-! ## The program of the check -/

/-- The names of the check's program are distinct. -/
theorem ProgOK.progR_nodup :
    (((cntX Es Ds root K).dr ++ (cntX Es Ds root K).ss.map semDecl).map (·.name)).Nodup := by
  have := h.all_nodup hp
  rw [Cnt.all, List.map_append, h.rd_names hp] at this
  rw [List.map_append, h.ss_eq hp, List.map_map]
  exact this

theorem ProgOK.progR_src {d : Decl .impure} (hd : d ∈ Ds) :
    (progR (cntX Es Ds root K).dr (cntX Es Ds root K).ss).decl? d.name = some (oD Es Ds root K d) :=
  progC_mem (h.progR_nodup hp) (d := oD Es Ds root K d) (List.mem_append_left _ (by rw [h.dr_eq hp]; exact List.mem_map.2 ⟨d, hd, rfl⟩))

theorem ProgOK.progR_sk {s : Sk} (hs : s ∈ ssN Es Ds root K) :
    (progR (cntX Es Ds root K).dr (cntX Es Ds root K).ss).decl? (skName s) = some (semDecl s) :=
  progC_mem (h.progR_nodup hp) (d := semDecl s)
    (List.mem_append_right _ (List.mem_map.2 ⟨s, by rw [h.ss_eq hp]; exact hs, rfl⟩))

theorem ProgOK.progR_none {f : Name} (hf : (pX Es Ds).decl? f = none) (hr : ¬ RtName f) :
    (progR (cntX Es Ds root K).dr (cntX Es Ds root K).ss).decl? f = none := by
  cases hd : (progR (cntX Es Ds root K).dr (cntX Es Ds root K).ss).decl? f with
  | none => rfl
  | some d' =>
    rcases progR_decl hd with ⟨h1, h2⟩ | ⟨s, -, -, rfl⟩
    · rw [h.dr_eq hp] at h1
      obtain ⟨d, hdm, rfl⟩ := List.mem_map.1 h1
      have := pX_mem (Es := Es) h.nd hdm
      rw [show d.name = f from h2, hf] at this; cases this
    · exact absurd (rtName_sk s) hr

omit hp in
theorem ProgOK.find_sk {s : Sk} (hs : s ∈ ssN Es Ds root K) :
    (ssN Es Ds root K).find? (fun s' => skName s' == skName s) = some s := by
  cases hf : (ssN Es Ds root K).find? (fun s' => skName s' == skName s) with
  | none => have := List.find?_eq_none.1 hf s hs; simp at this
  | some s' =>
    have h1 := List.find?_some hf
    rw [sk_name_inj (mem_ssN.1 (List.mem_of_find?_eq_some hf)).1 (mem_ssN.1 hs).1 (beq_iff_eq.1 h1)]

theorem ProgOK.spR_sk {s : Sk} (hs : s ∈ ssN Es Ds root K) :
    spR (cntX Es Ds root K).ss (skName s) = spN K.rrd true (skName s) := by
  unfold spR
  rw [h.ss_eq hp, h.find_sk hs]
  have hk := sks_ok s (mem_ssN.1 hs).1
  cases s with
  | reset n M =>
    by_cases hM : M = 0
    · subst hM; rfl
    · simp only [skName, hM, ite_false]; rfl
  | reuse t n => simp only [skName, spN_reuse, show K.rrd.d = false from hk]; rfl
  | reuseD t n => simp only [skName, spN_reuse, show K.rrd.d = true from hk]; rfl

omit h hp in
theorem spR_not {ss : List Sk} {f : Name} (hr : ¬ RtName f) : spR ss f = none := by
  unfold spR
  rw [List.find?_eq_none.2 fun s _ => by
    simp only [beq_iff_eq]; exact fun e => hr (e ▸ rtName_sk s)]

omit h hp in
theorem semDecl_sig {P : IProg} {s : Sk} (hd : P.decl? (skName s) = some (semDecl s)) :
    SigT P (skName s) (semDecl s) (List.replicate (skArity s) .obj) .obj := by
  refine ⟨hd, ⟨_, rfl⟩, ?_, rfl⟩
  have := mapM_objs (l := (semDecl s).params.toList) fun p hp => by
    simp only [semDecl, List.toList_toArray, List.mem_map] at hp
    obtain ⟨_, -, rfl⟩ := hp; rfl
  rw [this, Array.length_toList, semDecl_size]

omit hp in
/-- The signature of a function of reset or reuse in the program with all of them. -/
theorem ProgOK.plus_sk {s : Sk} (hs : s ∈ sks Es Ds root K) : ∃ fd,
    SigT (plusRt (s1 Es Ds root K.rrd)) (skName s) fd (List.replicate (skArity s) .obj) .obj := by
  rcases mem_sks.1 hs with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · have h1 := shD_sig (P := plusRt (s1 Es Ds root K.rrd)) (plusRt_some (h.s1_rt hq))
    rw [shSk_name]
    have : skArity (shSk K.rrd q) = shAr q := by
      obtain ⟨n, _ | t⟩ := q
      · rfl
      · unfold shSk; cases K.rrd.d <;> rfl
    rw [this]; exact ⟨_, h1⟩
  · rw [skName_mask (h.mask_ne q hq)]
    exact ⟨_, sigT_rrDecl (k := 1) (plusRt_none (h.env.noM q.1 q.2))⟩

omit hp in
theorem ProgOK.flS_true {f : Name} (hf : ∀ i, (sg Es Ds root K.rrd).owned f i = true) {d1 : Decl .impure}
    (hd : (s1 Es Ds root K.rrd).decl? f = some d1) (hpar : ∀ p ∈ d1.params.toList, rtyOf p.type = .ok .obj) :
    flS (s1 Es Ds root K.rrd) (sg Es Ds root K.rrd) f = List.replicate d1.params.size true := by
  unfold flS RCB.paramFlagsB
  rw [hd]
  refine List.eq_replicate_iff.2 ⟨by simp, fun b hb => ?_⟩
  obtain ⟨⟨p, i⟩, h1, rfl⟩ := List.mem_map.1 hb
  have : RCB.isObjParam p = true := by unfold RCB.isObjParam; rw [hpar p (mem_of_zipIdx h1)]
  simp only [this, hf i, Bool.and_self]

/-- What the program `Q` of a check declares: the output, the functions of reset and reuse and those of `Es` with their
    signatures, and `Bs'` has the builtins that the output calls. -/
structure QOK (Es : List MemCall) (Ds : List (Decl .impure)) (root : Name) (Bs : List Name) (K : Kd) (Q : IProg)
    (Bs' : List Name) : Prop where
  src : ∀ d ∈ Ds, Q.decl? d.name = some (oD Es Ds root K d)
  sk : ∀ s ∈ ssN Es Ds root K, ∃ fd, SigT Q (skName s) fd (List.replicate (skArity s) .obj) .obj
  ex : ∀ e ∈ Es, ∃ fd, SigT Q e.name fd (List.replicate e.ps.length .obj) .obj
  none : ∀ f, (pX Es Ds).decl? f = none → ¬ RtName f → Q.decl? f = none
  bs : ∀ f ∈ usedN Es Ds root K, (pX Es Ds).decl? f = Option.none → f ∈ Bs → f ∈ Bs'

omit hp in
/-- The signature of a function of `Es` for the typing rules. -/
theorem ProgOK.plus_ex {e : MemCall} (he : e ∈ Es) :
    SigT (plusRt (s1 Es Ds root K.rrd)) e.name (stD (exDecl e)) (List.replicate e.ps.length .obj) .obj := by
  refine ⟨plusRt_some (h.s1_ex he), stD_val _, ?_, by rw [stD_type]; rfl⟩
  have := mapM_objs (stEx_par e)
  rw [this, Array.length_toList, stD_params, exDecl_size]

/-- **The check's program agrees with that of the theorem on one declaration** at the called names. -/
theorem ProgOK.callEq {Q : IProg} {Bs' : List Name} (q : QOK Es Ds root Bs K Q Bs') {d : Decl .impure} (hd : d ∈ Ds) :
    ∀ f ∈ RCB.callees (oB Es Ds root K d), CallEq (plusRt (s1 Es Ds root K.rrd)) Q (spN K.rrd true)
      (spR (cntX Es Ds root K).ss) (flS (s1 Es Ds root K.rrd) (sg Es Ds root K.rrd)) (cntX Es Ds root K).F Bs Bs' f := by
  intro f hf
  have hu : f ∈ usedN Es Ds root K := h.used_iff.2 ⟨d, hd, hf⟩
  rcases h.outCalled hd f hf with ⟨h1, hr⟩ | ⟨s, hs, rfl, -⟩
  · have hsp : spR (cntX Es Ds root K).ss f = spN K.rrd true f := by rw [spR_not hr, spN_none hr]
    rcases h.srcCalled hd f h1 with ⟨d', hd', rfl⟩ | ⟨h2, h3⟩ | ⟨e, he, rfl⟩
    case inr.inr =>
      have hP := h.plus_ex he
      obtain ⟨fd, hQ⟩ := q.ex e he
      refine ⟨hsp, ?_, by rw [hP.1, hQ.1]; rfl, fun _ _ => ?_, fun h4 => by rw [hP.1] at h4; cases h4⟩
      · rw [sigO_complete hQ fun t ht => List.eq_of_mem_replicate ht,
          sigO_complete hP fun t ht => List.eq_of_mem_replicate ht]
      · rw [h.F_ex hp he, flS_st, flS_ext h.ex he (h.p1_ex he)]
    · have hP := plusRt_some (h.s1_src hd')
      have hQ := q.src d' hd'
      have hpar := (h.decl d' hd').par
      have hres := (h.decl d' hd').res
      refine ⟨hsp, ?_, by rw [hP, hQ]; rfl, fun _ _ => h.F_src hp hd', fun h4 => by rw [hP] at h4; cases h4⟩
      rw [sigO_complete (fd := oD Es Ds root K d') ⟨hQ, ⟨_, rfl⟩, mapM_objs hpar, hres⟩
          (fun t ht => List.eq_of_mem_replicate ht),
        sigO_complete (fd := rrDc (pS Es Ds) K.rrd d' (bodyD d')) ⟨hP, ⟨_, rfl⟩, mapM_objs hpar, hres⟩
          (fun t ht => List.eq_of_mem_replicate ht)]
      rfl
    · have hP : (plusRt (s1 Es Ds root K.rrd)).decl? f = none := by
        rw [plusRt_none (h.env.none f (stP_none.2 h2) hr), rtDecl_none hr]
      have hQ := q.none f h2 hr
      refine ⟨hsp, by unfold sigO; rw [hP, hQ], by rw [hP, hQ], fun _ h4 => (by rw [hP] at h4; cases h4),
        fun _ h4 => q.bs f hu h2 h4⟩
  · have hs' : s ∈ ssN Es Ds root K := mem_ssN.2 ⟨hs, hu⟩
    obtain ⟨fd, hP⟩ := h.plus_sk hs
    obtain ⟨fd', hQ⟩ := q.sk s hs'
    refine ⟨h.spR_sk hp hs', ?_, by rw [hP.1, hQ.1]; rfl, fun h4 _ => ?_, fun h4 => by rw [hP.1] at h4; cases h4⟩
    · rw [sigO_complete hQ fun t ht => List.eq_of_mem_replicate ht,
        sigO_complete hP fun t ht => List.eq_of_mem_replicate ht]
    · have hk := sks_ok s hs
      cases s with
      | reset n M =>
        by_cases hM : M = 0
        · subst hM; cases h4
        · simp only [skName, hM, ite_false] at h4; cases h4
      | reuse t n => simp only [skName, spN_reuse, show K.rrd.d = false from hk] at h4; cases h4
      | reuseD t n =>
        have hr : RtName (RCB.reuseName t n) := .inr (.inl ⟨t, n, rfl⟩)
        show (cntX Es Ds root K).F (RCB.reuseName t n) = flS _ _ (RCB.reuseName t n)
        rw [h.F_reuseD hp hs']
        rcases mem_sks.1 hs with ⟨q, hq, h5⟩ | ⟨q, -, h5⟩
        · have h6 : RCB.reuseName t n = shNm q := by rw [← shSk_name (rrd := K.rrd) q, ← h5]; rfl
          rw [h.flS_true (h.env.rtOwn _ hr) (h6 ▸ h.s1_rt hq) (shD_par q)]
          have h7 := (sigSk_sh (K := K) q (.code (.return ⟨.anonymous⟩))).size
          rw [← h5] at h7
          rw [show (shD K.rrd q).params.size = n + 1 from h7]
        · cases h5

/-! ## The conjuncts of the check -/

/-- **The ownership check of a declaration** of the output, in every program `Q` that declares the called names. -/
theorem ProgOK.declG {Q : IProg} {Cs' Bs' : List Name} (q : QOK Es Ds root Bs K Q Bs') {d : Decl .impure} (hd : d ∈ Ds)
    (hC : ∀ f ∈ RCB.papNames (oB Es Ds root K d), f ∈ Cs') :
    (((((((∀ t ∈ List.replicate d.params.toList.length RTy.obj, t = .obj) ∧ isObjTy d.type = true) ∧
        nodupB (declParams d) = true) ∧ hasSelfTail d.name (oB Es Ds root K d) = false) ∧
      ((cntX Es Ds root K).F d.name).length = d.params.size) ∧
      ∀ y ∈ (cntX Es Ds root K).Yv d.name, (declParams d).contains y = false ∨
        (selF ((cntX Es Ds root K).F d.name) (declParams d)).contains y = true) ∧
      spR (cntX Es Ds root K).ss d.name = none) ∧
      ownB Q (cntX Es Ds root K).F Cs' Bs' (spR (cntX Es Ds root K).ss) ((cntX Es Ds root K).Yv d.name) []
        (tParams [] (declParams d)) (selT ((cntX Es Ds root K).F d.name) (declParams d)) [] [] [] 0 0
        (oB Es Ds root K d) = true := by
  have hD := h.decl d hd
  have hE := h.env
  have hout := ownB_decl_out (mk := mkK K) (F' := (cntX Es Ds root K).F) (Cs' := Cs') hE hD
    (h.rtIn hd) (h.s1_src hd) (h.rets hd) (h.callEq hp q hd) fun f hf _ => hC f hf
  have hfl : flS (s1 Es Ds root K.rrd) (sg Es Ds root K.rrd) d.name =
      d.params.toList.zipIdx.map fun (p, i) => RCB.isObjParam p && (sg Es Ds root K.rrd).owned d.name i := by
    unfold flS RCB.paramFlagsB; rw [h.s1_src hd]; rfl
  rw [h.F_src hp hd, h.Yv_src hp hd]
  refine ⟨⟨⟨⟨⟨⟨⟨fun t ht => List.eq_of_mem_replicate ht, isObjTy_complete hD.res⟩, nodupB_complete hD.pnd⟩,
    hasSelfTail_markTail _ _⟩, by rw [hfl]; simp⟩, fun y hy => ?_⟩, spR_not fun hr => h.src_ne hd hr rfl⟩, hout⟩
  by_cases hyp : y ∈ declParams d
  · refine .inr (List.contains_iff_mem.2 ?_)
    obtain ⟨p, i, h1, h2, rfl⟩ := mem_bpD.1 (hD.yfacts.par y hy hyp)
    rw [hfl]
    exact mem_selF_zipIdx _ _ i p h1 (by simp [h2])
  · exact .inl (by simpa using hyp)

/-- The program of the check `rcFragR`. -/
theorem ProgOK.qR (hE : Es = []) : QOK Es Ds root Bs K (progR (cntX Es Ds root K).dr (cntX Es Ds root K).ss)
    ((cntX Es Ds root K).Bs root) where
  src _ hd := h.progR_src hp hd
  sk _ hs := ⟨_, semDecl_sig (h.progR_sk hp hs)⟩
  ex e he := by rw [hE] at he; cases he
  none _ hf hr := h.progR_none hp hf hr
  bs f hu h2 h4 := (h.mem_Bs hp hE).2 ⟨h.used_R hp hu, h2, h4⟩

/-- **The ownership check of a declaration** in the counted program. -/
theorem ProgOK.declR (hE : Es = []) {d : Decl .impure} (hd : d ∈ Ds) :
    Live.Reu.declR (cntX Es Ds root K).dr (cntX Es Ds root K).ss (cntX Es Ds root K).F (cntX Es Ds root K).Yv
      ((cntX Es Ds root K).Cs root) ((cntX Es Ds root K).Bs root) (oD Es Ds root K d) = true := by
  have hout := h.declG hp (h.qR hp hE) hd (Cs' := (cntX Es Ds root K).Cs root) fun f hf => h.pap_Cs hp hd hf
  have htys := mapM_objs (h.decl d hd).par
  unfold Live.Reu.declR
  have e1 : (oD Es Ds root K d).value = .code (oB Es Ds root K d) := rfl
  have e2 : (oD Es Ds root K d).params = d.params := rfl
  have e3 : declParams (oD Es Ds root K d) = declParams d := rfl
  have e4 : (oD Es Ds root K d).name = d.name := rfl
  have e5 : (oD Es Ds root K d).type = d.type := rfl
  rw [e1, e2, htys, e3, e4, e5]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true]
  exact hout

omit hp in
theorem ProgOK.skB {s : Sk} (hs : s ∈ ssN Es Ds root K) : Gate.skB s := by
  obtain ⟨h1, h2⟩ := mem_ssN.1 hs
  obtain ⟨d, hd, h3⟩ := h.used_iff.1 h2
  rcases h.outCalled hd _ h3 with ⟨-, h4⟩ | ⟨s', hs', e, h4⟩
  · exact absurd (rtName_sk s) h4
  · rw [sk_name_inj h1 hs' e]; exact h4

/-- The names of the functions of reset and reuse are free. -/
theorem ProgOK.semOK {s : Sk} (hs : s ∈ ssN Es Ds root K) :
    Live.Reu.semOK (cntX Es Ds root K).dr (cntX Es Ds root K).ss s = true := by
  unfold Live.Reu.semOK
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne]
  rw [h.ss_eq hp, h.dr_eq hp]
  have hsem : ∀ s' : Sk, semName s' = semName s → skName s' = skName s := fun s' e => (Name.str.inj e).1
  refine ⟨⟨⟨⟨fun d' hd' => ?_, fun s' _ e => ?_⟩, h.find_sk hs⟩, ?_⟩, fun hm => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    refine ⟨h.src_ne hd (rtName_sk s), fun e => ?_⟩
    have h1 := h.rt d hd
    rw [show d.name = semName s from e, rtSym_sem] at h1; cases h1
  · cases s' with
    | reset n M => by_cases hM : M = 0 <;> simp [semName, skName, hM, RCB.resetName, RCB.resetMName] at e
    | reuse t n | reuseD t n => simp [semName, skName, RCB.reuseName] at e
  · cases hf : (ssN Es Ds root K).find? (fun s' => semName s' == semName s) with
    | none => have := List.find?_eq_none.1 hf s hs; simp at this
    | some s' =>
      have h1 := List.find?_some hf
      rw [sk_name_inj (mem_ssN.1 (List.mem_of_find?_eq_some hf)).1 (mem_ssN.1 hs).1 (hsem s' (beq_iff_eq.1 h1))]
  · have := prim_rt hm
    rw [rtSym_sem] at this; cases this

theorem ProgOK.skOK {s : Sk} (hs : s ∈ ssN Es Ds root K) : Live.Reu.skOK (cntX Es Ds root K).F s = true := by
  have hb := h.skB hs
  cases s with
  | reset n M => exact decide_eq_true hb
  | reuse t n =>
    unfold Live.Reu.skOK
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hb.1, hb.2.2⟩, hb.2.1⟩
  | reuseD t n =>
    unfold Live.Reu.skOK
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hb.1, hb.2.2⟩, hb.2.1⟩, h.F_reuseD hp hs⟩

theorem ProgOK.arR_src {d : Decl .impure} (hd : d ∈ Ds) :
    arR (cntX Es Ds root K).dr (cntX Es Ds root K).ss d.name = d.params.size := by
  simp only [arR, IProg.arity?, h.progR_src hp hd]
  rfl

/-- A function in a closure owns its parameters. -/
theorem ProgOK.F_clo {d d' : Decl .impure} (hd : d ∈ Ds) (hd' : d' ∈ Ds)
    (hg : d'.name ∈ RCB.papNames (rrB (pS Es Ds) K.rrd d (bodyD d))) :
    (cntX Es Ds root K).F d'.name = List.replicate d'.params.size true := by
  rw [h.F_src hp hd']
  suffices hk : d'.name ∈ keepN (p1 Es Ds root K.rrd) (rts Es Ds root K.rrd) from
    h.flS_true (d1 := rrDc (pS Es Ds) K.rrd d' (bodyD d')) (fun i => infer_keepX (h.exD d' hd') (.inl hk) i) (h.s1_src hd')
      (h.decl d' hd').par
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨d.name, h.reach1.1 d hd, ?_⟩)
  have : RCB.bodyOf (p1 Es Ds root K.rrd) d.name =
      some (rrDc (pS Es Ds) K.rrd d (bodyD d), rrB (pS Es Ds) K.rrd d (bodyD d)) := by
    unfold RCB.bodyOf; rw [h.p1_src hd]; rfl
  rw [this]; exact hg

/-- **The companions** have parameters, all owned. -/
theorem ProgOK.cloOK (har : ∀ d ∈ Ds, d.name ∈ cloN Ds → d.params.size < 8190) :
    ∀ g ∈ (cntX Es Ds root K).Cs root, g ∈ (cntX Es Ds root K).dr.map (·.name) ∧
      0 < arR (cntX Es Ds root K).dr (cntX Es Ds root K).ss g ∧ arR (cntX Es Ds root K).dr (cntX Es Ds root K).ss g < 8190 ∧
      (cntX Es Ds root K).F g = List.replicate (arR (cntX Es Ds root K).dr (cntX Es Ds root K).ss g) true := by
  intro g hg
  obtain ⟨d, hd, hg⟩ := h.mem_Cs hp hg
  obtain ⟨d', hd', rfl, h1, h2⟩ := h.papSrc hd g hg
  rw [h.arR_src hp hd', h.F_clo hp hd hd' hg, dr_names hp h]
  exact ⟨List.mem_map.2 ⟨d', hd', rfl⟩, h1, har d' hd' h2, rfl⟩

/-! ## The symbols -/

variable (hy : SymOK Ds Bs)
include hy

/-- **The symbols of the counted program** are distinct, and none is one of the runtime. -/
theorem ProgOK.symbols (hE : Es = []) : (namesR (cntX Es Ds root K).dr (cntX Es Ds root K).ss ((cntX Es Ds root K).Cs root)
      ((cntX Es Ds root K).Bs root)).Nodup ∧
    (∀ s ∈ namesR (cntX Es Ds root K).dr (cntX Es Ds root K).ss ((cntX Es Ds root K).Cs root) ((cntX Es Ds root K).Bs root),
      s = "pg_apply_1" ∨ s ∉ fixSyms) ∧
    (∀ s ∈ namesR (cntX Es Ds root K).dr [] ((cntX Es Ds root K).Cs root) ((cntX Es Ds root K).Bs root), rtSym s = false) := by
  have hdr : (cntX Es Ds root K).dr.map (fun d => sy d.name) = (Ds.map (·.name)).map sy := by
    rw [h.dr_eq hp, List.map_map, List.map_map]; rfl
  have hCs : ∀ g ∈ (cntX Es Ds root K).Cs root, g ∈ Ds.map (·.name) ∧ g ∈ cloN Ds := fun g hg => by
    obtain ⟨d, hd, hg⟩ := h.mem_Cs hp hg
    obtain ⟨d', hd', rfl, -, h2⟩ := h.papSrc hd g hg
    exact ⟨List.mem_map.2 ⟨d', hd', rfl⟩, h2⟩
  have hDs : ∀ f ∈ Ds.map (·.name), f ∈ Ds.map (·.name) ++ Bs := fun f hf => List.mem_append_left _ hf
  have hBs : ∀ f ∈ (cntX Es Ds root K).Bs root, f ∈ Ds.map (·.name) ++ Bs ∧ f ∈ Bs ∧ f ∉ Ds.map (·.name) := fun f hf => by
    obtain ⟨-, h1, h2⟩ := (h.mem_Bs hp hE).1 hf
    refine ⟨List.mem_append_right _ h2, h2, fun h3 => ?_⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h3
    rw [pX_mem (Es := Es) h.nd hd] at h1; cases h1
  have rDs : ∀ f ∈ Ds.map (·.name), rtSym (sy f) = false := fun f hf => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hf; exact h.rt d hd
  have rCs : ∀ g ∈ (cntX Es Ds root K).Cs root, rtSym (sy g ++ "._clo") = false := fun g hg => by
    cases hr : rtSym (sy g ++ "._clo") with
    | false => rfl
    | true => have := rtSym_clo hr; rw [rDs g (hCs g hg).1] at this; cases this
  have rBs : ∀ f ∈ (cntX Es Ds root K).Bs root, rtSym (sy f) = false := fun f hf => prim_rt (h.prim f (hBs f hf).2.1)
  have rAp : rtSym "pg_apply_1" = false := by decide
  have rSs : ∀ s : Sk, rtSym (sy (skName s)) = true := fun s => rtSym_rt (rtName_sk s)
  have aFix : "pg_apply_1" ∈ fixSyms := List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
  have nBs : ((cntX Es Ds root K).Bs root).Nodup := (reachD_closed root (h.all_nodup hp)).2.1.filter _
  have nCs : ((cntX Es Ds root K).Cs root).Nodup := nodup_dups _
  have ne_of : ∀ {a b : String}, rtSym a = false → rtSym b = true → a ≠ b := fun h1 h2 e => by
    rw [e, h2] at h1; cases h1
  have k1 : ∀ s ∈ namesR (cntX Es Ds root K).dr [] ((cntX Es Ds root K).Cs root) ((cntX Es Ds root K).Bs root),
      rtSym s = false := by
    intro s hs
    unfold namesR at hs
    rw [List.map_nil, List.append_nil] at hs
    rcases List.mem_append.1 hs with hs | hs
    · rw [hdr] at hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs; exact rDs f hf
    · rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hs; exact rCs g hg
      · rcases List.mem_cons.1 hs with rfl | hs
        · exact rAp
        · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs; exact rBs f hf
  refine ⟨?_, fun s hs => ?_, k1⟩
  · unfold namesR
    refine List.nodup_append.2 ⟨by rw [hdr]; exact nodup_map_on h.nd fun a ha b hb => hy.inj a (hDs a ha) b (hDs b hb),
      List.nodup_append.2 ⟨nodup_map_on nCs fun a ha b hb e => ?_, List.nodup_cons.2 ⟨fun hm => ?_,
        List.nodup_append.2 ⟨nodup_map_on nBs fun a ha b hb => hy.inj a (hBs a ha).1 b (hBs b hb).1, ?_,
          fun a ha b hb => ?_⟩⟩, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩
    · refine hy.inj a (hDs a (hCs a ha).1) b (hDs b (hCs b hb).1) ?_
      have := congrArg String.toList e
      rw [String.toList_append, String.toList_append] at this
      exact String.toList_inj.1 (List.append_cancel_right this)
    · rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨f, hf, e⟩ := List.mem_map.1 hm
        exact hy.fix f (hBs f hf).1 (by rw [show sy f = "pg_apply_1" from e]; exact aFix)
      · obtain ⟨s, -, e⟩ := List.mem_map.1 hm
        exact ne_of rAp (rSs s) e.symm
    · rw [h.ss_eq hp]
      exact nodup_map_on (h.sks_nodup.filter _) fun a ha b hb e =>
        sk_inj (sks_ok a (mem_ssN.1 ha).1) (sks_ok b (mem_ssN.1 hb).1) e
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hb
      exact ne_of (rBs f hf) (rSs s)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha
      rcases List.mem_cons.1 hb with rfl | hb
      · exact fun e => clo_fix _ (e ▸ aFix)
      · rcases List.mem_append.1 hb with hb | hb
        · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hb
          exact hy.clo g (hCs g hg).2 f (hBs f hf).1
        · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hb
          exact ne_of (rCs g hg) (rSs s)
    · rw [hdr] at ha
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hb
        exact fun e => hy.clo g (hCs g hg).2 f (hDs f hf) e.symm
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact fun e => hy.fix f (hDs f hf) (e ▸ aFix)
        · rcases List.mem_append.1 hb with hb | hb
          · obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hb
            exact fun e => (hBs f' hf').2.2 (hy.inj f (hDs f hf) f' (hBs f' hf').1 e ▸ hf)
          · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hb
            exact ne_of (rDs f hf) (rSs s)
  · unfold namesR at hs
    rcases List.mem_append.1 hs with hs | hs
    · rw [hdr] at hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs; exact .inr (hy.fix f (hDs f hf))
    · rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hs; exact .inr (clo_fix _)
      · rcases List.mem_cons.1 hs with rfl | hs
        · exact .inl rfl
        · rcases List.mem_append.1 hs with hs | hs
          · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs; exact .inr (hy.fix f (hBs f hf).1)
          · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hs; exact .inr (rtSym_fix (rSs s))

omit h hp hy in
theorem apply_free : "pg_apply_1" ∉ rcNames ∧ "pg_apply_1" ∉ rtNames ∧ "pg_apply_1" ∉ auxNamesB := by
  decide +kernel

/-- **The check accepts the output of the passes** on every program of the class without functions of the emitter. -/
theorem infer_accepts (hE : Es = []) (har : ∀ d ∈ Ds, d.name ∈ cloN Ds → d.params.size < 8190) :
    cntGate root (cntX Es Ds root K) = true := by
  obtain ⟨s1, s2, s3⟩ := h.symbols hp hy hE
  have hfix : ∀ s ∈ namesR (cntX Es Ds root K).dr (cntX Es Ds root K).ss ((cntX Es Ds root K).Cs root)
      ((cntX Es Ds root K).Bs root), s ∉ rcNames ∧ s ∉ rtNames ∧ s ∉ auxNamesB := fun s hs => by
    rcases s2 s hs with rfl | h1
    · exact apply_free
    · exact ⟨fun h2 => h1 (List.mem_append_left _ h2), fun h2 => h1 (List.mem_append_right _ (List.mem_append_left _ h2)),
        fun h2 => h1 (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ h2)))⟩
  obtain ⟨d0, hd0, hr0, ha0⟩ := h.root_in
  have hfrag : rcFragR (cntX Es Ds root K).dr (cntX Es Ds root K).ss (cntX Es Ds root K).F (cntX Es Ds root K).Yv
      ((cntX Es Ds root K).Cs root) ((cntX Es Ds root K).Bs root) = true := by
    unfold rcFragR
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨fun d' hd' => ?_, fun s hs => ?_⟩, fun g hg => ?_⟩, fun f hf => ?_⟩, nodupS_complete s1⟩,
      fun s hs => ⟨(hfix s hs).1, (hfix s hs).2.1⟩⟩
    · rw [h.dr_eq hp] at hd'
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
      rw [show (oD Es Ds root K d).name = d.name from rfl, h.progR_src hp hd]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨rfl, h.declR hp hE hd⟩
    · rw [h.ss_eq hp] at hs
      exact ⟨h.semOK hp hs, h.skOK hp hs⟩
    · obtain ⟨h1, h2, h3, h4⟩ := h.cloOK hp har g hg
      exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · exact h.prim f ((h.mem_Bs hp hE).1 hf).2.2
  unfold cntGate
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.contains_iff_mem]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨closedB_reachD root (h.all_nodup hp), h.R_length hp⟩, fun d' hd' => ?_⟩, fun d' hd' => ?_⟩, hfrag⟩,
    ?_⟩, ?_⟩, fun s hs => (hfix s hs).2.2⟩, fun f hf => ?_⟩, ?_⟩, ?_⟩, fun s hs => ?_⟩, fun s hs hm => ?_⟩, ?_⟩
  · unfold codeOK
    rcases h.mem_all hp hd' with ⟨d, hd, rfl⟩ | ⟨s, -, b, -, h1, h2, h3⟩
    · rw [show (oD Es Ds root K d).value = .code (oB Es Ds root K d) from rfl]
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨(h.decl d hd).outDist h.env (h.rtIn hd) (h.s1_src hd) (h.rets hd) (h.dist d hd),
        hasSelfTail_markTail _ _⟩
    · rw [h1]
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨h2.distC, h3⟩
  · rcases h.mem_all hp hd' with ⟨d, hd, rfl⟩ | ⟨s, hs, b, h1, -⟩
    · exact h.src_R hp d hd
    · rw [h1.name]; exact h.used_R hp (mem_ssN.1 hs).2
  · rw [dr_names hp h]; exact List.mem_map.2 ⟨d0, hd0, hr0⟩
  · have := h.arR_src hp hd0
    rw [hr0] at this; rw [this]; exact ha0
  · obtain ⟨h1, h2, h3⟩ := (h.mem_Bs hp hE).1 hf
    rw [h.no_eq hp, List.mem_eraseDups, List.mem_filter]
    have hr := h.bsRt h3
    refine ⟨(h.R_sub hp f h1).resolve_left fun e => ?_, by rw [h.p4_none h2 hr]; rfl⟩
    rw [e, ← hr0, pX_mem (Es := Es) h.nd hd0] at h2; cases h2
  · rw [h.rd_eq hp, h.ss_eq hp]
    refine all2_filterMap fun s hs => ?_
    obtain ⟨d, b, h1, h2, -⟩ := h.p4_sk (mem_ssN.1 hs).1
    refine ⟨d, h1, ?_⟩
    unfold rdOK
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨⟨h2.name, h2.size⟩, fun p hp => isObjTy_complete (h2.par p hp)⟩, isObjTy_complete h2.res⟩
  · rw [cntX_eq hp]
    exact List.all_eq_true.2 fun q hq => by simpa using h.mask_ne q hq
  · rw [h.ss_eq hp] at hs; rw [h.sk_eq hp]; exact (mem_ssN.1 hs).1
  · have := s3 _ hm
    rw [rtSym_rt (rtName_sk s)] at this; cases this
  · rw [h.sk_eq hp]
    exact nodupS_complete (nodup_map_on h.sks_nodup fun a ha b hb e => sk_inj (sks_ok a ha) (sks_ok b hb) e)

end

end PureVeir.Proof.RcMain.Gate
