module

public import PureVeir.Proof.RcBlink.EmitB
public import PureVeir.Proof.InlineDec.DecFast
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all Lean.Compiler.LCNF.Basic
import all Init.Data.Repr

/-!
# The functions of the module of `compileProgRCB` are those of the knot

`emit_linkBR`: the emitter-link `emit_linkR` for the pass with borrowed parameters; the argument is the
same: the worklist compiles exactly the reached names, and each function is that of the table.
`emit_linkB`: from the gate `rcCheckBB` and one successful run of `emitRCB0`.
-/

@[expose] public section

namespace PureVeir.Proof.RcBlink

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof.RcMain
open PureVeir.Proof.RcMain.Live.Bor PureVeir.Proof.Ren

variable {e : FVarId} {root : Name} {ds : List (Decl .impure)} {R : List Name} {S : RCB.Sig}
  {projB : Bool}

theorem inj_of_nodup_map {α β : Type} {g : α → β} : ∀ {l : List α}, (l.map g).Nodup → ∀ {a b : α},
    a ∈ l → b ∈ l → g a = g b → a = b
  | [], _, _, _, h, _, _ => by cases h
  | x :: l, hn, a, b, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with ea | ha'
    · rcases List.mem_cons.1 hb with eb | hb'
      · rw [ea, eb]
      · exact absurd (List.mem_map.2 ⟨b, hb', by rw [← hab, ea]⟩) hn.1
    · rcases List.mem_cons.1 hb with eb | hb'
      · exact absurd (List.mem_map.2 ⟨a, ha', by rw [hab, eb]⟩) hn.1
      · exact inj_of_nodup_map hn.2 ha' hb' hab

theorem compCB_of_run {P : IProg} {d : Decl .impure} {ms ms' : ModState} {fn : MFunc}
    {b : Code .impure} (hv : (RCB.rcDeclB P S d true projB).value = .code b)
    (hs : hasSelfTail (RCB.rcDeclB P S d true projB).name b = false) (hd : distC b = true)
    (h : Compiler.compileDecl (RCB.rcProgB P S true projB) ms (RCB.rcDeclB P S d true projB) false =
      .ok (fn, ms')) : compCB P S projB d = some fn := by
  obtain ⟨l, -, -, h3⟩ := compileDecl_eff hv hs hd h
  unfold compCB
  rw [h3 {}]

/-- The names that the module has besides those of the table. -/
def auxNamesB : List String := "pg_free_big" :: auxNames

/-- **The functions before `inlineDec`.** `fs` are the functions of `compileProg`, `F` those of the
    module before the last step. -/
structure LinkPre (e : FVarId) (ds : List (Decl .impure)) (R : List Name) (S : RCB.Sig) (projB : Bool)
    (F : List MFunc) : Prop where
  comp : compBB (dsOf e R ds) S projB = true
  link : ∀ q ∈ tableB (dsOf e R ds) S projB (csOf R ds) (bsOf R ds),
    F.find? (fun fn => sym fn.name == q.1) = some q.2

theorem emit_linkBR (G : Gate e root ds R)
    (hown : ownProgB (dsOf e R ds) S projB (csOf R ds) (bsOf R ds) = true)
    (hbig : ∀ s ∈ namesC (dsOf e R ds) (csOf R ds) (bsOf R ds), s ≠ "pg_free_big")
    (hR : ∀ M : Name → Prop, M root → (∀ f, M f → ∀ g ∈ refsN ds f, M g) → ∀ f ∈ R, M f)
    {ap : MFunc} {fs aux : List MFunc} (hapn : ap.name = "pg_apply_1")
    {cs : List Name} (hrun : RunC (progEB e R ds S projB) [root] (· ∈ R) ap fs cs)
    (haux : ∀ fn ∈ aux, fn.name ∈ auxNamesB) :
    LinkPre e ds R S projB ((fs.map fun f => if f.name == "pg_apply_1" then applyRCLit else f) ++ aux) ∧
      ∀ g, g ∈ cs ↔ g ∈ csOf R ds := by
  obtain ⟨ms, don, fs1, i, W, hend, r1, r2, r3, r4, rfl⟩ := hrun
  generalize hC : (fs.map fun f => if f.name == "pg_apply_1" then applyRCLit else f) ++ aux = F
  have hC := hC.symm
  have hfr := G.frag
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfr
  obtain ⟨⟨⟨⟨-, hCs⟩, hBs⟩, hnd⟩, -⟩ := hfr
  have hnd := nodupS_sound hnd
  -- all names are done
  have hsz : ms.refs.size ≤ i := by
    rcases hend with h | rfl
    · exact h
    · have := nodup_length_le (l := ms.refs.toList) (R := R) W.nodup fun f hf => W.inS f (by simpa using hf)
      have h2 := G.size
      simp only [Array.length_toList] at this
      omega
  have hdon : ∀ f ∈ ms.refs, f ∈ don := fun f hf => by
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.1 hf
    exact W.done j hj (by omega)
  have hsome : ∀ {f d₀ b₀ b₁}, At e ds R f d₀ b₀ b₁ → (progEB e R ds S projB).decl? f =
      some (RCB.rcDeclB (progC (dsOf e R ds)) S (subD e d₀) true projB) := fun A => by
    rw [progEB_decl, A.decl]; rfl
  have hRr : ∀ f ∈ R, f ∈ ms.refs := by
    refine hR (· ∈ ms.refs) (W.roots _ (by simp)) fun f hf g hg => ?_
    have hfR := W.inS f hf
    cases hd : (progC (keep R ds)).decl? f with
    | none =>
      unfold refsN at hg
      rw [← keep_decl hfR, hd] at hg; cases hg
    | some d₀ =>
      obtain ⟨b₀, b₁, b', A, B⟩ := atB G hown hd
      rw [refsN_keep hfR hd] at hg
      refine (W.refs f _ b' (hdon f hf) (hsome A) B.value).1 g ?_
      rw [B.eff]; exact (mem_refsD A.value₀).1 hg
  have hcomp : ∀ f ∈ R, ∃ fn ∈ fs1, Comp (progEB e R ds S projB) f fn := fun f hf =>
    W.comp f (hdon f (hRr f hf))
  -- a declaration and its function
  have hdecl : ∀ f d₀ fn, (progC (keep R ds)).decl? f = some d₀ → Comp (progEB e R ds S projB) f fn →
      compCB (progC (dsOf e R ds)) S projB (subD e d₀) = some fn ∧ fn.name = mangle (nameStr f) := by
    intro f d₀ fn hd hc
    obtain ⟨b₀, b₁, b', A, B⟩ := atB G hown hd
    have hE := hsome A
    rcases hc with ⟨d, ms1, ms2, h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [hE] at h1; cases h1
      refine ⟨compCB_of_run B.value B.self B.dist h2, ?_⟩
      rw [compileDecl_name h2, (rcDeclB_params _ _ _).2.2, A.name]
    · rw [hE] at h1; cases h1
    · rw [hE] at h1; cases h1
  -- a builtin and its function
  have hbs : ∀ f ∈ R, (progC (keep R ds)).decl? f = none → f ∈ bsOf R ds := fun f hf hn =>
    List.mem_filter.2 ⟨hf, by rw [← keep_decl hf, hn]; rfl⟩
  have hbs' : ∀ f ∈ bsOf R ds, f ∈ R ∧ (progEB e R ds S projB).decl? f = none := fun f hf => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hf
    refine ⟨h1, ?_⟩
    rw [progEB_decl, dsOf_decl, keep_decl h1, Option.isNone_iff_eq_none.1 h2]; rfl
  have hprim : ∀ f ∈ bsOf R ds, ∀ fn, Comp (progEB e R ds S projB) f fn →
      fn = (primLit f).getD default ∧ fn.name = mangle (nameStr f) := by
    intro f hf fn hc
    have hp := hBs f hf
    have hE := (hbs' f hf).2
    have : fn = (primLit f).getD default := by
      rcases hc with ⟨d, _, _, h1, -⟩ | ⟨-, -, h2⟩ | ⟨-, h2, -⟩
      · rw [hE] at h1; cases h1
      · rw [compileBuiltin_eq _ hp] at h2; cases h2; rfl
      · rw [builtinSig_natPrimsC hp] at h2; cases h2
    refine ⟨this, ?_⟩
    obtain ⟨fn', h1⟩ := Option.isSome_iff_exists.1 (primLit_natPrimsC hp)
    rw [this, h1]
    exact primLit_name h1
  -- a companion and its function
  have hclo : ∀ g ∈ csOf R ds, ∀ fn ms1 ms2, compileClo (progEB e R ds S projB) ms1 g = .ok (fn, ms2) →
      fn = cloLitN (mangle (nameStr g)) (arC (dsOf e R ds) g) ∧
        fn.name = mangle (nameStr g) ++ "._clo" := by
    intro g hg fn ms1 ms2 hc
    obtain ⟨⟨h1, h2⟩, -⟩ := hCs g hg
    have hgR := mem_dsOf_name h1
    refine ⟨?_, compileClo_name hc⟩
    cases hd : (progC (keep R ds)).decl? g with
    | none =>
      exfalso
      obtain ⟨d, hd1, hd2⟩ := List.mem_map.1 h1
      have h3 : (dsOf e R ds).find? (fun d => d.name == g) = none := by
        have := dsOf_decl (e := e) (R := R) (ds := ds) g
        rw [hd] at this; exact this
      have := List.find?_eq_none.1 h3 d hd1
      simp [hd2] at this
    | some d₀ =>
      obtain ⟨b₀, b₁, b', A, B⟩ := atB G hown hd
      have hf := A.frag
      unfold declC at hf
      split at hf
      · rename_i b tys hv htys hr
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hf
        have hobj := hf.1.1.1.1
        obtain ⟨p1, p2, -⟩ := rcDeclB_params (S := S) (projB := projB) (progC (dsOf e R ds)) (subD e d₀) true
        have hs : SigT (progEB e R ds S projB) g _ tys .obj :=
          ⟨hsome A, ⟨b', B.value⟩, by rw [p1]; exact htys, by rw [p2]; exact hr⟩
        have hl : arC (dsOf e R ds) g = tys.length := by
          rw [mapM_rtyOf_length _ _ htys]
          simp [arC, IProg.arity?, A.decl]
        rw [compileClo_eq hs hobj (by omega) ms1] at hc
        cases hc
        rw [hl]
      · cases hf
  have hkeep : ∀ d₁ ∈ keep R ds, (progC (keep R ds)).decl? d₁.name = some d₁ := by
    intro d₁ h1
    cases hd : (progC (keep R ds)).decl? d₁.name with
    | none =>
      have := List.find?_eq_none.1 (show (keep R ds).find? _ = none from hd) d₁ h1
      simp at this
    | some d₂ =>
      obtain ⟨m2, n2⟩ := IProg.ofDecls_decl hd
      have hk : ((keep R ds).map fun d => mangle (nameStr d.name)).Nodup := by
        have := (List.nodup_append.1 hnd).1
        simpa [dsOf, List.map_map, Function.comp_def, subD_name] using this
      exact congrArg some (inj_of_nodup_map hk m2 h1 (by rw [n2]))
  have hclos : ∀ g, g ∈ ms.clos ↔ g ∈ csOf R ds := by
    intro g
    unfold csOf
    rw [List.mem_eraseDups, List.mem_flatMap]
    constructor
    · intro hg
      obtain ⟨f, d, b, h1, h2, h3, h4⟩ := W.clos g hg
      obtain ⟨d₀, hd₀, rfl⟩ := progEB_some h2
      obtain ⟨b₀, b₁, b', A, B⟩ := atB G hown hd₀
      rw [B.value] at h3; cases h3
      rw [B.eff] at h4
      exact ⟨d₀, A.mem₀, (mem_closD A.value₀).2 h4⟩
    · rintro ⟨d₁, h1, h2⟩
      have hn1 : d₁.name ∈ R := mem_dsOf_name (e := e) (ds := ds) (List.mem_map.2 ⟨subD e d₁,
        List.mem_map.2 ⟨d₁, h1, rfl⟩, subD_name e d₁⟩)
      obtain ⟨b₀, b₁, b', A, B⟩ := atB G hown (hkeep d₁ h1)
      refine (W.refs d₁.name _ b' (hdon _ (hRr _ hn1)) (hsome A) B.value).2 g ?_
      rw [B.eff]; exact (mem_closD A.value₀).1 h2
  -- the symbols
  have hap1 : ∀ s ∈ (dsOf e R ds).map (fun d => mangle (nameStr d.name)), s ≠ "pg_apply_1" := by
    rintro s hs rfl
    exact (List.nodup_append.1 hnd).2.2 _ hs _ (List.mem_append_right _ List.mem_cons_self) rfl
  have hap2 : ∀ g ∈ csOf R ds, mangle (nameStr g) ++ "._clo" ≠ "pg_apply_1" := by
    intro g hg he
    have h2 := (List.nodup_append.1 hnd).2.1
    exact (List.nodup_append.1 h2).2.2 _ (List.mem_map.2 ⟨g, hg, rfl⟩) _ List.mem_cons_self he
  have hap3 : ∀ f ∈ bsOf R ds, mangle (nameStr f) ≠ "pg_apply_1" := by
    intro f hf he
    have h2 := (List.nodup_append.1 (List.nodup_append.1 hnd).2.1).2.1
    exact (List.nodup_cons.1 h2).1 (List.mem_map.2 ⟨f, hf, he⟩)
  -- every function of the module is in the table or has a fixed name
  have hA : ∀ fn ∈ F, fn.name ∈ auxNamesB ∨
      (sym fn.name, fn) ∈ tableB (dsOf e R ds) S projB (csOf R ds) (bsOf R ds) := by
    intro fn hf
    rw [hC] at hf
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨fn₀, hf₀, rfl⟩ := List.mem_map.1 hf
      have hlit : (sym applyRCLit.name, applyRCLit) ∈
          tableB (dsOf e R ds) S projB (csOf R ds) (bsOf R ds) :=
        List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
      split
      · exact .inr hlit
      · rename_i hne
        have hne : fn₀.name ≠ "pg_apply_1" := by simpa using hne
        rcases r4 fn₀ hf₀ with h1 | ⟨g, hg, ms1, ms2, hc⟩ | rfl | h1
        · obtain ⟨f, hfd, hc⟩ := W.funcs fn₀ h1
          have hfR := W.inS f (W.sub f hfd)
          cases hd : (progC (keep R ds)).decl? f with
          | some d₀ =>
            obtain ⟨h2, h3⟩ := hdecl f d₀ fn₀ hd hc
            obtain ⟨b₀, b₁, A⟩ := G.at hd
            refine .inr (List.mem_append_left _ (List.mem_map.2 ⟨subD e d₀, A.mem, ?_⟩))
            rw [h2, A.name, h3]; rfl
          | none =>
            have hb := hbs f hfR hd
            obtain ⟨h2, h3⟩ := hprim f hb fn₀ hc
            refine .inr (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_map.2 ⟨f, hb, ?_⟩))))
            rw [h3, ← h2]
        · have hg' := (hclos g).1 hg
          obtain ⟨h2, h3⟩ := hclo g hg' fn₀ ms1 ms2 hc
          refine .inr (List.mem_append_right _ (List.mem_append_left _
            (List.mem_map.2 ⟨g, hg', ?_⟩)))
          rw [h3, ← h2]
        · exact absurd hapn hne
        · exact .inl (List.mem_cons_of_mem _ h1)
    · exact .inl (haux fn hf)
  -- every symbol of the table has a function in the module
  have hfix : ∀ fn ∈ fs, fn.name ≠ "pg_apply_1" → fn ∈ F := fun fn hf hne => by
    rw [hC]
    refine List.mem_append_left _ (List.mem_map.2 ⟨fn, hf, ?_⟩)
    simp [hne]
  have hBd : ∀ q ∈ tableB (dsOf e R ds) S projB (csOf R ds) (bsOf R ds),
      ∃ fn ∈ F, sym fn.name = q.1 := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hq
      obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
      have hn1 : (subD e d₀).name ∈ R := mem_dsOf_name (List.mem_map.2 ⟨_, hd, rfl⟩)
      obtain ⟨fn, h1, h2⟩ := hcomp _ hn1
      obtain ⟨-, h3⟩ := hdecl _ d₀ fn (by rw [subD_name]; exact hkeep d₀ hd₀) h2
      refine ⟨fn, hfix fn (r1 fn h1) ?_, by rw [h3]⟩
      rw [h3]; exact hap1 _ (List.mem_map.2 ⟨_, hd, rfl⟩)
    · rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
        obtain ⟨fn, h1, ms1, ms2, h2⟩ := r2 g ((hclos g).2 hg)
        obtain ⟨-, h3⟩ := hclo g hg fn ms1 ms2 h2
        exact ⟨fn, hfix fn h1 (by rw [h3]; exact hap2 g hg), by rw [h3]⟩
      · rcases List.mem_cons.1 hq with rfl | hq
        · refine ⟨applyRCLit, ?_, rfl⟩
          rw [hC]
          exact List.mem_append_left _ (List.mem_map.2 ⟨ap, r3, by simp [hapn]⟩)
        · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hq
          obtain ⟨fn, h1, h2⟩ := hcomp f (hbs' f hf).1
          obtain ⟨-, h3⟩ := hprim f hf fn h2
          exact ⟨fn, hfix fn (r1 fn h1) (by rw [h3]; exact hap3 f hf), by rw [h3]⟩
  refine ⟨⟨List.all_eq_true.2 fun d hd => ?_, fun q hq => ?_⟩, fun g => by rw [← hclos g]; simp⟩
  · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
    have hn1 : (subD e d₀).name ∈ R := mem_dsOf_name (List.mem_map.2 ⟨_, hd, rfl⟩)
    obtain ⟨fn, h1, h2⟩ := hcomp _ hn1
    rw [(hdecl _ d₀ fn (by rw [subD_name]; exact hkeep d₀ hd₀) h2).1]; rfl
  · obtain ⟨fn, h1, h2⟩ := hBd q hq
    cases hf : F.find? (fun fn => sym fn.name == q.1) with
    | none =>
      have := List.find?_eq_none.1 hf fn h1
      simp [h2] at this
    | some fn' =>
      have hm := List.mem_of_find?_eq_some hf
      have hs : sym fn'.name = q.1 := by simpa using List.find?_some hf
      have hkey : q.1 ∈ (namesC (dsOf e R ds) (csOf R ds) (bsOf R ds)).map sym := by
        rw [← tableB_fst (S := S) (projB := projB)]; exact List.mem_map.2 ⟨q, hq, rfl⟩
      obtain ⟨s, hs1, hs2⟩ := List.mem_map.1 hkey
      have hs3 : fn'.name = s := sym_inj (hs.trans hs2.symm)
      rcases hA fn' hm with h3 | h3
      · rw [hs3] at h3
        rcases List.mem_cons.1 h3 with h3 | h3
        · exact absurd h3 (hbig s hs1)
        · exact absurd h3 (G.aux s hs1)
      · have hndt : ((tableB (dsOf e R ds) S projB (csOf R ds) (bsOf R ds)).map (·.1)).Nodup := by
          rw [tableB_fst]
          exact List.Pairwise.map _ (fun _ _ hne e => hne (sym_inj e)) hnd
        rw [← inj_of_nodup_map hndt h3 hq hs]

/-! ## The link -/

/-- The knot's table of the program: the functions before `inlineDec`. -/
def tableGB (e : FVarId) (root : Name) (ds : List (Decl .impure)) (projB : Bool) :
    List (ByteArray × MFunc) :=
  let R := reachD root ds
  tableB (dsOf e R ds) (sigB root projB (dsOf e R ds)) projB (csOf R ds) (bsOf R ds)

theorem rcCheckBB_sound (h : rcCheckBB e root ds projB = true) :
    rcCheckB e root ds = true ∧
    ownProgB (dsOf e (reachD root ds) ds) (sigB root projB (dsOf e (reachD root ds) ds)) projB
      (csOf (reachD root ds) ds) (bsOf (reachD root ds) ds) = true ∧
    ∀ s ∈ namesC (dsOf e (reachD root ds) ds) (csOf (reachD root ds) ds) (bsOf (reachD root ds) ds),
      s ≠ "pg_free_big" := by
  simp only [rcCheckBB, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The `pg_dec` of the module is `decFnI`: the inline path stands also at its calls of itself. -/
theorem inlineDec_dec : inlineDec decFnNLit = decFnI := by decide +kernel

/-- `emit_linkB`, and the companions that the emitter lists are those of the table. -/
theorem emit_linkBC (h : rcCheckBB e root ds projB = true) {C : Compiled}
    (hC : emitRCB0 e root ds projB = .ok C) :
    (compBB (dsOf e (reachD root ds) ds) (sigB root projB (dsOf e (reachD root ds) ds)) projB = true ∧
    (∀ q ∈ tableGB e root ds projB,
      C.module.funcs.find? (fun fn => sym fn.name == q.1) = some (inlineDec q.2)) ∧
    incFnLit ∈ C.module.funcs ∧ decFnI ∈ C.module.funcs) ∧
    ∀ s, s ∈ C.clos.map (·.1) ↔ ∃ g ∈ csOf (reachD root ds) ds, s = mangle (nameStr g) ++ "._clo" := by
  obtain ⟨h1, h2, h3⟩ := rcCheckBB_sound h
  have G := gateR_sound h1
  obtain ⟨ap, fs, cs, hapn, hr, hF, hcl⟩ := compileProgRCB_run (Q := (· ∈ reachD root ds)) (progE_B G h2)
    (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact G.root_in) (by simp) hC
  obtain ⟨L, hcs⟩ := emit_linkBR G h2 h3 (fun _ hr hM => reachD_sound hr hM) hapn hr
    (aux := [incFnLit, decFnNLit, freeExtern, freeBigExtern]) (fun fn hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> decide +kernel)
  have hi : inlineDec incFnLit = incFnLit := by decide +kernel
  refine ⟨⟨L.comp, fun q hq => ?_, ?_, ?_⟩, fun s => ?_⟩
  · rw [hF, List.find?_map]
    have : ((fun fn : MFunc => sym fn.name == q.1) ∘ inlineDec) = fun fn => sym fn.name == q.1 := by
      funext fn; simp only [Function.comp, inlineDec_name]
    rw [this, L.link q hq]; rfl
  · rw [hF]; exact List.mem_map.2 ⟨incFnLit, by simp, hi⟩
  · rw [hF]; exact List.mem_map.2 ⟨decFnNLit, by simp, inlineDec_dec⟩
  · rw [hcl, List.mem_map]
    exact ⟨fun ⟨g, h4, h5⟩ => ⟨g, (hcs g).1 h4, h5.symm⟩, fun ⟨g, h4, h5⟩ => ⟨g, (hcs g).2 h4, h5.symm⟩⟩

/-- **From the gate and one successful run of the emitter with borrowed parameters**: the emitter
    accepts every declaration of the program, the function of the module at each symbol of the knot's
    table is `inlineDec` of the table's function, and the module has the knot's `pg_inc` and
    the `pg_dec` `decFnI`. -/
theorem emit_linkB (h : rcCheckBB e root ds projB = true) {C : Compiled}
    (hC : emitRCB0 e root ds projB = .ok C) :
    compBB (dsOf e (reachD root ds) ds) (sigB root projB (dsOf e (reachD root ds) ds)) projB = true ∧
    (∀ q ∈ tableGB e root ds projB,
      C.module.funcs.find? (fun fn => sym fn.name == q.1) = some (inlineDec q.2)) ∧
    incFnLit ∈ C.module.funcs ∧ decFnI ∈ C.module.funcs := (emit_linkBC h hC).1

end PureVeir.Proof.RcBlink
