module

public import PureVeir.Proof.RcRlink.EmitR
public import PureVeir.Proof.RcBlink.LinkB
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The functions of the module of `compileProgRCBR` are those of the knot

* `run_facts`: the worklist of `compileProg` compiles exactly the names that the program reaches.
* `cntGate root X`: the computed check of the counted program `X`: closed, the names, the signatures of
  the reset and reuse functions, the ownership check `rcFragR` of the reuse development.
* `emit_linkR`: from the check of the data of the emitter and one successful run of `emitR`: the emitter
  accepts every declaration in the program `progR` of the reuse development (`compBR`), and the function of the
  module at each symbol of the table `tableR` is `inlineDec` of the table's function; the module has
  the `pg_inc` and `pg_dec` of the knot. For all kinds.
-/

@[expose] public section

namespace PureVeir.Proof.RcRlink

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcMain.Live.Bor PureVeir.Proof.RcMain.Live.Reu PureVeir.Proof.Ren PureVeir.Proof.RcBlink

/-! ## The worklist -/

/-- What the worklist needs of the declarations `A`, whose names from `root` are `R`. -/
structure WorkOK (P : IProg) (A : List (Decl .impure)) (root : Name) (R : List Name) : Prop where
  decl : ∀ d ∈ A, P.decl? d.name = some d
  none : ∀ f ∈ R, (progC A).decl? f = none → P.decl? f = none
  root_in : root ∈ R
  closed : ∀ f ∈ R, ∀ g ∈ refsN A f, g ∈ R
  size : R.length ≤ 100000
  code : ∀ d ∈ A, ∃ b, d.value = .code b ∧ hasSelfTail d.name b = false ∧ distC b = true
  least : ∀ M : Name → Prop, M root → (∀ f, M f → ∀ g ∈ refsN A f, M g) → ∀ f ∈ R, M f

section
variable {P : IProg} {A : List (Decl .impure)} {root : Name} {R : List Name}

theorem WorkOK.look (W : WorkOK P A root R) {f : Name} (hf : f ∈ R) : P.decl? f = (progC A).decl? f := by
  cases h : (progC A).decl? f with
  | none => exact W.none f hf h
  | some d =>
    obtain ⟨hm, hn⟩ := IProg.ofDecls_decl (ds := A) h
    rw [← hn]; exact W.decl d hm

theorem WorkOK.look_mem (W : WorkOK P A root R) {f : Name} (hf : f ∈ R) {d : Decl .impure}
    (h : P.decl? f = some d) : d ∈ A ∧ d.name = f :=
  IProg.ofDecls_decl (ds := A) ((W.look hf).symm.trans h)

theorem refsN_decl {f : Name} {d : Decl .impure} (h : (progC A).decl? f = some d) : refsN A f = refsD d := by
  unfold refsN; rw [h]

theorem WorkOK.progE (W : WorkOK P A root R) : ProgE (· ∈ R) P where
  code f d hf hd := by
    obtain ⟨hm, hn⟩ := W.look_mem hf hd
    obtain ⟨b, h1, h2, h3⟩ := W.code d hm
    refine ⟨b, h1, h2, h3, fun g hg => W.closed f hf g ?_⟩
    rw [refsN_decl ((W.look hf).symm.trans hd)]
    exact (mem_refsD h1).2 hg

/-- `run_facts`, with the list `cs` of the names whose companions the module has. -/
theorem run_factsC (W : WorkOK P A root R) {ap : MFunc} {fs : List MFunc} {cs : List Name}
    (hrun : RunC P [root] (· ∈ R) ap fs cs) :
    ((∀ f ∈ R, ∃ fn ∈ fs, Comp P f fn) ∧
    (∀ g ∈ csOf R A, ∃ fn ∈ fs, ∃ ms₁ ms₂, compileClo P ms₁ g = .ok (fn, ms₂)) ∧ ap ∈ fs ∧
    ∀ fn ∈ fs, (∃ f ∈ R, Comp P f fn) ∨
      (∃ g ∈ csOf R A, ∃ ms₁ ms₂, compileClo P ms₁ g = .ok (fn, ms₂)) ∨ fn = ap ∨ fn.name ∈ auxNames) ∧
    ∀ g, g ∈ cs ↔ g ∈ csOf R A := by
  obtain ⟨ms, don, fs1, i, I, hend, r1, r2, r3, r4, rfl⟩ := hrun
  have hsz : ms.refs.size ≤ i := by
    rcases hend with h | rfl
    · exact h
    · have := nodup_length_le (l := ms.refs.toList) (R := R) I.nodup fun f hf => I.inS f (by simpa using hf)
      have h2 := W.size
      simp only [Array.length_toList] at this
      omega
  have hdon : ∀ f ∈ ms.refs, f ∈ don := fun f hf => by
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.1 hf
    exact I.done j hj (by omega)
  have hR : ∀ f ∈ R, f ∈ ms.refs := by
    refine W.least (· ∈ ms.refs) (I.roots _ (by simp)) fun f hf g hg => ?_
    have hfR := I.inS f hf
    cases hd : (progC A).decl? f with
    | none => unfold refsN at hg; rw [hd] at hg; cases hg
    | some d =>
      rw [refsN_decl hd] at hg
      obtain ⟨b, h1, -, -⟩ := W.code d (IProg.ofDecls_decl (ds := A) hd).1
      exact (I.refs f d b (hdon f hf) ((W.look hfR).trans hd) h1).1 g ((mem_refsD h1).1 hg)
  have hclos : ∀ g, g ∈ ms.clos ↔ g ∈ csOf R A := by
    intro g
    unfold csOf
    rw [List.mem_eraseDups, List.mem_flatMap]
    constructor
    · intro hg
      obtain ⟨f, d, b, h1, h2, h3, h4⟩ := I.clos g hg
      have hfR := I.inS f (I.sub f h1)
      obtain ⟨hm, hn⟩ := W.look_mem hfR h2
      exact ⟨d, List.mem_filter.2 ⟨hm, by simpa [hn] using hfR⟩, (mem_closD h3).2 h4⟩
    · rintro ⟨d, h1, h2⟩
      obtain ⟨hm, hn⟩ := List.mem_filter.1 h1
      have hn : d.name ∈ R := by simpa using hn
      obtain ⟨b, h3, -, -⟩ := W.code d hm
      exact (I.refs d.name d b (hdon _ (hR _ hn)) (W.decl d hm) h3).2 g ((mem_closD h3).1 h2)
  refine ⟨⟨fun f hf => ?_, fun g hg => r2 g ((hclos g).2 hg), r3, fun fn hf => ?_⟩, fun g => by simpa using hclos g⟩
  · obtain ⟨fn, h1, h2⟩ := I.comp f (hdon f (hR f hf))
    exact ⟨fn, r1 fn h1, h2⟩
  · rcases r4 fn hf with h | ⟨g, hg, h⟩ | h | h
    · obtain ⟨f, hfd, hc⟩ := I.funcs fn h
      exact .inl ⟨f, I.inS f (I.sub f hfd), hc⟩
    · exact .inr (.inl ⟨g, (hclos g).1 hg, h⟩)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

/-- **The functions of a run of the worklist**: every reached name and every companion has a function, and
    there are no other functions except `ap` and the externals. -/
theorem run_facts (W : WorkOK P A root R) {ap : MFunc} {fs : List MFunc}
    (hrun : RunE P [root] (· ∈ R) ap fs) :
    (∀ f ∈ R, ∃ fn ∈ fs, Comp P f fn) ∧
    (∀ g ∈ csOf R A, ∃ fn ∈ fs, ∃ ms₁ ms₂, compileClo P ms₁ g = .ok (fn, ms₂)) ∧ ap ∈ fs ∧
    ∀ fn ∈ fs, (∃ f ∈ R, Comp P f fn) ∨
      (∃ g ∈ csOf R A, ∃ ms₁ ms₂, compileClo P ms₁ g = .ok (fn, ms₂)) ∨ fn = ap ∨ fn.name ∈ auxNames := by
  obtain ⟨ms, don, fs1, i, I, hend, r1, r2, r3, r4⟩ := hrun
  exact (run_factsC W ⟨ms, don, fs1, i, I, hend, r1, r2, r3, r4, rfl⟩).1

end

/-! ## The check of the counted program -/

variable {root : Name}

/-- The names that the counted program reaches. -/
def Cnt.R (X : Cnt) (root : Name) : List Name := reachD root X.all
/-- The names of its partial applications. -/
def Cnt.Cs (X : Cnt) (root : Name) : List Name := csOf (X.R root) X.all
/-- The builtins that it calls. -/
def Cnt.Bs (X : Cnt) (root : Name) : List Name := bsOf (X.R root) X.all

/-- The declaration `d` has the name and the signature of the function `s`. -/
def rdOK (d : Decl .impure) (s : Sk) : Bool :=
  decide (d.name = skName s) && decide (d.params.size = skArity s) &&
    d.params.toList.all (fun p => isObjTy p.type) && isObjTy d.type

/-- The code of a declaration has distinct alternatives and no self tail call. -/
def codeOK (d : Decl .impure) : Bool :=
  match d.value with
  | .code b => distC b && !hasSelfTail d.name b
  | .extern _ => false

/-- Two lists, one by one. -/
def all2 {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && all2 p as bs
  | _, _ => false

/-- **The computed check of the counted program.** -/
def cntGate (root : Name) (X : Cnt) : Bool :=
  let R := X.R root
  closedB root R X.all && decide (R.length ≤ 100000) && X.all.all codeOK &&
  X.all.all (fun d => R.contains d.name) &&
  rcFragR X.dr X.ss X.F X.Yv (X.Cs root) (X.Bs root) &&
  decide (root ∈ X.dr.map (·.name)) && decide (arR X.dr X.ss root = 0) &&
  (namesR X.dr X.ss (X.Cs root) (X.Bs root)).all (fun s => decide (s ∉ auxNamesB)) &&
  (X.Bs root).all (X.no.contains ·) && all2 rdOK X.rd X.ss &&
  X.mok && X.ss.all (fun s => decide (s ∈ X.sk)) &&
  X.sk.all (fun s => decide (mangle (nameStr (skName s)) ∉ namesR X.dr [] (X.Cs root) (X.Bs root))) &&
  nodupS (X.sk.map fun s => mangle (nameStr (skName s)))

theorem all2_left {α β : Type} {p : α → β → Bool} : ∀ {l : List α} {l' : List β}, all2 p l l' = true →
    (∀ a ∈ l, ∃ b ∈ l', p a b = true) ∧ ∀ b ∈ l', ∃ a ∈ l, p a b = true
  | [], [], _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | [], _ :: _, h => by simp [all2] at h
  | _ :: _, [], h => by simp [all2] at h
  | a :: l, b :: l', h => by
    simp only [all2, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := all2_left h.2
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨b, List.mem_cons_self, h.1⟩
      · obtain ⟨y, hy, hp⟩ := h1 x hx; exact ⟨y, List.mem_cons_of_mem _ hy, hp⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨a, List.mem_cons_self, h.1⟩
      · obtain ⟨y, hy, hp⟩ := h2 x hx; exact ⟨y, List.mem_cons_of_mem _ hy, hp⟩

/-- The facts of the check. -/
structure CGate (root : Name) (X : Cnt) : Prop where
  root_in : root ∈ X.R root
  closed : ∀ f ∈ X.R root, ∀ g ∈ refsN X.all f, g ∈ X.R root
  size : (X.R root).length ≤ 100000
  code : ∀ d ∈ X.all, ∃ b, d.value = .code b ∧ hasSelfTail d.name b = false ∧ distC b = true
  reached : ∀ d ∈ X.all, d.name ∈ X.R root
  frag : rcFragR X.dr X.ss X.F X.Yv (X.Cs root) (X.Bs root) = true
  root_decl : root ∈ X.dr.map (·.name)
  root_ar : arR X.dr X.ss root = 0
  aux : ∀ s ∈ namesR X.dr X.ss (X.Cs root) (X.Bs root), s ∉ auxNamesB
  undecl : ∀ f ∈ X.Bs root, f ∈ X.no
  rd : all2 rdOK X.rd X.ss = true
  mok : X.mok = true
  sub : ∀ s ∈ X.ss, s ∈ X.sk
  skn : ∀ s ∈ X.sk, mangle (nameStr (skName s)) ∉ namesR X.dr [] (X.Cs root) (X.Bs root)
  nodup : (X.sk.map fun s => mangle (nameStr (skName s))).Nodup

theorem cntGate_sound {X : Cnt} (h : cntGate root X = true) : CGate root X := by
  simp only [cntGate, closedB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
  refine ⟨by simpa using h1, fun f hf g hg => by simpa using h2 f hf g hg, h3, fun d hd => ?_,
    fun d hd => by simpa using h5 d hd, h6, h7, h8, h9, fun f hf => by simpa using h10 f hf, h11, h12, h13,
    h14, nodupS_sound h15⟩
  have h := h4 d hd
  unfold codeOK at h
  split at h
  · rename_i b hb
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨b, hb, h.2, h.1⟩
  · cases h

/-! ## The link -/

theorem repF_name {mine : List MFunc} (f : MFunc) : (repF mine f).name = f.name := by
  unfold repF
  split
  · rename_i h; exact (beq_iff_eq.1 h).symm
  · split
    · rename_i g hg; simpa using List.find?_some hg
    · rfl

variable {P : IProg} {X : Cnt}

theorem CGate.work (G : CGate root X) (O : CntOK P X) : WorkOK P X.all root (X.R root) where
  decl := O.decl
  none f hf hn := O.none f (G.undecl f (List.mem_filter.2 ⟨hf, by rw [hn]; rfl⟩))
  root_in := G.root_in
  closed := G.closed
  size := G.size
  code := G.code
  least _ hr hM := reachD_sound hr hM

/-- The declaration of `progR` at a name of the counted program. -/
theorem CGate.progR_dr (G : CGate root X) {d : Decl .impure} (hd : d ∈ X.dr) :
    (progR X.dr X.ss).decl? d.name = some d := by
  have hfr := rcFragR_sound G.frag
  obtain ⟨d', hm, h1, h2, -⟩ := hfr.decl d hd
  have hn := (List.nodup_append.1 hfr.nodup).1
  rw [h1, inj_of_nodup_map hn hm hd (by rw [h2])]

theorem CGate.progR_none (G : CGate root X) {f : Name} (hf : f ∈ X.Bs root) :
    (progR X.dr X.ss).decl? f = none := by
  have h1 := Option.isNone_iff_eq_none.1 (List.mem_filter.1 hf).2
  have h2 : ∀ d ∈ X.all, d.name ≠ f := fun d hd e => by
    have := List.find?_eq_none.1 (show X.all.find? (fun d => d.name == f) = none from h1) d hd
    simp [e] at this
  show (X.dr ++ X.ss.map semDecl).find? (fun d => d.name == f) = none
  rw [List.find?_eq_none]
  intro d hd
  rcases List.mem_append.1 hd with hd | hd
  · simpa using h2 d (List.mem_append_left _ hd)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hd
    obtain ⟨d', hd', hr⟩ := (all2_left G.rd).2 s hs
    simp only [rdOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    have := h2 d' (List.mem_append_right _ hd')
    rw [hr.1.1.1] at this
    simpa [semDecl] using this

theorem map_obj {l : List (Param .impure)} (h : ∀ p ∈ l, isObjTy p.type = true) :
    l.map (fun p => rtyOf p.type) = List.replicate l.length (.ok .obj) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons, isObjTy_sound (h p List.mem_cons_self),
      ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    rfl

/-- The program of the passes and `progR` have the same signatures. -/
theorem CGate.sig (G : CGate root X) (O : CntOK P X) {f : Name} (hf : f ∈ X.R root) :
    SigEq P (progR X.dr X.ss) f := by
  have W := G.work O
  have hfr := rcFragR_sound G.frag
  cases hd : (progC X.all).decl? f with
  | none =>
    have hb : f ∈ X.Bs root := List.mem_filter.2 ⟨hf, by rw [hd]; rfl⟩
    exact sigEq_prim (W.none f hf hd) (G.progR_none hb) (builtinSig_natPrimsC (hfr.prim f hb))
  | some d =>
    have hP := (W.look hf).trans hd
    obtain ⟨hm, rfl⟩ := W.look_mem hf hP
    obtain ⟨b, hb, -, -⟩ := G.code d hm
    rcases List.mem_append.1 hm with hm | hm
    · exact sigEq_decl hP (G.progR_dr hm) hb hb rfl rfl
    · obtain ⟨s, hs, hr⟩ := (all2_left G.rd).1 d hm
      simp only [rdOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hr
      refine sigEq_decl hP (by rw [h1]; exact progR_sem (hfr.sem s hs).1) hb rfl ?_ ?_
      · rw [map_obj h3, map_obj (l := (semDecl s).params.toList) fun p hp => ?_]
        · simp only [Array.length_toList, h2, semDecl_size]
        · simp only [semDecl, List.mem_map] at hp
          obtain ⟨_, -, rfl⟩ := hp; rfl
      · rw [isObjTy_sound h4]; rfl

/-- The function that the worklist emits for a declaration of the counted program. -/
theorem CGate.comp_dr (G : CGate root X) (O : CntOK P X) {d : Decl .impure} (hd : d ∈ X.dr) {fn : MFunc}
    (hc : Comp P d.name fn) : compCR X.dr X.ss d = some fn ∧ fn.name = mangle (nameStr d.name) := by
  have hm : d ∈ X.all := List.mem_append_left _ hd
  have hP := O.decl d hm
  obtain ⟨b, hb, hs, hdi⟩ := G.code d hm
  rcases hc with ⟨d', ms, ms', h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [hP] at h1; cases h1
    refine ⟨?_, compileDecl_name h2⟩
    rw [compileDecl_congr hb hs (fun g hg => G.sig O (G.closed _ (G.reached d hm) g ?_))] at h2
    · obtain ⟨l, -, -, h3⟩ := compileDecl_eff hb hs hdi h2
      unfold compCR; rw [h3 {}]
    · rw [refsN_decl ((( G.work O).look (G.reached d hm)).symm.trans hP)]
      exact (mem_refsD hb).2 hg
  · rw [hP] at h1; cases h1
  · rw [hP] at h1; cases h1

theorem CGate.comp_rd (G : CGate root X) (O : CntOK P X) {d : Decl .impure} (hd : d ∈ X.rd) {fn : MFunc}
    (hc : Comp P d.name fn) : ∃ s ∈ X.ss, d.name = skName s ∧ fn.name = mangle (nameStr (skName s)) := by
  have hP := O.decl d (List.mem_append_right _ hd)
  obtain ⟨s, hs, hr⟩ := (all2_left G.rd).1 d hd
  simp only [rdOK, Bool.and_eq_true, decide_eq_true_eq] at hr
  rcases hc with ⟨d', ms, ms', h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [hP] at h1; cases h1
    exact ⟨s, hs, hr.1.1.1, by rw [compileDecl_name h2, hr.1.1.1]⟩
  · rw [hP] at h1; cases h1
  · rw [hP] at h1; cases h1

theorem CGate.comp_prim (G : CGate root X) (O : CntOK P X) {f : Name} (hf : f ∈ X.Bs root) {fn : MFunc}
    (hc : Comp P f fn) : fn = (primLit f).getD default ∧ fn.name = mangle (nameStr f) := by
  have hp := (rcFragR_sound G.frag).prim f hf
  have hE := O.none f (G.undecl f hf)
  have : fn = (primLit f).getD default := by
    rcases hc with ⟨d, _, _, h1, -⟩ | ⟨-, -, h2⟩ | ⟨-, h2, -⟩
    · rw [hE] at h1; cases h1
    · rw [compileBuiltin_eq _ hp] at h2; cases h2; rfl
    · rw [builtinSig_natPrimsC hp] at h2; cases h2
  refine ⟨this, ?_⟩
  obtain ⟨fn', h1⟩ := Option.isSome_iff_exists.1 (primLit_natPrimsC hp)
  rw [this, h1]
  exact primLit_name h1

theorem CGate.comp_clo (G : CGate root X) (O : CntOK P X) {g : Name} (hg : g ∈ X.Cs root) {fn : MFunc}
    {ms₁ ms₂ : ModState} (hc : compileClo P ms₁ g = .ok (fn, ms₂)) :
    fn = cloLitN (mangle (nameStr g)) (arR X.dr X.ss g) ∧ fn.name = mangle (nameStr g) ++ "._clo" := by
  have hfr := rcFragR_sound G.frag
  obtain ⟨h1, h2, -, -⟩ := hfr.clo g hg
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h1
  refine ⟨?_, compileClo_name hc⟩
  obtain ⟨d', -, hd', -, b, tys, hdr⟩ := hfr.decl d hd
  rw [G.progR_dr hd] at hd'; cases hd'
  have hs : SigT P d.name d tys .obj :=
    ⟨O.decl d (List.mem_append_left _ hd), ⟨b, hdr.val⟩, hdr.htys, hdr.res⟩
  have hl : arR X.dr X.ss d.name = tys.length := by
    rw [mapM_rtyOf_length _ _ hdr.htys]
    simp [arR, IProg.arity?, G.progR_dr hd]
  rw [compileClo_eq hs hdr.obj (by omega) ms₁] at hc
  cases hc
  rw [hl]

theorem skn_ne {X : Cnt} (G : CGate root X) {s : Sk} (hs : s ∈ X.sk) :
    (∀ d ∈ X.dr, mangle (nameStr (skName s)) ≠ mangle (nameStr d.name)) ∧
    (∀ g ∈ X.Cs root, mangle (nameStr (skName s)) ≠ mangle (nameStr g) ++ "._clo") ∧
    mangle (nameStr (skName s)) ≠ "pg_apply_1" ∧
    ∀ f ∈ X.Bs root, mangle (nameStr (skName s)) ≠ mangle (nameStr f) := by
  have h := G.skn s hs
  simp only [namesR, List.map_nil, List.append_nil, List.mem_append, List.mem_cons, not_or, List.mem_map,
    not_exists, not_and] at h
  exact ⟨fun d hd e => h.1 d hd e.symm, fun g hg e => h.2.1 g hg e.symm, h.2.2.1,
    fun f hf e => h.2.2.2 f hf e.symm⟩

theorem repF_id {mine : List MFunc} {fn : MFunc} (h1 : fn.name ≠ "pg_apply_1")
    (h2 : ∀ g ∈ mine, g.name ≠ fn.name) : repF mine fn = fn := by
  unfold repF
  rw [ite_eq_right (by simpa using h1), List.find?_eq_none.2 (fun g hg => by simpa using h2 g hg)]

/-- **The functions of the module before `inlineDec`.** -/
theorem emit_linkP (O : CntOK P X) (G : CGate root X) {ap : MFunc} {fs mine aux : List MFunc}
    (hapn : ap.name = "pg_apply_1") (hrun : RunE P [root] (· ∈ X.R root) ap fs)
    (hmine : ∀ g, g ∈ mine ↔ ∃ s ∈ X.sk, g = skFn s) (haux : ∀ fn ∈ aux, fn.name ∈ auxNamesB) :
    compBR X.dr X.ss = true ∧ ∀ q ∈ tableR X.dr X.ss (X.Cs root) (X.Bs root),
      (fs.map (repF mine) ++ aux).find? (fun fn => sym fn.name == q.1) = some q.2 := by
  obtain ⟨hc, hcl, hap, hfs⟩ := run_facts (G.work O) hrun
  have hfr := rcFragR_sound G.frag
  have hnd := hfr.nodup
  have hap1 : ∀ d ∈ X.dr, mangle (nameStr d.name) ≠ "pg_apply_1" := by
    intro d hd e
    exact (List.nodup_append.1 hnd).2.2 _ (List.mem_map.2 ⟨d, hd, rfl⟩) _
      (List.mem_append_right _ List.mem_cons_self) e
  have hap2 : ∀ g ∈ X.Cs root, mangle (nameStr g) ++ "._clo" ≠ "pg_apply_1" := by
    intro g hg e
    exact (List.nodup_append.1 (List.nodup_append.1 hnd).2.1).2.2 _ (List.mem_map.2 ⟨g, hg, rfl⟩) _
      List.mem_cons_self e
  have hap3 : ∀ f ∈ X.Bs root, mangle (nameStr f) ≠ "pg_apply_1" := by
    intro f hf e
    exact (List.nodup_cons.1 (List.nodup_append.1 (List.nodup_append.1 hnd).2.1).2.1).1
      (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, e⟩))
  have hmn : ∀ g ∈ mine, ∃ s ∈ X.sk, g = skFn s ∧ g.name = mangle (nameStr (skName s)) := fun g hg => by
    obtain ⟨s, hs, rfl⟩ := (hmine g).1 hg
    exact ⟨s, hs, rfl, skFn_name s⟩
  -- the function of a reset or a reuse is replaced by the table's
  have hrep : ∀ s ∈ X.ss, ∀ fn : MFunc, fn.name = mangle (nameStr (skName s)) → repF mine fn = skFn s := by
    intro s hs fn hn
    have hsk := G.sub s hs
    unfold repF
    rw [ite_eq_right (by rw [hn]; simpa using (skn_ne G hsk).2.2.1)]
    cases h : mine.find? (·.name == fn.name) with
    | none =>
      have := List.find?_eq_none.1 h (skFn s) ((hmine _).2 ⟨s, hsk, rfl⟩)
      simp [skFn_name, hn] at this
    | some g =>
      obtain ⟨s', hs', rfl, h2⟩ := hmn g (List.mem_of_find?_eq_some h)
      have h3 : (skFn s').name = fn.name := by simpa using List.find?_some h
      rw [inj_of_nodup_map G.nodup hs' hsk (by rw [← h2, h3, hn])]
  -- every function of the module is in the table or has a fixed name
  have hA : ∀ fn ∈ fs.map (repF mine) ++ aux, fn.name ∈ auxNamesB ∨
      (sym fn.name, fn) ∈ tableR X.dr X.ss (X.Cs root) (X.Bs root) := by
    intro fn hf
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨fn₀, hf₀, rfl⟩ := List.mem_map.1 hf
      rcases hfs fn₀ hf₀ with ⟨f, hfR, hco⟩ | ⟨g, hg, ms1, ms2, hco⟩ | rfl | h1
      · cases hd : (progC X.all).decl? f with
        | none =>
          have hb : f ∈ X.Bs root := List.mem_filter.2 ⟨hfR, by rw [hd]; rfl⟩
          obtain ⟨h2, h3⟩ := G.comp_prim O hb hco
          right
          rw [repF_id (by rw [h3]; exact hap3 f hb) fun g hg e => by
            obtain ⟨s, hs, -, h4⟩ := hmn g hg
            exact (skn_ne G hs).2.2.2 f hb (by rw [← h4, e, h3])]
          refine List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_map.2 ⟨f, hb, ?_⟩))))
          rw [h3, ← h2]
        | some d =>
          obtain ⟨hm, rfl⟩ := (G.work O).look_mem hfR (((G.work O).look hfR).trans hd)
          right
          rcases List.mem_append.1 hm with hm | hm
          · obtain ⟨h2, h3⟩ := G.comp_dr O hm hco
            rw [repF_id (by rw [h3]; exact hap1 d hm) fun g hg e => by
              obtain ⟨s, hs, -, h4⟩ := hmn g hg
              exact (skn_ne G hs).1 d hm (by rw [← h4, e, h3])]
            exact List.mem_append_left _ (List.mem_map.2 ⟨d, hm, by rw [h2, h3]; rfl⟩)
          · obtain ⟨s, hs, -, h3⟩ := G.comp_rd O hm hco
            rw [hrep s hs _ h3, skFn_name]
            exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩))))
      · obtain ⟨h2, h3⟩ := G.comp_clo O hg hco
        right
        rw [repF_id (by rw [h3]; exact hap2 g hg) fun g' hg' e => by
          obtain ⟨s, hs, -, h4⟩ := hmn g' hg'
          exact (skn_ne G hs).2.1 g hg (by rw [← h4, e, h3])]
        exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, by rw [h3, ← h2]⟩))
      · right
        have : repF mine fn₀ = applyRCLit := by unfold repF; rw [ite_eq_left (by simp [hapn])]
        rw [this]
        exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
      · left; rw [repF_name]; exact List.mem_cons_of_mem _ h1
    · exact .inl (haux fn hf)
  -- every symbol of the table has a function in the module
  have hin : ∀ fn ∈ fs, repF mine fn ∈ fs.map (repF mine) ++ aux := fun fn hf =>
    List.mem_append_left _ (List.mem_map.2 ⟨fn, hf, rfl⟩)
  have hBd : ∀ q ∈ tableR X.dr X.ss (X.Cs root) (X.Bs root),
      ∃ fn ∈ fs.map (repF mine) ++ aux, sym fn.name = q.1 := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hq
      obtain ⟨fn, h1, h2⟩ := hc _ (G.reached d (List.mem_append_left _ hd))
      exact ⟨_, hin fn h1, by rw [repF_name, (G.comp_dr O hd h2).2]⟩
    · rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
        obtain ⟨fn, h1, ms1, ms2, h2⟩ := hcl g hg
        exact ⟨_, hin fn h1, by rw [repF_name, (G.comp_clo O hg h2).2]⟩
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨_, hin ap hap, by rw [repF_name, hapn]⟩
        · rcases List.mem_append.1 hq with hq | hq
          · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hq
            obtain ⟨fn, h1, h2⟩ := hc f (List.mem_filter.1 hf).1
            exact ⟨_, hin fn h1, by rw [repF_name, (G.comp_prim O hf h2).2]⟩
          · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hq
            obtain ⟨d, hd, hr⟩ := (all2_left G.rd).2 s hs
            simp only [rdOK, Bool.and_eq_true, decide_eq_true_eq] at hr
            obtain ⟨fn, h1, h2⟩ := hc _ (G.reached d (List.mem_append_right _ hd))
            obtain ⟨s', -, h3, h4⟩ := G.comp_rd O hd h2
            exact ⟨_, hin fn h1, by rw [repF_name, h4, ← h3, hr.1.1.1]⟩
  refine ⟨List.all_eq_true.2 fun d hd => ?_, fun q hq => ?_⟩
  · obtain ⟨fn, h1, h2⟩ := hc _ (G.reached d (List.mem_append_left _ hd))
    rw [(G.comp_dr O hd h2).1]; rfl
  · obtain ⟨fn, h1, h2⟩ := hBd q hq
    cases hf : (fs.map (repF mine) ++ aux).find? (fun fn => sym fn.name == q.1) with
    | none =>
      have := List.find?_eq_none.1 hf fn h1
      simp [h2] at this
    | some fn' =>
      have hm := List.mem_of_find?_eq_some hf
      have hs : sym fn'.name = q.1 := by simpa using List.find?_some hf
      have hkey : q.1 ∈ (namesR X.dr X.ss (X.Cs root) (X.Bs root)).map sym := by
        rw [← tableR_fst]; exact List.mem_map.2 ⟨q, hq, rfl⟩
      obtain ⟨s, hs1, hs2⟩ := List.mem_map.1 hkey
      have hs3 : fn'.name = s := sym_inj (hs.trans hs2.symm)
      rcases hA fn' hm with h3 | h3
      · rw [hs3] at h3; exact absurd h3 (G.aux s hs1)
      · have hndt : ((tableR X.dr X.ss (X.Cs root) (X.Bs root)).map (·.1)).Nodup := by
          rw [tableR_fst]
          exact List.Pairwise.map _ (fun _ _ hne e => hne (sym_inj e)) hnd
        rw [← inj_of_nodup_map hndt h3 hq hs]

/-- `emit_linkR`, with the companions that the result lists. -/
theorem emit_linkRC {e : FVarId} {ds : List (Decl .impure)} {K : Kd} (hX : cntOf e root ds K = X)
    (h : cntGate root X = true) {C : Compiled} (hC : emitR e root ds K = .ok C) :
    (compBR X.dr X.ss = true ∧
    (∀ q ∈ tableR X.dr X.ss (X.Cs root) (X.Bs root),
      C.module.funcs.find? (fun fn => sym fn.name == q.1) = some (inlineDec q.2)) ∧
    incFnLit ∈ C.module.funcs ∧ decFnNLit ∈ C.module.funcs) ∧
    ∀ s, s ∈ C.clos.map (·.1) ↔ ∃ g ∈ X.Cs root, s = mangle (nameStr g) ++ "._clo" := by
  have G := cntGate_sound h
  have O := cntOf_ok e root ds K
  rw [hX] at O
  have hmok : ∀ q ∈ (passR (progC (dsOf e (reachD root ds) ds)) root K).2.2, q.2 ≠ 0 := by
    have h1 := G.mok
    rw [← hX] at h1
    simpa [cntOf] using h1
  obtain ⟨C0, mine, h0, hm, hF, hclos⟩ := compileProgRCBR_runC hmok hC
  have W := G.work O
  obtain ⟨ap, cs, hap, hrC, hcl⟩ := compileProg_runC W.progE
    (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact G.root_in) (by simp) h0
  have hr := hrC.toE
  have hcs := (run_factsC W hrC).2
  obtain ⟨ap', h1, h2⟩ := okName_sound (applyFn_name (passR (progC (dsOf e (reachD root ds) ds)) root K).1)
  rw [hap] at h1; cases h1
  have L := emit_linkP O G h2 hr (mine := mine) (aux := [incFnLit, decFnNLit, freeExtern, freeBigExtern])
    (fun g => by rw [hm g, ← hX]; rfl) (fun fn hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> decide +kernel)
  have hi : inlineDec incFnLit = incFnLit := by decide +kernel
  have hd : inlineDec decFnNLit = decFnNLit := by decide +kernel
  refine ⟨⟨L.1, fun q hq => ?_, ?_, ?_⟩, fun s => ?_⟩
  · rw [hF, List.find?_map]
    have : ((fun fn : MFunc => sym fn.name == q.1) ∘ inlineDec) = fun fn => sym fn.name == q.1 := by
      funext fn; simp only [Function.comp, inlineDec_name]
    rw [this, L.2 q hq]; rfl
  · rw [hF]; exact List.mem_map.2 ⟨incFnLit, by simp, hi⟩
  · rw [hF]; exact List.mem_map.2 ⟨decFnNLit, by simp, hd⟩
  · rw [hclos, hcl, List.mem_map]
    exact ⟨fun ⟨g, h4, h5⟩ => ⟨g, (hcs g).1 h4, h5.symm⟩, fun ⟨g, h4, h5⟩ => ⟨g, (hcs g).2 h4, h5.symm⟩⟩

/-- **From the check of the emitter's data and one successful run of the emitter** with reset and reuse:
    the emitter accepts every declaration of the counted program in `progR` (`compBR`), the function of
    the module at each symbol of the table `tableR` of the reuse development is `inlineDec` of the table's function,
    and the module has the `pg_inc` and the `pg_dec` of the knot. -/
theorem emit_linkR {e : FVarId} {ds : List (Decl .impure)} {K : Kd} (hX : cntOf e root ds K = X)
    (h : cntGate root X = true) {C : Compiled} (hC : emitR e root ds K = .ok C) :
    compBR X.dr X.ss = true ∧
    (∀ q ∈ tableR X.dr X.ss (X.Cs root) (X.Bs root),
      C.module.funcs.find? (fun fn => sym fn.name == q.1) = some (inlineDec q.2)) ∧
    incFnLit ∈ C.module.funcs ∧ decFnNLit ∈ C.module.funcs := (emit_linkRC hX h hC).1

end PureVeir.Proof.RcRlink
