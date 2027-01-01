module

public import PureVeir.Proof.Gate.Move
public import PureVeir.Proof.Gate.Reuse
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The masked resets and the marked tail calls keep the ownership check

`Rm Y c c'`: `c'` is `c` with some blocks `let z := proj[i] x; inc z 1; …; reset x` replaced by the
projections and the masked reset (`RCB.rmCode`), and some calls before a `return` marked by an `inc` of `0`
references (`RCB.markTail`).

`ownB_rm`: if the ownership check accepts `c`, it accepts `c'`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Bor (takeL takeL_sound rdB pfT stepO lbC initK)
open PureVeir.Proof.RcMain.Live.Reu (Sp spOf rdV stepZ zsOf resetO reuseO isObjTy ownB JCtx ctxK)

variable {Cs Bs : List Name} {Pg : IProg} {F : Name → List Bool} {Y : List FVarId} {sp : Name → Option Sp}
  {Γ : TEnv} {O V : List FVarId} {W : List (FVarId × Nat)} {Z : List (FVarId × FVarId × Nat)} {K : JCtx}
  {σ δ : Nat}

/-! ## Blocks -/

/-- A projection with the flags of its increment. -/
abbrev PB := LetDecl .impure × Bool × Bool

/-- The projections, each with its increment. -/
def blkI : List PB → Code .impure → Code .impure
  | [], k => k
  | (d, cc, pp) :: l, k => .let d (.inc d.fvarId 1 cc pp (blkI l k) rfl)

/-- The projections alone. -/
def blkP : List PB → Code .impure → Code .impure
  | [], k => k
  | (d, _, _) :: l, k => .let d (blkP l k)

/-- The projections of the block read the fields `is` of `x`. -/
def PRel (x : FVarId) (l : List PB) (is : List Nat) : Prop :=
  ListRel (fun e i => ∃ h, e.1.value = .oproj i x h) l is

/-- The reset `d` with the mask `M`. -/
def maskD (d : LetDecl .impure) (n M : Nat) (args : Array (Arg .impure)) : LetDecl .impure :=
  { d with value := .fap (RCB.resetMName n M) args }

/-- `c'` is `c` with masked resets and marked tail calls. -/
inductive Rm (Y : List FVarId) : Code .impure → Code .impure → Prop
  | refl (c : Code .impure) : Rm Y c c
  | trans {a b c : Code .impure} : Rm Y a b → Rm Y b c → Rm Y a c
  | «let» (d : LetDecl .impure) (k k' : Code .impure) :
      (RC.initHdr d.value = none ∨ ∀ x N cc pp k₀ h, k ≠ .inc x N cc pp k₀ h) → Rm Y k k' →
      Rm Y (.let d k) (.let d k')
  | letInc (d : LetDecl .impure) (x : FVarId) (N : Nat) (cc pp : Bool) (k k' : Code .impure)
      (h : Purity.impure = .impure) : Rm Y k k' → Rm Y (.let d (.inc x N cc pp k h)) (.let d (.inc x N cc pp k' h))
  | inc (x : FVarId) (N : Nat) (cc pp : Bool) (k k' : Code .impure) (h : Purity.impure = .impure) :
      Rm Y k k' → Rm Y (.inc x N cc pp k h) (.inc x N cc pp k' h)
  | dec (x : FVarId) (N : Nat) (cc pp : Bool) (o : Option Nat) (k k' : Code .impure)
      (h : Purity.impure = .impure) : Rm Y k k' → Rm Y (.dec x N cc pp o k h) (.dec x N cc pp o k' h)
  | jp (d : FunDecl .impure) (b' k k' : Code .impure) : Rm Y d.value b' → Rm Y k k' →
      Rm Y (.jp d k) (.jp (RC.funWith d b') k')
  | cases (cs : Cases .impure) (G : Alt .impure → Code .impure) :
      (∀ a ∈ cs.alts.toList, Rm Y a.getCode (G a)) → Rm Y (.cases cs) (.cases (mapAlts G cs))
  | uset (x : FVarId) (i : Nat) (y : FVarId) (k k' : Code .impure) (h : Purity.impure = .impure) : Rm Y k k' →
      Rm Y (.uset x i y k h) (.uset x i y k' h)
  | sset (x : FVarId) (i off : Nat) (y : FVarId) (ty : Expr) (k k' : Code .impure)
      (h : Purity.impure = .impure) : Rm Y k k' → Rm Y (.sset x i off y ty k h) (.sset x i off y ty k' h)
  | mask (l : List PB) (is : List Nat) (d : LetDecl .impure) (k : Code .impure) (n M : Nat) (x : FVarId)
      (args : Array (Arg .impure)) (ha : args.toList = [.fvar x]) :
      l ≠ [] → PRel x l is → is.Nodup → (∀ i ∈ is, i < n) → (∀ i, M.testBit i = decide (i ∈ is)) →
      d.value = .fap (RCB.resetName n) args → (x ∈ Y → ∃ e ∈ l, e.1.fvarId = x) →
      Rm Y (blkI l (.let d k)) (blkP l (.let (maskD d n M args) k))
  | tail (d : LetDecl .impure) (x : FVarId) (f : Name) (args : Array (Arg .impure)) : d.value = .fap f args →
      Rm Y (.let d (.return x)) (.let d (RC.mkInc x 0 (.return x)))

theorem Rm.inc_inv {c c' : Code .impure} (h : Rm Y c c') : ∀ {x : FVarId} {N : Nat} {cc pp : Bool}
    {k : Code .impure} {hh : Purity.impure = .impure}, c = .inc x N cc pp k hh →
    ∃ k', c' = .inc x N cc pp k' hh ∧ Rm Y k k' := by
  induction h with
  | refl c => intro x N cc pp k hh e; exact ⟨k, e, .refl _⟩
  | trans _ _ ih1 ih2 =>
    intro x N cc pp k hh e
    obtain ⟨k1, e1, h1⟩ := ih1 e
    obtain ⟨k2, e2, h2⟩ := ih2 e1
    exact ⟨k2, e2, h1.trans h2⟩
  | inc x N cc pp k k' hh h => intro _ _ _ _ _ _ e; cases e; exact ⟨k', rfl, h⟩
  | mask l =>
    intro _ _ _ _ _ _ e
    match l, e with
    | [], e => cases e
    | (d, cc, pp) :: l, e => cases e
  | _ => intro _ _ _ _ _ _ e; cases e

/-- A `let` before related code. -/
theorem Rm.let' (d : LetDecl .impure) {k k' : Code .impure} (h : Rm Y k k') : Rm Y (.let d k) (.let d k') := by
  by_cases hk : ∃ x N cc pp k₀ hh, k = .inc x N cc pp k₀ hh
  · obtain ⟨x, N, cc, pp, k₀, hh, rfl⟩ := hk
    obtain ⟨k1, rfl, h1⟩ := h.inc_inv rfl
    exact .letInc _ _ _ _ _ _ _ _ h1
  · exact .let _ _ _ (.inr fun x N cc pp k₀ hh e => hk ⟨x, N, cc, pp, k₀, hh, e⟩) h

theorem Rm.jpk (d : FunDecl .impure) {k k' : Code .impure} (h : Rm Y k k') : Rm Y (.jp d k) (.jp d k') := by
  have : RC.funWith d d.value = d := by cases d; rfl
  have h1 := Rm.jp d d.value k k' (.refl _) h
  rwa [this] at h1

/-! ## What the relation keeps -/

theorem Rm.lb {c c' : Code .impure} (h : Rm Y c c') : lbC c = lbC c' := by
  induction h with
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | inc _ _ _ _ _ _ _ _ ih | dec _ _ _ _ _ _ _ _ _ ih => simpa only [lbC] using ih
  | mask l _ _ _ _ _ _ _ _ hl =>
    match l, hl with
    | (d, cc, pp) :: l, _ => rfl
  | _ => rfl

theorem fv_blk {k k' : Code .impure} {J J' : FVarId → List FVarId}
    (hk : ∀ z, z ∈ RC.fv J k ↔ z ∈ RC.fv J' k') : ∀ (l : List PB) (z : FVarId),
    z ∈ RC.fv J (blkI l k) ↔ z ∈ RC.fv J' (blkP l k')
  | [], z => hk z
  | (d, cc, pp) :: l, z => by
    rw [blkI, blkP, mem_fv_let, mem_fv_let, RC.fv, List.mem_cons, ← fv_blk hk l z]
    grind

/-- The free variables are the same. -/
theorem Rm.fv {c c' : Code .impure} (h : Rm Y c c') : ∀ {J J' : FVarId → List FVarId}, (∀ j z, z ∈ J j ↔ z ∈ J' j) →
    ∀ z, z ∈ RC.fv J c ↔ z ∈ RC.fv J' c' := by
  have mono : ∀ (c : Code .impure) {J J' : FVarId → List FVarId}, (∀ j z, z ∈ J j ↔ z ∈ J' j) →
      ∀ z, z ∈ RC.fv J c ↔ z ∈ RC.fv J' c := fun c J J' hJ z =>
    ⟨fv_mono c _ _ (fun j z => (hJ j z).1) z, fv_mono c _ _ (fun j z => (hJ j z).2) z⟩
  induction h with
  | refl c => intro J J' hJ z; exact mono c hJ z
  | trans _ _ ih1 ih2 => intro J J' hJ z; exact (ih1 (fun _ _ => Iff.rfl) z).trans (ih2 hJ z)
  | «let» d k k' _ _ ih => intro J J' hJ z; rw [mem_fv_let, mem_fv_let, ih hJ z]
  | letInc d x N cc pp k k' _ _ ih =>
    intro J J' hJ z; rw [mem_fv_let, mem_fv_let, RC.fv, RC.fv, List.mem_cons, List.mem_cons, ih hJ z]
  | inc x N cc pp k k' _ _ ih => intro J J' hJ z; rw [RC.fv, RC.fv, List.mem_cons, List.mem_cons, ih hJ z]
  | dec x N cc pp o k k' _ _ ih => intro J J' hJ z; rw [RC.fv, RC.fv, List.mem_cons, List.mem_cons, ih hJ z]
  | uset x i y k k' _ _ ih | sset x i off y ty k k' _ _ ih =>
    intro J J' hJ z; rw [RC.fv, RC.fv, List.mem_cons, List.mem_cons, List.mem_cons, List.mem_cons, ih hJ z]
  | jp d b' k k' _ _ ihb ihk =>
    intro J J' hJ z
    have e1 : (RC.funWith d b').fvarId = d.fvarId := by cases d; rfl
    have e2 : jpParams (RC.funWith d b') = jpParams d := by cases d; rfl
    rw [fv_jp, fv_jp]
    refine ihk (fun j z => ?_) z
    rw [e1]
    split
    · rw [mem_bodyFV, mem_bodyFV, e2, RCPass.funWith_value, ihb hJ z]
    · exact hJ j z
  | cases cs G _ ih =>
    intro J J' hJ z
    rw [mem_fv_cases, mem_fv_cases, mapAlts_discr]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨a, ha, h⟩
      exact ⟨_, mem_mapAlts.2 ⟨a, ha, rfl⟩, by rw [RCPass.altWith_getCode]; exact (ih a ha hJ z).1 h⟩
    · rintro ⟨a', ha', h⟩
      obtain ⟨a, ha, rfl⟩ := mem_mapAlts.1 ha'
      rw [RCPass.altWith_getCode] at h
      exact ⟨a, ha, (ih a ha hJ z).2 h⟩
  | mask l is d k n M x args ha _ _ _ _ _ hv =>
    intro J J' hJ z
    refine fv_blk (fun z => ?_) l z
    rw [mem_fv_let, mem_fv_let, mono k hJ z, hv]
    rfl
  | tail d x f args _ =>
    intro J J' hJ z
    unfold RC.mkInc
    rw [mem_fv_let, mem_fv_let, RC.fv, RC.fv, RC.fv]
    simp

/-! ## The projections known to the check -/

/-- The projections of the block that are done, the last one first, before older ones `Z₀`. -/
def zOf (x : FVarId) (pr : List (FVarId × Nat)) (Z₀ : List (FVarId × FVarId × Nat)) :
    List (FVarId × FVarId × Nat) := pr.map (fun p => (p.1, x, p.2)) ++ Z₀

/-- The variable of the field `i`. -/
def gOf (pr : List (FVarId × Nat)) (i : Nat) : FVarId := ((pr.find? (·.2 == i)).map Prod.fst).getD default

theorem gOf_find {x : FVarId} {Z₀ : List (FVarId × FVarId × Nat)} {i : Nat} :
    ∀ {pr : List (FVarId × Nat)}, (∀ p ∈ pr, p.1 ∈ V) → i ∈ pr.map Prod.snd →
      (zOf x pr Z₀).find? (fun t => t.2.1 == x && t.2.2 == i && V.contains t.1) = some (gOf pr i, x, i)
  | [], _, h => by cases h
  | p :: pr, hV, h => by
    unfold zOf gOf
    rw [List.map_cons, List.cons_append, List.find?_cons, List.find?_cons]
    by_cases e : p.2 = i
    · subst e
      simp [hV p List.mem_cons_self]
    · have e' : (p.2 == i) = false := by simpa using e
      simp only [e', Bool.and_false, Bool.false_and]
      have := gOf_find (x := x) (Z₀ := Z₀) (fun q hq => hV q (List.mem_cons_of_mem _ hq))
        ((List.mem_cons.1 h).resolve_left fun h => e h.symm)
      unfold zOf gOf at this
      exact this

theorem zsOf_zOf {x : FVarId} {Z₀ : List (FVarId × FVarId × Nat)} {pr : List (FVarId × Nat)}
    (hV : ∀ p ∈ pr, p.1 ∈ V) : ∀ (js : List Nat), (∀ j ∈ js, j ∈ pr.map Prod.snd) →
    zsOf (zOf x pr Z₀) V x js = some (js.map (gOf pr))
  | [], _ => rfl
  | j :: js, h => by
    rw [zsOf, gOf_find hV (h j List.mem_cons_self), zsOf_zOf hV js fun i hi => h i (List.mem_cons_of_mem _ hi)]
    rfl

theorem map_gOf : ∀ {pr : List (FVarId × Nat)}, (pr.map Prod.snd).Nodup →
    (pr.map Prod.snd).map (gOf pr) = pr.map Prod.fst
  | [], _ => rfl
  | p :: pr, h => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.map_cons, List.map_cons, List.map_cons, ← map_gOf h.2]
    congr 1
    · simp [gOf]
    · refine List.map_congr_left fun i hi => ?_
      have : (p.2 == i) = false := by
        simp only [beq_eq_false_iff_ne]; rintro rfl; exact h.1 hi
      simp only [gOf, List.find?_cons, this]

/-- The variables of the projections known to the check are in scope. -/
def ZI (Γ : TEnv) (Z : List (FVarId × FVarId × Nat)) : Prop :=
  ∀ t ∈ Z, Γ.find t.1 ≠ none ∧ Γ.find t.2.1 ≠ none

theorem find_cons_ne {y x : FVarId} {t : RTy} (h : Γ.find x ≠ none) : TEnv.find ((y, t) :: Γ) x ≠ none := by
  rw [TEnv.find_cons]; split
  · simp
  · exact h

theorem ZI.stepZ (h : ZI Γ Z) {y : FVarId} {t : RTy} {v : LetValue .impure}
    (hv : ∀ i x hh, v = .oproj i x hh → Γ.find x ≠ none) : ZI ((y, t) :: Γ) (stepZ Y O Z y v) := by
  unfold Live.Reu.stepZ
  split
  · rename_i i x hh
    split
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨by rw [TEnv.find_cons]; simp, find_cons_ne (hv i x hh rfl)⟩
      · exact ⟨find_cons_ne (h q hq).1, find_cons_ne (h q hq).2⟩
    · intro q hq; cases hq
  · intro q hq; cases hq

/-! ## The check at the instructions of a block -/

theorem ownB_oproj {d : LetDecl .impure} {k : Code .impure} {i : Nat} {x : FVarId}
    (hv : ∃ h, d.value = .oproj i x h) :
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (.let d k) = true ↔
      Γ.find x = some .obj ∧ rtyOf d.type = .ok .obj ∧ Γ.find d.fvarId = none ∧ d.fvarId ∉ O ∧ d.fvarId ∉ V ∧
      d.fvarId ∉ W.map Prod.fst ∧ rdB Y O V x = true ∧ (d.fvarId ∈ Y → x ∈ Y) ∧ δ ≤ σ + 1 ∧
      ownB Pg F Cs Bs sp Y K ((d.fvarId, .obj) :: Γ) O (d.fvarId :: V) W (stepZ Y O Z d.fvarId d.value) (σ + 1) δ k
        = true := by
  obtain ⟨h, hv⟩ := hv
  rw [ownB]
  simp only [hv, spOf, letT, stepO, rdV, RC.initHdr]
  by_cases hx : Γ.find x = some .obj
  · rw [if_pos hx]
    cases hty : rtyOf d.type with
    | error e => simp
    | ok t =>
      by_cases hc : (rdB Y O V x && (!Y.contains d.fvarId || Y.contains x)) = true
      · rw [if_pos hc]
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc ⊢
        have h2 : d.fvarId ∈ Y → x ∈ Y := fun h1 => by
          rcases hc.2 with h3 | h3
          · rw [List.contains_iff_mem.2 h1] at h3; cases h3
          · exact List.contains_iff_mem.1 h3
        constructor
        · rintro ⟨⟨⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩, -⟩, h8, h9⟩
          exact ⟨hx, by rw [← h3], h4, by simpa using h5, by simpa using h6, by simpa using h7, hc.1, h2, h8, h9⟩
        · rintro ⟨-, h3, h4, h5, h6, h7, -, -, h8, h9⟩
          cases h3
          exact ⟨⟨⟨⟨⟨⟨rfl, h4⟩, contains_false h5⟩, contains_false h6⟩, contains_false h7⟩, trivial⟩, h8, h9⟩
      · rw [if_neg hc]
        simp only [Bool.and_false, Bool.false_eq_true, false_iff]
        rintro ⟨-, -, -, -, -, -, h3, h4, -⟩
        refine hc ?_
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
        refine ⟨h3, ?_⟩
        by_cases h5 : d.fvarId ∈ Y
        · exact .inr (List.contains_iff_mem.2 (h4 h5))
        · exact .inl (contains_false h5)
  · rw [if_neg hx]
    simp [hx]

theorem ownB_inc_iff {x : FVarId} {N : Nat} {cc pp : Bool} {k : Code .impure} {h : Purity.impure = .impure} :
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (.inc x N cc pp k h) = true ↔
      Γ.find x = some .obj ∧ rdB Y O V x = true ∧ (!cc && pp) = false ∧ N + δ ≤ σ + lbC k ∧
      ownB Pg F Cs Bs sp Y K Γ (List.replicate N x ++ O) V W [] σ (δ + N) k = true := by
  rw [ownB]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc]

/-- The names of the reset functions and their masked forms are known to the check. -/
structure RMOK (Pg : IProg) (sp : Name → Option Sp) : Prop where
  reset : ∀ n, sp (RCB.resetName n) = some (.reset n 0)
  resetM : ∀ n M, sp (RCB.resetMName n M) = some (.reset n M)
  sig : ∀ n M, sigO Pg (RCB.resetMName n M) = some 1

/-- What the check demands of a reset. -/
theorem ownB_reset_inv {d : LetDecl .impure} {k : Code .impure} {f : Name} {args : Array (Arg .impure)} {n : Nat}
    {x : FVarId} (hv : d.value = .fap f args) (ha : args.toList = [.fvar x]) (hs : sp f = some (.reset n 0))
    (h : ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (.let d k) = true) :
    isObjTy d.type = true ∧ Γ.find x = some .obj ∧ Γ.find d.fvarId = none ∧ d.fvarId ∉ O ∧ d.fvarId ∉ V ∧
      d.fvarId ∉ Y ∧ d.fvarId ∉ W.map Prod.fst ∧ 0 < n ∧ δ ≤ σ + 1 ∧ ∃ O₁, O.Perm (x :: O₁) ∧
      ownB Pg F Cs Bs sp Y K ((d.fvarId, .obj) :: Γ) O₁ [] ((d.fvarId, n) :: W) [] (σ + 1) δ k = true := by
  rw [ownB] at h
  have hsp : spOf sp d.value = some (.reset n 0) := by rw [hv]; exact hs
  rw [hsp] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hty, h⟩ := h
  split at h
  · rename_i O' zs hr
    obtain ⟨g, y, fd, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := Live.Reu.resetO_sound hr
    rw [hv] at e
    cases e
    obtain rfl : y = x := by simpa using ha
    have h0 : (List.range n).filter (Nat.testBit 0) = [] := by simp [List.filter_eq_nil_iff]
    rw [h0] at h9
    cases h9
    exact ⟨hty, h2, h3, h4, h5, h6, h7, h10, by simpa using h11, O', h8, by simpa using h⟩
  · cases h

theorem ownB_blk_mem {x : FVarId} {d : LetDecl .impure} {k : Code .impure} {n : Nat} {f : Name}
    {args : Array (Arg .impure)} (hv : d.value = .fap f args) (ha : args.toList = [.fvar x])
    (hs : sp f = some (.reset n 0)) : ∀ {l : List PB} {is : List Nat}, PRel x l is →
    ∀ {Γ : TEnv} {O V : List FVarId} {Z : List (FVarId × FVarId × Nat)} {σ δ : Nat}, Γ.find x = some .obj →
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (blkI l (.let d k)) = true → x ∈ O ∧ ∀ e ∈ l, e.1.fvarId ≠ x := by
  intro l is hl
  induction hl with
  | nil =>
    intro Γ O V Z σ δ hx h
    obtain ⟨-, -, -, -, -, -, -, -, -, O₁, h1, -⟩ := ownB_reset_inv hv ha hs h
    exact ⟨h1.symm.subset List.mem_cons_self, by simp⟩
  | cons he _ ih =>
    rename_i e i l is _
    obtain ⟨d₀, cc, pp⟩ := e
    intro Γ O V Z σ δ hx h
    obtain ⟨-, -, h1, -, -, -, -, -, -, h2⟩ := (ownB_oproj he).1 h
    obtain ⟨-, -, -, -, h3⟩ := ownB_inc_iff.1 h2
    have hne : d₀.fvarId ≠ x := by rintro rfl; rw [h1] at hx; cases hx
    obtain ⟨h4, h5⟩ := ih (by rw [TEnv.find_cons, if_neg (by simpa using hne)]; exact hx) h3
    refine ⟨?_, List.forall_mem_cons.2 ⟨hne, h5⟩⟩
    rcases List.mem_append.1 h4 with h4 | h4
    · exact absurd (List.eq_of_mem_replicate h4) (Ne.symm hne)
    · exact h4

/-- **A block with a reset, and the projections with the masked reset.** -/
theorem ownB_blk (hR : RMOK Pg sp) {x : FVarId} {d : LetDecl .impure} {k : Code .impure} {n M : Nat}
    {args : Array (Arg .impure)} (hv : d.value = .fap (RCB.resetName n) args) (ha : args.toList = [.fvar x])
    (hxY : x ∉ Y) {Z₀ : List (FVarId × FVarId × Nat)} : ∀ {l : List PB} {is : List Nat}, PRel x l is →
    ∀ {Γ : TEnv} {O V : List FVarId} {Zo : List (FVarId × FVarId × Nat)} {σ δ : Nat} {pr : List (FVarId × Nat)},
    (pr.map Prod.snd ++ is).Nodup → (∀ i ∈ pr.map Prod.snd ++ is, i < n) →
    (∀ i, M.testBit i = decide (i ∈ pr.map Prod.snd ++ is)) → x ∈ O → ZI Γ (zOf x pr Z₀) → (∀ p ∈ pr, p.1 ∈ V) →
    ownB Pg F Cs Bs sp Y K Γ (pr.map Prod.fst ++ O) V W Zo σ (δ + pr.length) (blkI l (.let d k)) = true →
    ownB Pg F Cs Bs sp Y K Γ O V W (zOf x pr Z₀) σ δ (blkP l (.let (maskD d n M args) k)) = true := by
  intro l is hl
  induction hl with
  | nil =>
    intro Γ O V Zo σ δ pr hnd hlt hM hxO hZ hV h
    rw [List.append_nil] at hnd hlt hM
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, O₁, h10, h11⟩ := ownB_reset_inv hv ha (hR.reset n) h
    have hbits : ((List.range n).filter M.testBit).Perm (pr.map Prod.snd) :=
      (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hnd).2 fun i => by
        rw [List.mem_filter, List.mem_range, hM, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hlt i h, h⟩⟩
    have hz := zsOf_zOf (x := x) (Z₀ := Z₀) hV ((List.range n).filter M.testBit) fun j hj => hbits.subset hj
    have hzp : (((List.range n).filter M.testBit).map (gOf pr)).Perm (pr.map Prod.fst) :=
      (hbits.map _).trans (.of_eq (map_gOf hnd))
    have hlen : (((List.range n).filter M.testBit).map (gOf pr)).length = pr.length := by
      rw [hzp.length_eq, List.length_map]
    have h4' : d.fvarId ∉ O := fun h => h4 (List.mem_append_right _ h)
    have ht : takeL [x] O = some (O.erase x) := by simp [takeL, hxO]
    have hr : resetO Pg Y Γ O V W (zOf x pr Z₀) σ δ n M d.fvarId (.fap (RCB.resetMName n M) args) =
        some (O.erase x, ((List.range n).filter M.testBit).map (gOf pr)) := by
      unfold resetO
      simp only [ha, ht, hz]
      rw [if_pos]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', hlen]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨hR.sig n M, h2⟩, h3⟩, contains_false h4'⟩, contains_false h5⟩, contains_false h6⟩,
        contains_false h7⟩, h8⟩, by omega⟩
    rw [blkP, ownB]
    have hsp : spOf sp (maskD d n M args).value = some (.reset n M) := hR.resetM n M
    rw [hsp]
    simp only [Bool.and_eq_true]
    refine ⟨h1, ?_⟩
    rw [show resetO Pg Y Γ O V W (zOf x pr Z₀) σ δ n M (maskD d n M args).fvarId (maskD d n M args).value = _ from hr]
    dsimp only
    rw [hlen]
    refine ownB_move k (KP.refl _) ?_ (by omega) h11
    have e1 : (x :: O₁).Perm (x :: (pr.map Prod.fst ++ O.erase x)) :=
      h10.symm.trans (((List.perm_cons_erase hxO).append_left _).trans List.perm_middle)
    exact e1.cons_inv.trans (hzp.symm.append_right _)
  | cons he _ ih =>
    rename_i e i l is _
    obtain ⟨d₀, cc, pp⟩ := e
    intro Γ O V Zo σ δ pr hnd hlt hM hxO hZ hV h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := (ownB_oproj he).1 h
    obtain ⟨-, -, -, -, h11⟩ := ownB_inc_iff.1 h10
    have hzY : d₀.fvarId ∉ Y := fun h => hxY (h8 h)
    have hp : (pr.map Prod.snd ++ i :: is).Perm (((d₀.fvarId, i) :: pr).map Prod.snd ++ is) := List.perm_middle
    rw [blkP]
    refine (ownB_oproj he).2 ⟨h1, h2, h3, fun h => h4 (List.mem_append_right _ h), h5, h6, ?_, h8, by omega, ?_⟩
    · unfold rdB; rw [List.contains_iff_mem.2 hxO]; rfl
    · have hst : stepZ Y O (zOf x pr Z₀) d₀.fvarId d₀.value = zOf x ((d₀.fvarId, i) :: pr) Z₀ := by
        obtain ⟨hh, he⟩ := he
        rw [show d₀.value = _ from he]
        unfold stepZ
        dsimp only
        rw [if_pos]
        · rfl
        · simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, Bool.not_eq_true']
          refine ⟨⟨List.contains_iff_mem.2 hxO, contains_false hzY⟩, fun t ht => ⟨?_, ?_⟩⟩
          · intro e; exact (hZ t ht).1 (e ▸ h3)
          · intro e; exact (hZ t ht).2 (e ▸ h3)
      rw [hst]
      refine ih (Zo := []) (hp.nodup_iff.1 hnd) (fun j hj => hlt j (hp.symm.subset hj))
        (fun j => by rw [hM j, decide_eq_decide]; exact hp.mem_iff) hxO ?_ ?_ ?_
      · intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact ⟨by rw [TEnv.find_cons]; simp, find_cons_ne (by rw [h1]; simp)⟩
        · exact ⟨find_cons_ne (hZ t ht).1, find_cons_ne (hZ t ht).2⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hV p hp)
      · exact h11

/-! ## The relation keeps the check -/

theorem ownB_zero {x : FVarId} (hδ : δ ≤ σ) (h : ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (.return x) = true) :
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (RC.mkInc x 0 (.return x)) = true := by
  unfold RC.mkInc
  rw [ownB] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, rfl⟩, rfl⟩ := h
  refine ownB_inc_iff.2 ⟨h1, by simp [rdB], rfl, by simp [lbC, hδ], ?_⟩
  rw [ownB]; simp [h1]

/-- **The check accepts the related code.** -/
theorem ownB_rm (hR : RMOK Pg sp) {c c' : Code .impure} (h : Rm Y c c') : ∀ {K : JCtx} {Γ : TEnv}
    {O V : List FVarId} {W : List (FVarId × Nat)} {Z : List (FVarId × FVarId × Nat)} {σ δ : Nat}, ZI Γ Z →
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ c = true → ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ c' = true := by
  have nil : ∀ {Γ : TEnv}, ZI Γ [] := fun t ht => by cases ht
  -- a `let`: the rest is checked in one of the states that `ownB` computes
  have step : ∀ {d : LetDecl .impure} {k k' : Code .impure},
      (RC.initHdr d.value = none ∨ ∀ x N cc pp k₀ h, k ≠ .inc x N cc pp k₀ h) →
      (∀ {K : JCtx} {Γ : TEnv} {O V : List FVarId} {W : List (FVarId × Nat)} {Z : List (FVarId × FVarId × Nat)}
        {σ δ : Nat}, ZI Γ Z → δ ≤ σ →
        ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ k = true → ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ k' = true) →
      ∀ {K : JCtx} {Γ : TEnv} {O V : List FVarId} {W : List (FVarId × Nat)} {Z : List (FVarId × FVarId × Nat)}
        {σ δ : Nat}, ZI Γ Z → ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (.let d k) = true →
        ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (.let d k') = true := by
    intro d k k' hk ih K Γ O V W Z σ δ hZ h
    rw [ownB] at h ⊢
    split at h
    · simp only [Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      split at h2
      · rename_i O₁ zs hr
        have := (resetO_perm (.refl O) rfl hr).1
        exact ih nil (by omega) h2
      · cases h2
    · simp only [Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      split at h2
      · rename_i O₁ W₁ hr
        obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h14⟩ := Live.Reu.reuseO_sound hr
        exact ih nil h14 h2
      · cases h2
    · split at h
      · rename_i t t' ht ht'
        simp only [Bool.and_eq_true] at h ⊢
        refine ⟨h.1, ?_⟩
        have h5 := h.2
        have hZ' : ZI ((d.fvarId, t) :: Γ) (stepZ Y O Z d.fvarId d.value) := hZ.stepZ fun i x hh e => by
          rw [e] at ht
          simp only [letT] at ht
          split at ht
          · rename_i h1; rw [h1]; simp
          · cases ht
        split at h5
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h5 ⊢
          refine ⟨h5.1, ?_⟩
          have h6 := h5.2
          split at h6
          · rename_i w hw
            split at h6
            · rename_i x N cc pp k₀ hh
              rcases hk with hk | hk
              · rw [hk] at hw; cases hw
              · exact absurd rfl (hk x N cc pp k₀ hh)
            · cases h6
          · exact ih hZ' h5.1 h6
        · cases h5
      · cases h
  induction h with
  | refl c => intro K Γ O V W Z σ δ _ h; exact h
  | trans _ _ ih1 ih2 => intro K Γ O V W Z σ δ hZ h; exact ih2 hZ (ih1 hZ h)
  | «let» d k k' hk _ ih => intro K Γ O V W Z σ δ hZ h; exact step hk (fun hZ _ => ih hZ) hZ h
  | tail d x f args hv =>
    intro K Γ O V W Z σ δ hZ h
    exact step (.inl (by rw [hv]; rfl)) (fun _ hδ => ownB_zero hδ) hZ h
  | letInc d x N cc pp k k' hh hk ih =>
    intro K Γ O V W Z σ δ hZ h
    by_cases hi : RC.initHdr d.value = none
    · refine step (.inl hi) (fun {K Γ O V W Z σ δ} _ _ h => ?_) hZ h
      obtain ⟨h1, h2, h3, h4, h5⟩ := ownB_inc_iff.1 h
      exact ownB_inc_iff.2 ⟨h1, h2, h3, by rw [← hk.lb]; exact h4, ih nil h5⟩
    · have hsp : spOf sp d.value = none := by
        cases hv : d.value with
        | fap f args => rw [hv] at hi; exact absurd rfl hi
        | _ => rfl
      have hZ' : ∀ t, ZI ((d.fvarId, t) :: Γ) (stepZ Y O Z d.fvarId d.value) := fun t =>
        hZ.stepZ fun i x hh e => by rw [e] at hi; exact absurd rfl hi
      rw [ownB, hsp] at h ⊢
      dsimp only at h ⊢
      split at h
      · simp only [Bool.and_eq_true] at h ⊢
        refine ⟨h.1, ?_⟩
        have h5 := h.2
        split at h5
        · simp only [Bool.and_eq_true] at h5 ⊢
          refine ⟨h5.1, ?_⟩
          have h6 := h5.2
          split at h6
          · simp only [Bool.and_eq_true] at h6 ⊢
            exact ⟨h6.1, ih (hZ' _) h6.2⟩
          · rename_i hw; exact absurd hw hi
        · cases h5
      · cases h
  | inc x N cc pp k k' hh hk ih =>
    intro K Γ O V W Z σ δ _ h
    obtain ⟨h1, h2, h3, h4, h5⟩ := ownB_inc_iff.1 h
    exact ownB_inc_iff.2 ⟨h1, h2, h3, by rw [← hk.lb]; exact h4, ih nil h5⟩
  | dec x N cc pp o k k' hh _ ih =>
    intro K Γ O V W Z σ δ _ h
    rw [ownB] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    split at h2
    · simp only [Bool.and_eq_true] at h2 ⊢
      exact ⟨h2.1, ih nil h2.2⟩
    · split at h2
      · exact ih nil h2
      · cases h2
  | jp d b' k k' hb _ ihb ihk =>
    intro K Γ O V W Z σ δ _ h
    have e1 : (RC.funWith d b').fvarId = d.fvarId := by cases d; rfl
    have e2 : jpParams (RC.funWith d b') = jpParams d := by cases d; rfl
    have e3 : (RC.funWith d b').params = d.params := by cases d; rfl
    have hfv : ∀ x, (RC.fv (ctxK K).jpFV d.value).contains x = (RC.fv (ctxK K).jpFV b').contains x :=
      contains_congr (hb.fv fun _ _ => Iff.rfl)
    rw [ownB] at h ⊢
    rw [e1, e2, e3, RCPass.funWith_value]
    simp only [hfv] at h
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, ihb nil h.1.2⟩, ihk nil h.2⟩
  | cases cs G _ ih =>
    intro K Γ O V W Z σ δ _ h
    rw [ownB] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨?_, List.all_eq_true.2 fun a' _ => ?_⟩
    · have ht : ∀ m, tagsB m (mapAlts G cs).alts.toList = tagsB m cs.alts.toList := by
        intro m
        unfold mapAlts
        rw [RCPass.updateAlts_alts, Array.toList_map]
        unfold tagsB
        rw [List.all_map]
        refine congrArg (fun f => List.all _ f) (funext fun a => ?_)
        simp only [Function.comp, Free.Bor.ctorTag_altWith]
      rw [mapAlts_discr]
      simp only [ht]
      exact h.1
    · obtain ⟨a', ha'⟩ := a'
      obtain ⟨a, ha, rfl⟩ := mem_mapAlts.1 (Array.mem_toList_iff.2 ha')
      rw [RCPass.altWith_getCode]
      exact ih a ha nil (List.all_eq_true.1 h.2 ⟨a, Array.mem_toList_iff.1 ha⟩
        (Array.mem_toList_iff.2 (Array.mem_attach _ _)))
  | uset => intro K Γ O V W Z σ δ _ h; simp [ownB] at h
  | sset => intro K Γ O V W Z σ δ _ h; simp [ownB] at h
  | mask l is d k n M x args ha hl hr hnd hlt hM hv hxY =>
    intro K Γ O V W Z σ δ hZ h
    have hx : Γ.find x = some .obj := by
      cases hr with
      | nil => exact absurd rfl hl
      | cons he _ =>
        rename_i e _ _ _ _
        obtain ⟨d₀, cc, pp⟩ := e
        exact ((ownB_oproj he).1 h).1
    obtain ⟨h1, h2⟩ := ownB_blk_mem hv ha (hR.reset n) hr hx h
    exact ownB_blk hR hv ha (fun h => let ⟨e, he, e'⟩ := hxY h; h2 e he e') (Z₀ := Z) (pr := []) hr
      (by simpa using hnd) (by simpa using hlt) (by simpa using hM) h1 hZ (by simp) h

/-! ## The passes -/

theorem rm_markTail (self : Name) : ∀ c : Code .impure, Rm Y c (RCB.markTail self c)
  | .let d k => by
    rw [RCB.markTail.eq_def]
    dsimp only
    split
    · rename_i f args _ x hv
      split
      · rename_i h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨-, rfl⟩ := h
        exact .tail d _ f args hv
      · refine Rm.let' d ?_
        rw [RCB.markTail] <;> first | exact .refl _ | simp
    · rw [if_neg (by simp)]; exact (rm_markTail self _).let' d
  | .jp d k => by rw [RCB.markTail]; exact .jp d _ _ _ (rm_markTail self d.value) (rm_markTail self k)
  | .cases cs => by
    rw [RCB.markTail, mapAlts_attach fun a => RCB.markTail self a.getCode]
    exact .cases cs _ fun a ha => rm_markTail self a.getCode
  | .uset x i y k h => by rw [RCB.markTail]; exact .uset _ _ _ _ _ _ (rm_markTail self k)
  | .sset x i off y ty k h => by rw [RCB.markTail]; exact .sset _ _ _ _ _ _ _ _ (rm_markTail self k)
  | .jmp _ _ => by rw [RCB.markTail] <;> first | exact .refl _ | simp
  | .return _ => by rw [RCB.markTail] <;> first | exact .refl _ | simp
  | .unreach _ => by rw [RCB.markTail] <;> first | exact .refl _ | simp
  | .inc .. => by rw [RCB.markTail] <;> first | exact .refl _ | simp
  | .dec .. => by rw [RCB.markTail] <;> first | exact .refl _ | simp
  | .oset .. => by rw [RCB.markTail] <;> first | exact .refl _ | simp
  | .setTag .. => by rw [RCB.markTail] <;> first | exact .refl _ | simp
  | .del .. => by rw [RCB.markTail] <;> first | exact .refl _ | simp
  | .fun _ _ h => by cases h
termination_by c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf <;> omega)
    | (have := sizeOf_value_lt d; simp_wf; omega)
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 ha); have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)

theorem Rm.attach : ∀ (ds : List (CodeDecl .impure)) {k k' : Code .impure}, Rm Y k k' →
    Rm Y (RCB.attachD ds k) (RCB.attachD ds k')
  | [], _, _, h => h
  | e :: ds, k, k', h => by
    rw [RCB.attachD, RCB.attachD]
    refine Rm.attach ds ?_
    unfold RCB.attach1
    split
    · exact h.let' _
    · exact h.jpk _
    · exact .inc _ _ _ _ _ _ _ h
    · exact .dec _ _ _ _ _ _ _ _ h
    · exact .uset _ _ _ _ _ _ h
    · exact .sset _ _ _ _ _ _ _ _ h
    · exact h

theorem attachD_append (a b : List (CodeDecl .impure)) (k : Code .impure) :
    RCB.attachD (a ++ b) k = RCB.attachD b (RCB.attachD a k) := by
  induction a generalizing k with
  | nil => rfl
  | cons e a ih => rw [List.cons_append, RCB.attachD, RCB.attachD, ih]

theorem blkI_append (l l' : List PB) (k : Code .impure) : blkI (l ++ l') k = blkI l (blkI l' k) := by
  induction l with
  | nil => rfl
  | cons e l ih => obtain ⟨d, cc, pp⟩ := e; rw [List.cons_append, blkI, blkI, ih]

theorem blkP_append (l l' : List PB) (k : Code .impure) : blkP (l ++ l') k = blkP l (blkP l' k) := by
  induction l with
  | nil => rfl
  | cons e l ih => obtain ⟨d, cc, pp⟩ := e; rw [List.cons_append, blkP, blkP, ih]

theorem Rm.blkP : ∀ (l : List PB) {k k' : Code .impure}, Rm Y k k' → Rm Y (Gate.blkP l k) (Gate.blkP l k')
  | [], _, _, h => h
  | (d, _, _) :: l, _, _, h => (Rm.blkP l h).let' d

/-- The variable that the last instruction before the code increments. -/
def lastInc : List (CodeDecl .impure) → Option FVarId
  | .inc z _ _ _ _ :: _ => some z
  | _ => none

theorem PRel.snoc {x : FVarId} {l : List PB} {is : List Nat} (h : PRel x l is) {e : PB} {i : Nat}
    (he : ∃ h, e.1.value = .oproj i x h) : PRel x (l ++ [e]) (is ++ [i]) := by
  induction h with
  | nil => exact .cons he .nil
  | cons h _ ih => exact .cons h ih

/-- **What `eraseProjInc` takes** is a block. -/
theorem eraseProjInc_spec (x : FVarId) (n : Nat) (ds : List (CodeDecl .impure)) (M : Nat) :
    ∃ (l : List PB) (is : List Nat), PRel x l is ∧ is.Nodup ∧ (∀ i ∈ is, i < n ∧ M.testBit i = false) ∧
      (∀ i, (RCB.eraseProjInc x n ds M).2.2.testBit i = (M.testBit i || decide (i ∈ is))) ∧
      (∀ k, RCB.attachD ds k = RCB.attachD (RCB.eraseProjInc x n ds M).1 (blkI l k)) ∧
      (∀ k, RCB.attachD ((RCB.eraseProjInc x n ds M).2.1 ++ (RCB.eraseProjInc x n ds M).1) k =
        RCB.attachD (RCB.eraseProjInc x n ds M).1 (blkP l k)) ∧
      (l = [] → (RCB.eraseProjInc x n ds M).2.2 = M) ∧
      (l ≠ [] → ∃ e ∈ l, lastInc ds = some e.1.fvarId) := by
  have triv : ∃ (l : List PB) (is : List Nat), PRel x l is ∧ is.Nodup ∧ (∀ i ∈ is, i < n ∧ M.testBit i = false) ∧
      (∀ i, M.testBit i = (M.testBit i || decide (i ∈ is))) ∧
      (∀ k, RCB.attachD ds k = RCB.attachD ds (blkI l k)) ∧
      (∀ k, RCB.attachD ([] ++ ds) k = RCB.attachD ds (blkP l k)) ∧ (l = [] → M = M) ∧
      (l ≠ [] → ∃ e ∈ l, lastInc ds = some e.1.fvarId) :=
    ⟨[], [], .nil, List.nodup_nil, by simp, by simp, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun h => absurd rfl h⟩
  rw [RCB.eraseProjInc.eq_def]
  split
  · rename_i z cc pp hh d ds₀
    split
    · rename_i i y h1 hv
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hc
        obtain ⟨⟨⟨rfl, rfl⟩, hi⟩, hb⟩ := hc
        obtain ⟨l, is, a1, a2, a3, a4, a5, a6, a7, a8⟩ := eraseProjInc_spec y n ds₀ (M ||| (1 <<< i))
        have hbit : ∀ j, (M ||| (1 <<< i)).testBit j = (M.testBit j || decide (i = j)) := fun j => by
          rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
        have hnot : i ∉ is := fun h => by have := (a3 i h).2; rw [hbit] at this; simp at this
        refine ⟨l ++ [(d, cc, pp)], is ++ [i], a1.snoc ⟨h1, hv⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨a2, by simp, fun a ha b hb e => ?_⟩
          rw [List.mem_singleton] at hb
          exact hnot (hb ▸ e ▸ ha)
        · intro j hj
          rcases List.mem_append.1 hj with hj | hj
          · have := (a3 j hj).2
            rw [hbit] at this
            exact ⟨(a3 j hj).1, (Bool.or_eq_false_iff.1 this).1⟩
          · rw [List.mem_singleton.1 hj]; exact ⟨hi, hb⟩
        · intro j
          dsimp only
          rw [a4, hbit, Bool.or_assoc]
          congr 1
          rw [Bool.eq_iff_iff]
          simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_append, List.mem_singleton]
          exact ⟨fun h => h.elim (fun h => .inr h.symm) .inl, fun h => h.elim .inr fun h => .inl h.symm⟩
        · intro k
          dsimp only
          rw [blkI_append, ← a5]
          rfl
        · intro k
          dsimp only
          rw [blkP_append, ← a6]
          rfl
        · intro h; simp at h
        · intro _
          exact ⟨(d, cc, pp), List.mem_append_right _ (List.mem_singleton.2 rfl), rfl⟩
      · exact triv
    · exact triv
  · exact triv
termination_by ds.length

/-- A reset of a borrowed variable comes directly after an increment of this variable (`p`: the variable that
    the instruction before increments). -/
def RB (Y : List FVarId) (p : Option FVarId) : Code .impure → Prop
  | .let d k => (∀ n args x, d.value = .fap (RCB.resetName n) args → args.toList = [.fvar x] → x ∈ Y → p = some x) ∧
      RB Y none k
  | .inc x _ _ _ k _ => RB Y (some x) k
  | .dec _ _ _ _ _ k _ => RB Y none k
  | .jp d k => RB Y none d.value ∧ RB Y none k
  | .cases cs => ∀ a : { a // a ∈ cs.alts }, RB Y none a.1.getCode
  | .uset _ _ _ k _ => RB Y none k
  | .sset _ _ _ _ _ k _ => RB Y none k
  | _ => True
termination_by c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf <;> omega)
    | (have := sizeOf_value_lt d; simp_wf; omega)
    | (have := Array.sizeOf_lt_of_mem a.2; have := Alt.sizeOf_getCode_lt a.1
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)
    | skip

/-- **`rmCode` masks resets.** -/
theorem rm_rmCode : ∀ (c : Code .impure) (ds : List (CodeDecl .impure)), RB Y (lastInc ds) c →
    Rm Y (RCB.attachD ds c) (RCB.rmCode ds c)
  | .let d k, ds, h => by
    rw [RB] at h
    have plain : Rm Y (RCB.attachD ds (.let d k)) (RCB.rmCode (.let d :: ds) k) := rm_rmCode k (.let d :: ds) h.2
    rw [RCB.rmCode]
    split
    · rename_i n args _ hv
      split
      · rename_i x ha
        dsimp only
        split
        · exact plain
        · rename_i hM
          obtain ⟨l, is, a1, a2, a3, a4, a5, a6, a7, a8⟩ := eraseProjInc_spec x n ds 0
          have hl : l ≠ [] := fun e => hM (by rw [a7 e]; rfl)
          rw [a5, a6]
          refine Rm.attach _ (.trans (.mask l is d k n _ x args ha hl a1 a2 (fun i hi => (a3 i hi).1)
            (fun i => by rw [a4]; simp) hv fun hx => ?_) (Rm.blkP l (Rm.let' _ (rm_rmCode k [] h.2))))
          obtain ⟨e, he, h1⟩ := a8 hl
          rw [h.1 n args x hv ha hx] at h1
          exact ⟨e, he, (Option.some.inj h1).symm⟩
      · exact plain
    · exact plain
  | .inc x n cc pp k _, ds, h => by
    rw [RB] at h; rw [RCB.rmCode]; exact rm_rmCode k (.inc x n cc pp :: ds) h
  | .dec x n cc pp o k _, ds, h => by
    rw [RB] at h; rw [RCB.rmCode]; exact rm_rmCode k (.dec x n cc pp o :: ds) h
  | .uset x i y k _, ds, h => by
    rw [RB] at h; rw [RCB.rmCode]; exact rm_rmCode k (.uset x i y :: ds) h
  | .sset x i off y ty k _, ds, h => by
    rw [RB] at h; rw [RCB.rmCode]; exact rm_rmCode k (.sset x i off y ty :: ds) h
  | .jp d k, ds, h => by
    rw [RB] at h
    rw [RCB.rmCode]
    refine .trans ?_ (rm_rmCode k (.jp (RC.funWith d (RCB.rmCode [] d.value)) :: ds) h.2)
    exact Rm.attach ds (.jp d _ _ _ (rm_rmCode d.value [] h.1) (.refl _))
  | .cases cs, ds, h => by
    rw [RB] at h
    rw [RCB.rmCode, mapAlts_attach fun a => RCB.rmCode [] a.getCode]
    exact Rm.attach ds (.cases cs _ fun a ha => rm_rmCode a.getCode [] (h ⟨a, Array.mem_toList_iff.1 ha⟩))
  | .jmp _ _, ds, _ => by rw [RCB.rmCode] <;> first | exact .refl _ | simp
  | .return _, ds, _ => by rw [RCB.rmCode] <;> first | exact .refl _ | simp
  | .unreach _, ds, _ => by rw [RCB.rmCode] <;> first | exact .refl _ | simp
  | .oset .., ds, _ => by rw [RCB.rmCode] <;> first | exact .refl _ | simp
  | .setTag .., ds, _ => by rw [RCB.rmCode] <;> first | exact .refl _ | simp
  | .del .., ds, _ => by rw [RCB.rmCode] <;> first | exact .refl _ | simp
  | .fun _ _ h, _, _ => by cases h
termination_by c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf <;> omega)
    | (have := sizeOf_value_lt d; simp_wf; omega)
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 ha); have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)

end PureVeir.Proof.RcMain.Gate
