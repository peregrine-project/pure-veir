module

public import PureVeir.Proof.RcRlink.Fwd
import all PureVeir.Proof.RcReuse.LinkB
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The computed check of the forward simulation

`fwdB fuel ds dr ss` compares each declaration of the source `ds` with the one of the counted program
`dr`, and carries what is known of variables (`Szs`), the tokens in scope and the resets that are allowed.
`fwdB_sound`: it gives `FSim ds dr ss`.
-/

@[expose] public section

namespace PureVeir.Proof.RcRlink

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcMain.Live.Reu

/-- The first argument of a reuse: a token in scope, or a constructor or a box. -/
def reuB (dr : List (Decl .impure)) (ss : List Sk) (Γ : Szs) (T : List FVarId) (ci : CtorInfo) (g : Name)
    (w : FVarId) : Bool :=
  (decide (skName (.reuse ci.cidx ci.size) = g) && decide (w ∈ T) && semOK dr ss (.reuse ci.cidx ci.size)) ||
  (decide (skName (.reuseD ci.cidx ci.size) = g) && decide ((w, 0) ∈ Γ) &&
    semOK dr ss (.reuseD ci.cidx ci.size))

/-- The check of `LF`. -/
def lfB (ds dr : List (Decl .impure)) (ss : List Sk) (Γ : Szs) (T : List FVarId) :
    LetValue .impure → LetValue .impure → Bool
  | .oproj i x _, .oproj j y _ => i == j && x == y && !isTok x
  | .erased, .erased => true
  | .lit l, .lit l' => litEq l l'
  | .ctor ci as _, .ctor ci' as' _ => ciEq ci ci' && argsEq as.toList as'.toList && as.toList.all argNT
  | .ctor ci as _, .fap g as' _ => as.toList.all argNT &&
      (match as'.toList with
        | .fvar w :: bs => argsEq bs as.toList && reuB dr ss Γ T ci g w
        | _ => false)
  | .fap f as _, .fap f' as' _ => decide (f = f') && argsEq as.toList as'.toList && as.toList.all argNT &&
      nameOKB ds dr ss f
  | .pap f as _, .pap f' as' _ => decide (f = f') && argsEq as.toList as'.toList && as.toList.all argNT &&
      decide (f ∈ ds.map (·.name))
  | .fvar h as, .fvar h' as' => h == h' && !isTok h && argsEq as.toList as'.toList && as.toList.all argNT
  | _, _ => false

/-- A reset of a variable that holds a constructor or a box, with the fields in the mask. -/
def rstB (dr : List (Decl .impure)) (ss : List Sk) (Γ : Szs) : LetValue .impure → Bool
  | .fap g as _ => match as.toList with
    | [.fvar x] => ss.any fun s => match s with
      | .reset n M => decide (skName (.reset n M) = g) && (decide ((x, 0) ∈ Γ) &&
          (List.range n).all fun i => !M.testBit i || decide ((x, i + 1) ∈ Γ)) && semOK dr ss (.reset n M)
      | .reuse _ _ => false
      | .reuseD _ _ => false
    | _ => false
  | _ => false

/-- What is known after an alternative. -/
def szsA (Γ : Szs) (x : FVarId) (a : Alt .impure) : Szs := if altTg a then (x, 0) :: Γ else Γ

/-- What is known after a `let` with the value `l`. -/
def szsL (Γ : Szs) : LetValue .impure → Szs
  | .oproj i x _ => (x, i + 1) :: Γ
  | _ => Γ

/-- The resets that are allowed after an alternative. -/
def crA (cr : Nat) (a : Alt .impure) : Nat := if altSz a = 0 then cr else cr + 1

/-- **The resets that code needs**: the largest number on a path that the alternatives of the path do not pay
    for (`J`: those of the bodies of the join points; the first argument is above the depth of the code). -/
def crN : Nat → Crd → Code .impure → Nat
  | 0, _, _ => 0
  | n + 1, J, .let d k => if isTok d.fvarId then crN n J k + 1 else crN n (upC J d.fvarId 0) k
  | n + 1, J, .inc _ _ _ _ k _ => crN n J k
  | n + 1, J, .dec _ _ _ _ _ k _ => crN n J k
  | n + 1, J, .jp d k => crN n (upC J d.fvarId (crN n (zpC J (jpParams d)) d.value)) k
  | n + 1, J, .cases cs =>
      (cs.alts.toList.map fun a => crN n J a.getCode - (if altSz a = 0 then 0 else 1)).foldr max 0
  | _ + 1, J, .jmp j _ => J j
  | _ + 1, _, _ => 0

/-- The check of `CF`. The body of a join point gets the resets that it needs (`crN`). -/
def cfB (ds dr : List (Decl .impure)) (ss : List Sk) :
    Nat → Crd → Szs → List FVarId → Nat → Code .impure → Code .impure → Bool
  | 0, _, _, _, _, _, _ => false
  | n + 1, J, Γ, T, cr, c, .inc _ _ _ _ k' _ => cfB ds dr ss n J Γ T cr c k'
  | n + 1, J, Γ, T, cr, c, .dec _ _ _ _ _ k' _ => cfB ds dr ss n J Γ T cr c k'
  | n + 1, J, Γ, T, cr, c, .let d' k' =>
    if isTok d'.fvarId then
      match cr with
      | 0 => false
      | cr + 1 => rstB dr ss Γ d'.value &&
          cfB ds dr ss n J (Γ.filter fun q => q.1 != d'.fvarId) (d'.fvarId :: T) cr c k'
    else match c with
      | .let d k => d'.fvarId == d.fvarId && lfB ds dr ss Γ T d.value d'.value &&
          ((RC.letVars d.value).all fun x => J x == 0) &&
          cfB ds dr ss n (upC J d.fvarId 0) ((szsL Γ d.value).filter fun q => q.1 != d.fvarId) T cr k k'
      | _ => false
  | n + 1, J, Γ, T, cr, .jp d k, .jp d' k' => d'.fvarId == d.fvarId && jpParams d' == jpParams d &&
      cfB ds dr ss n (zpC J (jpParams d)) (Γ.filter fun q => !(jpParams d).contains q.1) T
        (crN n (zpC J (jpParams d)) d'.value) d.value d'.value &&
      cfB ds dr ss n (upC J d.fvarId (crN n (zpC J (jpParams d)) d'.value)) (Γ.filter fun q => q.1 != d.fvarId) T cr k k'
  | n + 1, J, Γ, T, cr, .cases cs, .cases cs' => cs'.discr == cs.discr && !isTok cs.discr && J cs.discr == 0 &&
      decide (cs'.alts.toList.map altKS = cs.alts.toList.map altKS) &&
      (cs.alts.toList.zip cs'.alts.toList).all fun q =>
        cfB ds dr ss n J (szsA Γ cs.discr q.1) T (crA cr q.1) q.1.getCode q.2.getCode
  | _ + 1, J, _, _, cr, .jmp j as, .jmp j' as' =>
      j == j' && !isTok j && argsEq as.toList as'.toList && as.toList.all argNT &&
        ((RC.argsVars as).all fun x => J x == 0) && decide (J j ≤ cr)
  | _ + 1, J, _, _, _, .return x, .return x' => x == x' && !isTok x && J x == 0
  | _, _, _, _, _, _, _ => false

/-- **The check of the programs.** -/
def fwdB (fuel : Nat) (ds dr : List (Decl .impure)) (ss : List Sk) : Bool :=
  ds.all fun d₀ => match (progC ds).decl? d₀.name, (progR dr ss).decl? d₀.name with
    | some d, some d' => match d.value, d'.value with
      | .code b, .code b' => declParams d' == declParams d && decide (d'.params.size = d.params.size) &&
          cfB ds dr ss fuel noC [] [] 0 b b'
      | _, _ => false
    | _, _ => false

variable {ds dr : List (Decl .impure)} {ss : List Sk}

theorem lfB_sound {Γ : Szs} {T : List FVarId} {l l' : LetValue .impure} (h : lfB ds dr ss Γ T l l' = true) :
    LF ds dr ss Γ T l l' := by
  unfold lfB at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    exact .oproj _ _ h
  · exact .erased
  · rw [litEq_sound h]; exact .lit _
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain rfl := ciEq_sound h1
    obtain rfl := argsEqA h2
    exact .ctor _ _ h3
  · rename_i ci as _ g as' _
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h2
    · rename_i w bs he
      simp only [reuB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
      obtain ⟨h2, h3⟩ := h2
      have he' : as'.toList = .fvar w :: as.toList := by rw [he, argsEq_sound h2]
      rcases h3 with ⟨⟨rfl, h4⟩, h5⟩ | ⟨⟨rfl, h4⟩, h5⟩
      · exact .reuse _ _ _ w h1 he' h4 h5
      · exact .reuseD _ _ _ w h1 he' h4 h5
    · cases h2
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, h2⟩, h3⟩, h4⟩ := h
    obtain rfl := argsEqA h2
    exact .fap _ _ h3 (nameOKB_sound h4)
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, h2⟩, h3⟩, h4⟩ := h
    obtain rfl := argsEqA h2
    exact .pap _ _ h3 h4
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h
    obtain rfl := argsEqA h2
    exact .app _ _ h1 h3
  · cases h

theorem rstB_sound {Γ : Szs} {l : LetValue .impure} (h : rstB dr ss Γ l = true) :
    ∃ x n M args, l = .fap (skName (.reset n M)) args ∧ args.toList = [.fvar x] ∧
      semOK dr ss (.reset n M) = true ∧ (x, 0) ∈ Γ ∧ ∀ i, i < n → M.testBit i = true → (x, i + 1) ∈ Γ := by
  unfold rstB at h
  split at h
  · rename_i g as _
    split at h
    · rename_i x he
      obtain ⟨s, -, h⟩ := List.any_eq_true.1 h
      split at h
      · rename_i n M
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
          Bool.not_eq_true'] at h
        obtain ⟨⟨rfl, h1, h3⟩, h2⟩ := h
        exact ⟨x, n, M, as, rfl, he, h2, h1, fun i hi hb => (h3 i hi).resolve_left (by simp [hb])⟩
      · cases h
      · cases h
    · cases h
  · cases h

theorem filter_ne {Γ : Szs} {y : FVarId} : ∀ q ∈ Γ.filter (fun q => q.1 != y), q ∈ Γ ∧ q.1 ≠ y := by
  intro q hq
  simpa using List.mem_filter.1 hq

theorem filter_szsL {Γ : Szs} {l : LetValue .impure} {y : FVarId} :
    ∀ q ∈ (szsL Γ l).filter (fun q => q.1 != y), (q ∈ Γ ∨ ProjV l q) ∧ q.1 ≠ y := by
  intro q hq
  obtain ⟨h1, h2⟩ := filter_ne q hq
  refine ⟨?_, h2⟩
  unfold szsL at h1
  split at h1
  · rcases List.mem_cons.1 h1 with rfl | h1
    · exact .inr ⟨_, _, rfl, rfl⟩
    · exact .inl h1
  · exact .inl h1

/-- The rule of `cases` with the objects and the resets that the check takes. -/
theorem cf_cases {J : Crd} {Γ : Szs} {T : List FVarId} {cr : Nat} {cs cs' : Cases .impure}
    (h1 : cs'.discr = cs.discr) (h2 : isTok cs.discr = false) (hJ : J cs.discr = 0)
    (h3 : cs'.alts.toList.map altKS = cs.alts.toList.map altKS)
    (h4 : ∀ (i : Nat) (a a' : Alt .impure), cs.alts.toList[i]? = some a → cs'.alts.toList[i]? = some a' →
      CF ds dr ss J (szsA Γ cs.discr a) T (crA cr a) a.getCode a'.getCode) :
    CF ds dr ss J Γ T cr (.cases cs) (.cases cs') := by
  refine .cases _ _ _ _ _ (fun i => (cs.alts.toList[i]?.map (szsA Γ cs.discr)).getD [])
    (fun i => (cs.alts.toList[i]?.map (crA cr)).getD 0) h1 h2 hJ h3 (fun i a e1 => ?_) fun i a a' e1 e2 => ?_
  · simp only [e1, Option.map_some, Option.getD_some]
    refine ⟨fun q hq => ?_, by unfold crA altCr; split <;> omega⟩
    unfold szsA at hq
    split at hq
    · rename_i hz
      rcases List.mem_cons.1 hq with rfl | hq
      · exact .inr ⟨hz, rfl⟩
      · exact .inl hq
    · exact .inl hq
  · simp only [e1, Option.map_some, Option.getD_some]
    exact h4 i a a' e1 e2

theorem cfB_sound : ∀ (n : Nat) {J : Crd} {Γ : Szs} {T : List FVarId} {cr : Nat} {c c' : Code .impure},
    cfB ds dr ss n J Γ T cr c c' = true → CF ds dr ss J Γ T cr c c' := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h; simp [cfB] at h
  | succ n ih =>
    intro J Γ T cr c c' h
    unfold cfB at h
    split at h
    · cases h
    · rename_i e; cases e; exact .inc _ _ _ _ _ _ _ _ _ _ (ih h)
    · rename_i e; cases e; exact .dec _ _ _ _ _ _ _ _ _ _ _ (ih h)
    · rename_i e; cases e
      split at h
      · rename_i ht
        split at h
        · cases h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨x, m, M, args, h1, h2, h3, h4, h5⟩ := rstB_sound h.1
          exact .tok _ _ _ _ _ _ _ x m M args ht h1 h2 h3 h4 h5 filter_ne (ih h.2)
      · split at h
        · simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact .let _ _ _ _ _ _ _ _ h.1.1.1 (lfB_sound h.1.1.2)
            (fun x hx => beq_iff_eq.1 (List.all_eq_true.1 h.1.2 x hx)) filter_szsL (ih h.2)
        · cases h
    · rename_i e; cases e
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .jp _ _ _ _ _ _ _ _ _ _ h.1.1.1 h.1.1.2 (fun q hq => by simpa using List.mem_filter.1 hq)
        filter_ne (ih h.1.2) (ih h.2)
    · rename_i e; cases e
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h
      exact cf_cases h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 fun i a a' h1 h2 => ih (h.2 (a, a')
        (List.mem_of_getElem? (i := i) (by rw [List.getElem?_zip_eq_some]; exact ⟨h1, h2⟩)))
    · rename_i e; cases e
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
      obtain rfl := argsEqA h2
      exact .jmp _ _ _ _ _ h1 h3 (fun x hx => beq_iff_eq.1 (List.all_eq_true.1 h4 x hx)) h5
    · rename_i e; cases e
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h
      exact .ret _ _ _ _ h1 h2
    · cases h

theorem fwdB_sound {fuel : Nat} (h : fwdB fuel ds dr ss = true) : FSim ds dr ss := by
  refine ⟨fun f hf => ?_⟩
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hf
  have h := List.all_eq_true.1 h d₀ hd₀
  split at h
  · rename_i d d' e1 e2
    split at h
    · rename_i b b' e3 e4
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      exact ⟨d, d', b, b', e1, e2, e3, e4, h.1.1, h.1.2, cfB_sound _ h.2⟩
    · cases h
  · cases h

end PureVeir.Proof.RcRlink
