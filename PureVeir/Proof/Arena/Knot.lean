module

public import PureVeir.Proof.Arena.SoundF
public import PureVeir.Proof.Arena.Ovf
public import PureVeir.Proof.RcBorrow.DecN
public import PureVeir.Proof.RcMain.ProgCheckP

/-!
# The knots of the worlds and of the arena

`knotG al fr mu ent`: the knot `knotRC` with the allocator `al`, the free function `fr`, the
multiplication `mu` (`Arena/Ovf.lean`) and the change `ent` of the functions of the table. `knotRC` is the
instance `pgAlloc`, `pgFreeModel`, `ovfRt`, no change
(`knotG_model`). `knotW` is the knot of a world, `knotA` the knot with `raAlloc` and `raFree`.
`knot_sound`: for a table that passes `arTable`, every function of the knots keeps the relation.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.RtHandlers PureVeir.Proof.Ren
open PureVeir.Proof.RcMain

variable {T : MTy → TypeAttr}

/-! ## The functional -/

/-- `rcF` with the allocator `al` and the free function `fr`. -/
noncomputable def rcG (al fr : AllocFn) (T : MTy → TypeAttr) (fi : Nat) (E : CallOracle) (c : CallOracle) :
    CallOracle := fun s a m =>
  if s = sym "pg_dec" then runFuncCFG T c (fi + 6) decFnLit a m
  else if s = sym "pg_inc" then runFuncCFG T c (fi + 4) incFnLit a m
  else if s = sym "pg_free" then fr a m
  else if s = sym "pg_alloc" then al a m
  else E s a m

variable {al fr mu : AllocFn} {fi : Nat} {E : CallOracle}

theorem rcG_mono {c₁ c₂ : CallOracle} (h : OFLe c₁ c₂) : OFLe (rcG al fr T fi E c₁) (rcG al fr T fi E c₂) := by
  intro s a m
  unfold rcG
  split
  · exact runFuncCFG_fle h _ _ _ _
  split
  · exact runFuncCFG_fle h _ _ _ _
  · exact .inr rfl

theorem rcG_cont {c : Nat → CallOracle} {L : CallOracle} (hst : Stable c L) (s : ByteArray)
    (a : Array RuntimeValue) (m : MemoryState) (hne : rcG al fr T fi E L s a m ≠ .fail none) :
    ∃ N, ∀ n, N ≤ n → rcG al fr T fi E (c n) s a m = rcG al fr T fi E L s a m := by
  unfold rcG at hne ⊢
  by_cases h1 : s = sym "pg_dec"
  · simp only [if_pos h1] at hne ⊢; exact runFuncCFG_cont hst _ _ _ _ hne
  simp only [if_neg h1] at hne ⊢
  by_cases h2 : s = sym "pg_inc"
  · simp only [if_pos h2] at hne ⊢; exact runFuncCFG_cont hst _ _ _ _ hne
  simp only [if_neg h2] at hne ⊢
  exact ⟨0, fun _ _ => trivial⟩

/-- The functions of the table with the oracle `c`, changed by `ent`; without one, the multiplication `mu`. -/
noncomputable def tabE (T : MTy → TypeAttr) (mu : AllocFn) (ent : ByteArray → AllocFn → AllocFn)
    (fns : List (ByteArray × Nat × MFunc)) (c : CallOracle) : CallOracle := fun s a m =>
  match fns.find? (fun q => q.1 == s) with
  | some q => ent s (runFuncCFG T c q.2.1 q.2.2) a m
  | none => if s = ovfSym then mu a m else .fail none

/-- **The knot** with the allocator `al`, the free function `fr`, the multiplication `mu` and the change `ent`. -/
noncomputable def knotG (al fr mu : AllocFn) (ent : ByteArray → AllocFn → AllocFn) (T : MTy → TypeAttr) (fi : Nat)
    (fns : List (ByteArray × Nat × MFunc)) : Nat → CallOracle
  | 0 => limF (rcG al fr T fi fun _ _ _ => .fail none)
  | n + 1 => limF (rcG al fr T fi (tabE T mu ent fns (knotG al fr mu ent T fi fns n)))

/-- The oracle for the functions of the table at a level. -/
noncomputable def extG (al fr mu : AllocFn) (ent : ByteArray → AllocFn → AllocFn) (T : MTy → TypeAttr) (fi : Nat)
    (fns : List (ByteArray × Nat × MFunc)) : Nat → CallOracle
  | 0 => fun _ _ _ => .fail none
  | n + 1 => tabE T mu ent fns (knotG al fr mu ent T fi fns n)

theorem knotG_eq {ent : ByteArray → AllocFn → AllocFn} {fns : List (ByteArray × Nat × MFunc)} (n : Nat) :
    knotG al fr mu ent T fi fns n = limF (rcG al fr T fi (extG al fr mu ent T fi fns n)) := by
  cases n <;> rfl

theorem knotG_fix {ent : ByteArray → AllocFn → AllocFn} {fns : List (ByteArray × Nat × MFunc)} (n : Nat)
    (s : ByteArray) (a : Array RuntimeValue) (m : MemoryState) :
    knotG al fr mu ent T fi fns n s a m =
      rcG al fr T fi (extG al fr mu ent T fi fns n) (knotG al fr mu ent T fi fns n) s a m := by
  rw [knotG_eq]
  exact (limF_fix rcG_mono rcG_cont s a m).symm

/-- The model's knot is `knotRC`, for every linked multiplication. -/
theorem knotG_model [OvfRt] (fns : List (ByteArray × Nat × MFunc)) :
    ∀ n, knotG pgAlloc pgFreeModel ovfRt (fun _ g => g) T fi fns n = knotRC T fi fns n := by
  have h : ∀ E, rcG pgAlloc pgFreeModel T fi E = rcF T fi [] E := by
    intro E; funext c s a m
    simp only [rcG, rcF, List.find?_nil]
    have hdi : sym "pg_dec" ≠ sym "pg_inc" := sym_ne (by decide)
    by_cases h1 : s = sym "pg_dec"
    · subst h1; simp only [if_neg hdi, if_true]
    · simp only [if_neg h1]
  have hc : ∀ E k, chainF (rcG pgAlloc pgFreeModel T fi E) k = rcChain T fi [] E k := by
    intro E k
    induction k with
    | zero => rfl
    | succ k ih => show rcG _ _ T fi E _ = rcF T fi [] E _; rw [ih, h]
  have hl : ∀ E, limF (rcG pgAlloc pgFreeModel T fi E) = rcLim T fi [] E := by
    intro E; funext s a m
    by_cases hex : ∃ n, rcChain T fi [] E n s a m ≠ .fail none
    · obtain ⟨n, hn⟩ := hex
      rw [rcLim_eq hn, limF_eq rcG_mono (n := n) (by rw [hc]; exact hn), hc]
    · have hex' : ¬ ∃ n, chainF (rcG pgAlloc pgFreeModel T fi E) n s a m ≠ .fail none := by
        simpa only [hc] using hex
      unfold limF rcLim
      rw [dif_neg hex, dif_neg hex']
  intro n
  induction n with
  | zero => show limF _ = rcLim _ _ _ _; rw [hl]
  | succ n ih => show limF _ = rcLim _ _ _ _; rw [hl, ih]; rfl
/-! ## The worlds and the arena -/

/-- The change of `pg_apply_1` in a world with a gap. -/
def entGap (c : Nat) (s : ByteArray) (g : AllocFn) : AllocFn := if s = sym "pg_apply_1" then gapApp c g else g

/-- The knot of a world. -/
noncomputable def knotW (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) (n : Nat) :
    W → CallOracle
  | none => knotG pgAlloc pgFreeModel modelMul (fun _ g => g) T fi fns n
  | some c => knotG (padAlloc c gapQ) pgFreeModel modelMul (entGap c) T fi fns n

/-- The knot with the allocator of the arena and the linked multiplication on the arena's memory. -/
noncomputable def knotA [OvfRt] (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) (n : Nat) :
    CallOracle := knotG (raAlloc T slowFail) (raFree T) arMul (fun _ g => g) T fi fns n

/-- The oracle of a world for the functions of the table. -/
noncomputable def extW (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) (n : Nat) :
    W → CallOracle
  | none => extG pgAlloc pgFreeModel modelMul (fun _ g => g) T fi fns n
  | some c => extG (padAlloc c gapQ) pgFreeModel modelMul (entGap c) T fi fns n

/-- The declaration of the linked multiplication: the check `arOK` reads its types at the calls. -/
def ovfDecl : MFunc := { name := "lean_nat_overflow_mul", params := [.i 64, .i 64], ret := .ptr, blocks := [] }

/-- The table with the runtime's functions and the declaration of the multiplication. -/
def rtTab (t : List (ByteArray × MFunc)) : List (ByteArray × MFunc) :=
  (sym "pg_inc", incFnLit) :: (sym "pg_dec", decFnLit) :: (t ++ [(ovfSym, ovfDecl)])

/-- The companions are functions of the table that return an address, and no function of the runtime. -/
def compsOK (C : List ByteArray) (t : List (ByteArray × MFunc)) : Bool :=
  (C.all fun s => decide (s ≠ sym "pg_inc") && decide (s ≠ sym "pg_dec") && decide (s ≠ sym "pg_free") &&
    decide (s ≠ sym "pg_alloc") && decide (s ≠ ovfSym) && decide (s ≠ sym "pg_apply_1")) &&
  t.all fun q => decide (q.1 ∈ C → q.2.ret = .ptr)

/-! ## The oracles are related -/

theorem symdi : sym "pg_dec" ≠ sym "pg_inc" := sym_ne (by decide)
theorem symfd : sym "pg_free" ≠ sym "pg_dec" := sym_ne (by decide)
theorem symfi : sym "pg_free" ≠ sym "pg_inc" := sym_ne (by decide)
theorem symad : sym "pg_alloc" ≠ sym "pg_dec" := sym_ne (by decide)
theorem symai : sym "pg_alloc" ≠ sym "pg_inc" := sym_ne (by decide)
theorem symaf : sym "pg_alloc" ≠ sym "pg_free" := sym_ne (by decide)

theorem rcG_free (c : CallOracle) (a : Array RuntimeValue) (m : MemoryState) :
    rcG al fr T fi E c (sym "pg_free") a m = fr a m := by
  simp only [rcG, if_neg symfd, if_neg symfi, if_true]

theorem rcG_alloc (c : CallOracle) (a : Array RuntimeValue) (m : MemoryState) :
    rcG al fr T fi E c (sym "pg_alloc") a m = al a m := by
  simp only [rcG, if_neg symad, if_neg symai, if_neg symaf, if_true]

theorem rcG_dec (c : CallOracle) (a : Array RuntimeValue) (m : MemoryState) :
    rcG al fr T fi E c (sym "pg_dec") a m = runFuncCFG T c (fi + 6) decFnLit a m := by
  simp only [rcG, if_true]

theorem rcG_inc (c : CallOracle) (a : Array RuntimeValue) (m : MemoryState) :
    rcG al fr T fi E c (sym "pg_inc") a m = runFuncCFG T c (fi + 4) incFnLit a m := by
  simp only [rcG, if_neg symdi.symm, if_true]

theorem rcG_ext (c : CallOracle) {s : ByteArray} (h1 : s ≠ sym "pg_dec") (h2 : s ≠ sym "pg_inc")
    (h3 : s ≠ sym "pg_free") (h4 : s ≠ sym "pg_alloc") (a : Array RuntimeValue) (m : MemoryState) :
    rcG al fr T fi E c s a m = E s a m := by
  simp only [rcG, if_neg h1, if_neg h2, if_neg h3, if_neg h4]

/-- The functions of the table keep the relation, for the oracles `EW` of the worlds and `EA` of the arena. -/
structure ExtR (lo hi : Nat) (Comp : ByteArray → Bool) (sig : Sig) (EW : W → CallOracle) (EA : CallOracle) :
    Prop where
  unk : ∀ f, sig f = none → ∀ a m, ∃ e, EA f a m = .fail e
  fn : ∀ f ps rt, f ≠ sym "pg_dec" → f ≠ sym "pg_inc" → sig f = some (ps, rt) → Comp f = false →
    FunR lo hi Comp ps rt (fun i => EW i f) (EA f)
  comp : ∀ f, Comp f = true → CompR lo hi Comp (fun i => EW i f) (EA f)

/-- The arena's oracle before the first step: the allocator and the free function only. -/
noncomputable def baseA (T : MTy → TypeAttr) : CallOracle := fun s a m =>
  if s = sym "pg_free" then raFree T a m else if s = sym "pg_alloc" then raAlloc T slowFail a m else .fail none

/-- The iterates of the arena from `baseA`. -/
noncomputable def chainA (T : MTy → TypeAttr) (fi : Nat) (E : CallOracle) : Nat → CallOracle
  | 0 => baseA T
  | k + 1 => rcG (raAlloc T slowFail) (raFree T) T fi E (chainA T fi E k)

theorem chain_le_chainA (k : Nat) :
    OFLe (chainF (rcG (raAlloc T slowFail) (raFree T) T fi E) k) (chainA T fi E k) := by
  induction k with
  | zero => exact fun _ _ _ => .inl rfl
  | succ k ih => exact rcG_mono ih

variable {lo hi : Nat} {t : List (ByteArray × MFunc)} {C : List ByteArray}

/-- The oracles of the worlds are the fixed points, the oracle of the arena an iterate. -/
theorem chain_orc (hT : TyOK T) (hs : arTable C (rtTab t) = true) (hC : compsOK C t = true)
    {fns : List (ByteArray × Nat × MFunc)} {n : Nat} {EA : CallOracle}
    (hE : ExtR lo hi (fun s => decide (s ∈ C)) (sigOf (rtTab t)) (extW T fi fns n) EA) :
    ∀ k, Orc lo hi (fun s => decide (s ∈ C)) (sigOf (rtTab t)) T (knotW T fi fns n) (chainA T fi EA k) := by
  have hW0 : ∀ s a m, knotW T fi fns n none s a m =
      rcG pgAlloc pgFreeModel T fi (extW T fi fns n none) (knotW T fi fns n none) s a m := knotG_fix n
  have hWS : ∀ c s a m, knotW T fi fns n (some c) s a m =
      rcG (padAlloc c gapQ) pgFreeModel T fi (extW T fi fns n (some c)) (knotW T fi fns n (some c)) s a m :=
    fun c => knotG_fix n
  have hCr : ∀ s ∈ C, s ≠ sym "pg_inc" ∧ s ≠ sym "pg_dec" ∧ s ≠ sym "pg_free" ∧ s ≠ sym "pg_alloc" ∧
      s ≠ sym "pg_apply_1" := by
    intro s hs
    have h := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hC).1 s hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.2⟩
  have hsi : sigOf (rtTab t) (sym "pg_inc") = some (incFnLit.params, incFnLit.ret) := by
    simp [sigOf, rtTab]
  have hsd : sigOf (rtTab t) (sym "pg_dec") = some (decFnLit.params, decFnLit.ret) := by
    simp [sigOf, rtTab, symdi.symm]
  have hok : ∀ f, f = incFnLit ∨ f = decFnLit →
      arOK (sigOf (rtTab t)) (fun s => decide (s ∈ C)) .plain f = true := by
    have ha := List.all_eq_true.1 hs
    have hai : sym "pg_inc" ≠ sym "pg_apply_1" := sym_ne (by decide)
    have had : sym "pg_dec" ≠ sym "pg_apply_1" := sym_ne (by decide)
    have hi : sym "pg_inc" ∉ C := fun h => (hCr _ h).1 rfl
    have hd : sym "pg_dec" ∉ C := fun h => (hCr _ h).2.1 rfl
    intro f hf
    rcases hf with rfl | rfl
    · have h := ha (sym "pg_inc", incFnLit) (by simp [rtTab])
      simpa only [if_neg hi, if_neg hai] using h
    · have h := ha (sym "pg_dec", decFnLit) (by simp [rtTab])
      simpa only [if_neg hd, if_neg had] using h
  intro k
  induction k with
  | zero =>
    refine ⟨fun a m => ?_, fun c a m => ?_, fun a m => ?_, fun a m => ?_, fun c a m => ?_, fun a m => ?_,
      fun f _ h1 h2 a m => ⟨none, ?_⟩, fun f ps rt _ _ h1 h2 => ?_, fun f hf => ?_⟩
    · rw [hW0, rcG_alloc]
    · rw [hWS, rcG_alloc]
    · simp only [chainA, baseA, if_neg symaf, if_true]
    · rw [hW0, rcG_free]; rfl
    · rw [hWS, rcG_free]; rfl
    · simp only [chainA, baseA, if_true]
    · simp only [chainA, baseA, if_neg h1, if_neg h2]
    · intro H L M m _ vs us _
      refine .inl ⟨none, ?_⟩
      simp only [chainA, baseA, if_neg h1, if_neg h2]
    · intro H L M m _ vs us _
      have h := hCr f (by simpa using hf)
      refine .inl ⟨none, ?_⟩
      simp only [chainA, baseA, if_neg h.2.2.1, if_neg h.2.2.2.1]
  | succ k ih =>
    refine ⟨ih.alloc0, ih.allocS, fun a m => rcG_alloc _ a m, ih.free0, ih.freeS, fun a m => rcG_free _ a m,
      fun f hf h1 h2 a m => ?_, fun f ps rt hf hc h1 h2 => ?_, fun f hf => ?_⟩
    · have hd : f ≠ sym "pg_dec" := by rintro rfl; rw [hsd] at hf; cases hf
      have hi : f ≠ sym "pg_inc" := by rintro rfl; rw [hsi] at hf; cases hf
      show ∃ e, rcG _ _ T fi EA _ f a m = _
      rw [rcG_ext _ hd hi h2 h1]
      exact hE.unk f hf a m
    · by_cases hd : f = sym "pg_dec"
      · subst hd
        rw [hsd] at hf; cases hf
        intro H L M m hm vs us hv
        refine SimO.congr (fun_sound hT ih (hok _ (.inr rfl)) (fi + 6) (.inl rfl) H L M m hm vs us hv) (fun i => ?_)
          (rcG_dec _ _ _)
        cases i with
        | none => dsimp only; rw [hW0, rcG_dec]
        | some c => dsimp only; rw [hWS, rcG_dec]
      by_cases hi : f = sym "pg_inc"
      · subst hi
        rw [hsi] at hf; cases hf
        intro H L M m hm vs us hv
        refine SimO.congr (fun_sound hT ih (hok _ (.inl rfl)) (fi + 4) (.inl rfl) H L M m hm vs us hv) (fun i => ?_)
          (rcG_inc _ _ _)
        cases i with
        | none => dsimp only; rw [hW0, rcG_inc]
        | some c => dsimp only; rw [hWS, rcG_inc]
      intro H L M m hm vs us hv
      refine SimO.congr (hE.fn f ps rt hd hi hf hc H L M m hm vs us hv) (fun i => ?_) (rcG_ext _ hd hi h2 h1 _ _)
      cases i with
      | none => dsimp only; rw [hW0, rcG_ext _ hd hi h2 h1]
      | some c => dsimp only; rw [hWS, rcG_ext _ hd hi h2 h1]
    · have h := hCr f (by simpa using hf)
      intro H L M m hm vs us hv
      refine SimO.congr (hE.comp f hf H L M m hm vs us hv) (fun i => ?_)
        (rcG_ext _ h.2.1 h.1 h.2.2.1 h.2.2.2.1 _ _)
      cases i with
      | none => dsimp only; rw [hW0, rcG_ext _ h.2.1 h.1 h.2.2.1 h.2.2.2.1]
      | some c => dsimp only; rw [hWS, rcG_ext _ h.2.1 h.1 h.2.2.1 h.2.2.2.1]

/-- An answer of the arena's limit is an answer of an iterate from `baseA`. -/
theorem limA_eq (s : ByteArray) (a : Array RuntimeValue) (m : MemoryState) :
    limF (rcG (raAlloc T slowFail) (raFree T) T fi E) s a m = .fail none ∨
    ∃ k, limF (rcG (raAlloc T slowFail) (raFree T) T fi E) s a m = chainA T fi E k s a m := by
  by_cases h : ∃ n, chainF (rcG (raAlloc T slowFail) (raFree T) T fi E) n s a m ≠ .fail none
  · obtain ⟨n, hn⟩ := h
    refine .inr ⟨n, ?_⟩
    rw [limF_eq rcG_mono hn]
    exact (chain_le_chainA n s a m).resolve_left hn
  · refine .inl ?_
    unfold limF; rw [dif_neg h]

/-- **The knots are related**, at a level whose table functions are related. -/
theorem lim_orc [OvfRt] (hT : TyOK T) (hs : arTable C (rtTab t) = true) (hC : compsOK C t = true)
    {fns : List (ByteArray × Nat × MFunc)} {n : Nat}
    (hE : ExtR lo hi (fun s => decide (s ∈ C)) (sigOf (rtTab t)) (extW T fi fns n)
      (extG (raAlloc T slowFail) (raFree T) arMul (fun _ g => g) T fi fns n)) :
    Orc lo hi (fun s => decide (s ∈ C)) (sigOf (rtTab t)) T (knotW T fi fns n) (knotA T fi fns n) := by
  have h := chain_orc (T := T) (fi := fi) (lo := lo) (hi := hi) hT hs hC hE
  have hA : ∀ s a m, knotA T fi fns n s a m = .fail none ∨
      ∃ k, knotA T fi fns n s a m = chainA T fi (extG (raAlloc T slowFail) (raFree T) arMul (fun _ g => g) T fi fns n) k s a m := by
    intro s a m
    unfold knotA; rw [knotG_eq]
    exact limA_eq s a m
  have hf : ∀ s a m, knotA T fi fns n s a m = rcG (raAlloc T slowFail) (raFree T) T fi (extG (raAlloc T slowFail) (raFree T) arMul (fun _ g => g) T fi fns n) (knotA T fi fns n) s a m :=
    fun s a m => knotG_fix n s a m
  refine ⟨(h 0).alloc0, (h 0).allocS, fun a m => ?_, (h 0).free0, (h 0).freeS, fun a m => ?_,
      fun f hf h1 h2 a m => ?_, fun f ps rt hf hc h1 h2 => ?_, fun f hf => ?_⟩
  · rw [hf, rcG_alloc]
  · rw [hf, rcG_free]
  · rcases hA f a m with h3 | ⟨k, h3⟩
    · exact ⟨_, h3⟩
    · rw [h3]; exact (h k).unk f hf h1 h2 a m
  · intro H L M m hm vs us hv
    rcases hA f us.toArray m with h3 | ⟨k, h3⟩
    · exact .inl ⟨_, h3⟩
    · rw [h3]; exact (h k).fn f ps rt hf hc h1 h2 H L M m hm vs us hv
  · intro H L M m hm vs us hv
    rcases hA f us.toArray m with h3 | ⟨k, h3⟩
    · exact .inl ⟨_, h3⟩
    · rw [h3]; exact (h k).comp f hf H L M m hm vs us hv

theorem find_fueled (fuel : Nat) (t : List (ByteArray × MFunc)) (s : ByteArray) :
    (fueled fuel t).find? (fun q => q.1 == s) = (t.find? (fun q => q.1 == s)).map fun q => (q.1, fuel, q.2) := by
  simp only [fueled, List.find?_map]
  rfl

/-- **The knots of the worlds and of the arena are related at every level**, for a table that passes the
    check. -/
theorem knot_sound [OvfRt] (hT : TyOK T) (hs : arTable C (rtTab t) = true) (hC : compsOK C t = true) (fuel : Nat) :
    ∀ n, Orc lo hi (fun s => decide (s ∈ C)) (sigOf (rtTab t)) T (knotW T fi (fueled fuel t) n)
      (knotA T fi (fueled fuel t) n)
  | 0 => lim_orc hT hs hC ⟨fun _ _ _ _ => ⟨none, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨none, rfl⟩,
      fun _ _ _ _ _ _ _ _ _ _ => .inl ⟨none, rfl⟩⟩
  | n + 1 => by
    have ih := knot_sound hT hs hC fuel n
    refine lim_orc hT hs hC ⟨fun f hf a m => ⟨none, ?_⟩, fun f ps rt hd hi hf hc => ?_, fun f hf => ?_⟩
    · simp only [sigOf, rtTab, Option.map_eq_none_iff, List.find?_eq_none] at hf
      have h : t.find? (fun q => q.1 == f) = none :=
        List.find?_eq_none.2 fun q hq => hf q (by simp [hq])
      have ho : f ≠ ovfSym := fun h => hf (ovfSym, ovfDecl) (by simp) (by simp [h])
      simp only [extG]
      simp only [tabE, find_fueled, h, Option.map_none, ite_eq_right ho]
    · have hf' : ((t.find? fun q => q.1 == f).or ([(ovfSym, ovfDecl)].find? fun q => q.1 == f)).map
          (fun q => (q.2.params, q.2.ret)) = some (ps, rt) := by
        have h1 : (sym "pg_inc" == f) = false := by simpa using hi.symm
        have h2 : (sym "pg_dec" == f) = false := by simpa using hd.symm
        simpa only [sigOf, rtTab, List.find?_cons (a := (sym "pg_inc", incFnLit)),
          List.find?_cons (a := (sym "pg_dec", decFnLit)), h1, h2, List.find?_append] using hf
      cases hq : t.find? (fun q => q.1 == f) with
      | none =>
        -- the linked multiplication
        rw [hq, Option.none_or, List.find?_singleton] at hf'
        split at hf'
        case isFalse => cases hf'
        rename_i ho
        cases hf'
        have ho : f = ovfSym := (eq_of_beq ho).symm
        have hA : extG (raAlloc T slowFail) (raFree T) arMul (fun _ g => g) T fi (fueled fuel t) (n + 1) f =
            arMul := by
          funext a m; simp only [extG]
          simp only [tabE, find_fueled, hq, Option.map_none, ite_eq_left ho]
        have hW : ∀ i, extW T fi (fueled fuel t) (n + 1) i f = ovfMulModel := by
          intro i; funext a m
          cases i <;> simp only [extW, extG] <;>
            simp only [tabE, find_fueled, hq, Option.map_none, ite_eq_left ho, modelMul, ovfRt_model]
        simp only [hA, hW]
        exact arMul_fun _ _ _
      | some q =>
        rw [hq, Option.some_or] at hf'; cases hf'
        have hqf : q.1 = f := by simpa using List.find?_some hq
        have hmem : q ∈ rtTab t := by simp [rtTab, List.mem_of_find?_eq_some hq]
        have hck := List.all_eq_true.1 hs q hmem
        have hnc : f ∉ C := by simpa using hc
        rw [hqf, if_neg hnc] at hck
        have hA : extG (raAlloc T slowFail) (raFree T) arMul (fun _ g => g) T fi (fueled fuel t) (n + 1) f =
            runFuncCFG T (knotA T fi (fueled fuel t) n) fuel q.2 := by
          funext a m; simp only [extW, extG]
          simp only [tabE, find_fueled, hq, Option.map_some]; rfl
        have h0 : extW T fi (fueled fuel t) (n + 1) none f =
            runFuncCFG T (knotW T fi (fueled fuel t) n none) fuel q.2 := by
          funext a m; simp only [extW, extG]
          simp only [tabE, find_fueled, hq, Option.map_some]; rfl
        have hS : ∀ c, extW T fi (fueled fuel t) (n + 1) (some c) f =
            entGap c f (runFuncCFG T (knotW T fi (fueled fuel t) n (some c)) fuel q.2) := by
          intro c; funext a m; simp only [extW, extG]
          simp only [tabE, find_fueled, hq, Option.map_some]; rfl
        rw [hA]
        by_cases hap : f = sym "pg_apply_1"
        · rw [if_pos hap] at hck
          refine app_sound hT ih hck fuel (fun a m => ?_) (fun c a m => ?_)
          · rw [h0]
          · rw [gapAppN_old rfl]; simp only [hS, entGap, if_pos hap]
        · rw [if_neg hap] at hck
          have h := fun_sound hT ih hck fuel
          intro H L M m hm vs us hv
          refine SimO.congr (h H L M m hm vs us hv) (fun i => ?_) rfl
          cases i with
          | none => dsimp only; rw [h0]
          | some c => simp only [hS, entGap, if_neg hap]
    · have hfC : f ∈ C := by simpa using hf
      cases hq : t.find? (fun q => q.1 == f) with
      | none =>
        intro H L M m _ vs us _
        have ho : f ≠ ovfSym := by
          have h := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hC).1 f hfC
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact h.1.2
        refine .inl ⟨none, ?_⟩
        simp only [extG]
        simp only [tabE, find_fueled, hq, Option.map_none, ite_eq_right ho]
      | some q =>
        have hqf : q.1 = f := by simpa using List.find?_some hq
        have hmem : q ∈ rtTab t := by simp [rtTab, List.mem_of_find?_eq_some hq]
        have hck := List.all_eq_true.1 hs q hmem
        rw [hqf, if_pos hfC] at hck
        have hC2 := Bool.and_eq_true_iff.1 hC
        have hr : q.2.ret = .ptr := by
          have h := List.all_eq_true.1 hC2.2 q (List.mem_of_find?_eq_some hq)
          exact of_decide_eq_true h (hqf ▸ hfC)
        have hap : f ≠ sym "pg_apply_1" := by
          have h := List.all_eq_true.1 hC2.1 f hfC
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact h.2
        have h := comp_sound hT ih hck hr fuel
        intro H L M m hm vs us hv
        refine SimO.congr (h H L M m hm vs us hv) (fun i => ?_) ?_
        · cases i with
          | none =>
            simp only [extW, extG]
            simp only [tabE, find_fueled, hq, Option.map_some]; rfl
          | some c =>
            simp only [extW, extG]
            simp only [tabE, find_fueled, hq, Option.map_some, entGap, if_neg hap]; rfl
        · simp only [extG]
          simp only [tabE, find_fueled, hq, Option.map_some]; rfl

end PureVeir.Proof.Arena
