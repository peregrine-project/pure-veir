module

public import PureVeir.Proof.Loop.Sim
public import PureVeir.Proof.Arena.Mono
public import PureVeir.Proof.Arena.Gap.KnotL
import all Veir.Interpreter.Memory

/-!
# The knot over a table with loops

`knotG_loop`: every function of the knot over `loopT true t` at the fuel `g` and the level `n` keeps the
relation `MR` with the function of the knot over `t` at any level from `n * (g + 1)` on, with more fuel. The
allocator, the free function, the multiplication and the change of the entries are parameters that have to
keep the relation. `knotW_loop` is the instance for the model and the worlds with a gap; `loop_okOrFail` and
`loop_noUB` carry its two consequences for the program theorems.
-/

@[expose] public section

namespace PureVeir.Proof.Loop

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Arena
open PureVeir.Proof.RcMain PureVeir.Proof.Ren

variable {T : MTy → TypeAttr} {φ : Nat → Nat} {m₁ m₂ : MemoryState}

/-! ## The runtime of the worlds -/

theorem padMem_res {j : Nat} (h : MR φ m₁ m₂) (c Q : Nat) : Res φ j m₁ (padMem c Q m₁) (padMem c Q m₂) := by
  have e : padObj c Q m₂ = padObj c Q m₁ := by unfold padObj; rw [h.size, h.nextBase]
  have hl : (padObj c Q m₁).live = false := by unfold padObj; split <;> rfl
  have hf : (padObj c Q m₁).frame = none := by unfold padObj; split <;> rfl
  unfold padMem
  rw [e]
  refine h.push (by simp [reO]) fun h1 => ?_
  rw [hl] at h1; cases h1

theorem padAlloc_resp (c Q : Nat) : Resp (padAlloc c Q) (padAlloc c Q) := by
  intro φ hφ a m₁ m₂ h
  have h1 := padMem_res (j := m₁.depth) h c Q
  exact (pgAlloc_resp φ hφ a _ _ h1.mr).mono fun r₁ r₂ hr => ⟨hr.1, h1.trans hr.2⟩

theorem ovfMulModel_resp : Resp ovfMulModel ovfMulModel := by
  intro φ _ a m₁ m₂ h
  unfold ovfMulModel
  split
  · split
    · exact .ok ⟨rfl, h.res⟩
    · exact .fail
  · exact .fail

theorem modelMul_resp : Resp modelMul modelMul := by
  have e : modelMul = ovfMulModel := funext fun a => funext fun m => ovfRt_model a m
  rw [e]; exact ovfMulModel_resp

theorem gapApp_resp (c : Nat) {g₁ g₂ : AllocFn} (hg : Resp g₁ g₂) : Resp (gapApp c g₁) (gapApp c g₂) := by
  intro φ hφ a m₁ m₂ h
  have e : Arena.tagOK a m₂ = Arena.tagOK a m₁ := by unfold Arena.tagOK; simp only [h.byte]
  unfold gapApp
  rw [e]
  split
  · have h1 := padMem_res (j := m₁.depth) h c gapQ
    exact (hg φ hφ a _ _ h1.mr).mono fun r₁ r₂ hr => ⟨hr.1, h1.trans hr.2⟩
  · exact .ub

/-- The change of the entries keeps the relation, and changes only `pg_apply_1`. -/
structure EntOK (ent : ByteArray → AllocFn → AllocFn) : Prop where
  resp : ∀ s g₁ g₂, Resp g₁ g₂ → Resp (ent s g₁) (ent s g₂)
  other : ∀ s g, s ≠ sym "pg_apply_1" → ent s g = g

theorem entOK_id : EntOK fun _ g => g := ⟨fun _ _ _ h => h, fun _ _ _ => rfl⟩

theorem entOK_gap (c : Nat) : EntOK (entGap c) := by
  refine ⟨fun s g₁ g₂ h => ?_, fun s g h => by simp only [entGap, ite_eq_right h]⟩
  unfold entGap
  split
  · exact gapApp_resp c h
  · exact h

/-! ## The limits -/

variable {al fr mu : AllocFn} {ent : ByteArray → AllocFn → AllocFn} {fi : Nat}

theorem resp_fail (g : AllocFn) : Resp (fun _ _ => .fail none) g := fun _ _ _ _ _ _ => .fail

theorem rcG_resp (hal : Resp al al) (hfr : Resp fr fr) {E₁ E₂ c₁ c₂ : CallOracle}
    (hE : ∀ s, s ≠ sym "pg_dec" → s ≠ sym "pg_inc" → s ≠ sym "pg_free" → s ≠ sym "pg_alloc" → Resp (E₁ s) (E₂ s))
    (hc : RespO c₁ c₂) : RespO (rcG al fr T fi E₁ c₁) (rcG al fr T fi E₂ c₂) := by
  intro s φ hφ a m₁ m₂ h
  unfold rcG
  split
  · exact runFunc_same hc (Nat.le_refl _) decFnLit φ hφ a m₁ m₂ h
  split
  · exact runFunc_same hc (Nat.le_refl _) incFnLit φ hφ a m₁ m₂ h
  split
  · exact hfr φ hφ a m₁ m₂ h
  split
  · exact hal φ hφ a m₁ m₂ h
  · rename_i h1 h2 h3 h4
    exact hE s h1 h2 h3 h4 φ hφ a m₁ m₂ h

theorem lim_resp (hal : Resp al al) (hfr : Resp fr fr) {E₁ E₂ : CallOracle}
    (hE : ∀ s, s ≠ sym "pg_dec" → s ≠ sym "pg_inc" → s ≠ sym "pg_free" → s ≠ sym "pg_alloc" → Resp (E₁ s) (E₂ s)) :
    RespO (limF (rcG al fr T fi E₁)) (limF (rcG al fr T fi E₂)) := by
  have hfix : rcG al fr T fi E₂ (limF (rcG al fr T fi E₂)) = limF (rcG al fr T fi E₂) :=
    funext fun s => funext fun a => funext fun m => limF_fix rcG_mono rcG_cont s a m
  have hk : ∀ k, RespO (chainF (rcG al fr T fi E₁) k) (limF (rcG al fr T fi E₂)) := by
    intro k
    induction k with
    | zero => exact fun s => resp_fail _
    | succ k ih => rw [← hfix]; exact rcG_resp hal hfr hE ih
  intro s φ hφ a m₁ m₂ h
  by_cases hex : ∃ k, chainF (rcG al fr T fi E₁) k s a m₁ ≠ .fail none
  · obtain ⟨k, hn⟩ := hex
    rw [limF_eq rcG_mono hn]; exact hk k s φ hφ a m₁ m₂ h
  · have e : limF (rcG al fr T fi E₁) s a m₁ = .fail none := by unfold limF; rw [dif_neg hex]
    rw [e]; exact .fail

/-! ## The knot -/

theorem tabE_some {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray} {q : ByteArray × Nat × MFunc} (c : CallOracle)
    (h : fns.find? (fun q => q.1 == s) = some q) :
    tabE T mu ent fns c s = ent s (runFuncCFG T c q.2.1 q.2.2) := by
  funext a m; simp only [tabE, h]

theorem tabE_none {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray} (c : CallOracle)
    (h : fns.find? (fun q => q.1 == s) = none) :
    tabE T mu ent fns c s = fun a m => if s = ovfSym then mu a m else .fail none := by
  funext a m; simp only [tabE, h]

theorem find_loopT (t : List (ByteArray × MFunc)) (s : ByteArray) :
    (loopT true t).find? (fun q => q.1 == s) = (t.find? fun q => q.1 == s).map fun q => (q.1, loopFn q.2) := by
  unfold loopT; rw [List.find?_map]; rfl

/-- **S1, the knot over the table with loops**, for any runtime that keeps the relation: at the level `n` and
    the fuel `g` it refines, up to the frame numbers, the knot over `t` at every level from `n * (g + 1)` on and
    every fuel from `g + B` on, where `B` is above the number of blocks of each function. -/
theorem knotG_loop (hal : Resp al al) (hfr : Resp fr fr) (hmu : Resp mu mu) (hent : EntOK ent)
    {t : List (ByteArray × MFunc)} (hck : loopOKT true t = true) {g fu B : Nat}
    (hB : ∀ q ∈ t, q.2.blocks.length + 1 ≤ B) (hfu : g + B ≤ fu) :
    ∀ (n N : Nat), n * (g + 1) ≤ N → RespO (knotG al fr mu ent T fi (fueled g (loopT true t)) n)
      (knotG al fr mu ent T fi (fueled fu t) N)
  | 0, N, _ => by
    rw [knotG_eq, knotG_eq]
    exact lim_resp hal hfr fun s _ _ _ _ => resp_fail _
  | n + 1, N, hN => by
    have hN' : n * (g + 1) + g + 1 ≤ N := by rw [Nat.add_mul] at hN; omega
    obtain ⟨N, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
    have ih := knotG_loop hal hfr hmu hent hck hB hfu n
    rw [knotG_eq, knotG_eq]
    refine lim_resp hal hfr fun s h1 h2 h3 h4 => ?_
    simp only [extG]
    cases hq : t.find? (fun q => q.1 == s) with
    | none =>
      rw [tabE_none _ (by rw [find_fueled, find_loopT, hq]; rfl), tabE_none _ (by rw [find_fueled, hq]; rfl)]
      split
      · exact hmu
      · exact resp_fail _
    | some q =>
      have hmem := List.mem_of_find?_eq_some hq
      have hqs : q.1 = s := by simpa using List.find?_some hq
      have hq2 := List.all_eq_true.1 (by simpa [loopOKT] using hck : (t.all fun q =>
        decide (q.1 = sym q.2.name) && loopOK q.2) = true) q hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq2
      have hf : (fueled fu t).find? (fun q => q.1 == s) = some (q.1, fu, q.2) := by rw [find_fueled, hq]; rfl
      rw [tabE_some (q := (q.1, g, loopFn q.2)) _ (by rw [find_fueled, find_loopT, hq]; rfl), tabE_some _ hf]
      dsimp only
      refine hent.resp s _ _ (loop_resp (lev := n * (g + 1)) (O := fun L => knotG al fr mu ent T fi (fueled fu t) L)
        (fu := fu) hq2.2 (fun L hL => ih L hL) (fun hsk L _ a m => ?_) (by omega) ?_ ?_)
      · have hs : sym q.2.name = s := by rw [← hq2.1, hqs]
        have hap : s ≠ sym "pg_apply_1" := by
          intro he
          rw [← hs] at he
          exact hsk (by rw [sym_inj he]; simp [loopSkip])
        show knotG al fr mu ent T fi (fueled fu t) (L + 1) (sym q.2.name) a m = _
        rw [hs, knotG_ext (L + 1) h2 h1 h3 h4]
        show tabE T mu ent (fueled fu t) (knotG al fr mu ent T fi (fueled fu t) L) s a m = _
        rw [tabE_some _ hf, hent.other s _ hap]
      · have := hB q hmem; omega
      · have := hB q hmem; omega

/-! ## The model and the worlds with a gap -/

/-- A bound of the numbers of blocks. -/
def maxBlocks (t : List (ByteArray × MFunc)) : Nat := t.foldr (fun q n => max (q.2.blocks.length + 1) n) 0

theorem le_maxBlocks : ∀ {t : List (ByteArray × MFunc)}, ∀ q ∈ t, q.2.blocks.length + 1 ≤ maxBlocks t
  | _ :: t, q, h => by
    show _ ≤ max _ (maxBlocks t)
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_maxBlocks q h) (Nat.le_max_right _ _)

/-- **S1 for the worlds.** -/
theorem knotW_loop {t : List (ByteArray × MFunc)} (hck : loopOKT true t = true) (g n : Nat) (w : W) :
    RespO (knotW T fi (fueled g (loopT true t)) n w) (knotW T fi (fueled (g + maxBlocks t) t) (n * (g + 1)) w) := by
  cases w with
  | none =>
    exact knotG_loop pgAlloc_resp pgFreeModel_resp modelMul_resp entOK_id hck le_maxBlocks (Nat.le_refl _) n _
      (Nat.le_refl _)
  | some c =>
    exact knotG_loop (padAlloc_resp c gapQ) pgFreeModel_resp modelMul_resp (entOK_gap c) hck le_maxBlocks
      (Nat.le_refl _) n _ (Nat.le_refl _)

theorem loopT_false (t : List (ByteArray × MFunc)) : loopT false t = t := by
  unfold loopT; exact List.map_id' t

/-- A specification of the values and of the heap objects goes from the calls to the loops, for a run from a
    memory with `NLA`. -/
theorem loop_okOrFail {lp : Bool} {t : List (ByteArray × MFunc)} (hck : loopOKT lp t = true) {w : W} {s : ByteArray}
    {a : Array RuntimeValue} {m : MemoryState} (hm : NLA m) {P : Array RuntimeValue → Prop}
    (g n : Nat) (h : ∀ g' n, g ≤ g' → OkOrFail (knotW T fi (fueled g' t) n w s a m) fun r =>
      P r.2 ∧ ∀ o ∈ r.1.objects, o.frame = none → o.live = false) :
    OkOrFail (knotW T fi (fueled g (loopT lp t)) n w s a m) fun r =>
      P r.2 ∧ ∀ o ∈ r.1.objects, o.frame = none → o.live = false := by
  cases lp with
  | false => rw [loopT_false]; exact h g n (Nat.le_refl _)
  | true =>
    have h0 := h (g + maxBlocks t) (n * (g + 1)) (Nat.le_add_right _ _)
    rcases knotW_loop (T := T) (fi := fi) hck g n w s id (fun _ _ h => h) a m m (MR.start hm) with
      ⟨e, he⟩ | ⟨e, he⟩ | ⟨r₁, r₂, h1, h2, h3, h4⟩
    · exact .inl ⟨e, he⟩
    · rw [he] at h0; rcases h0 with ⟨_, h⟩ | ⟨_, h, -⟩ <;> cases h
    · rw [h2] at h0
      rcases h0 with ⟨_, h⟩ | ⟨_, h, h5, h6⟩
      · cases h
      cases h
      refine .inr ⟨r₁, h1, by rw [h3]; exact h5, fun o ho hf => ?_⟩
      cases hl : o.live with
      | false => rfl
      | true =>
        obtain ⟨i, hi⟩ := Array.getElem?_of_mem ho
        obtain ⟨F, hF, h7⟩ := h4.mr.ex
        have h8 : r₂.1.objects[i]? = some (reO (F i) o) := by rw [hF.objects, rf_get, hi]; rfl
        have h9 := h6 _ (Array.mem_of_getElem? h8) (by rw [reO, h7 i o hi hl, hf]; rfl)
        exact absurd (show o.live = false from h9) (by rw [hl]; simp)

/-- No undefined behaviour with calls: none with loops. -/
theorem loop_noUB {lp : Bool} {t : List (ByteArray × MFunc)} (hck : loopOKT lp t = true) {w : W} {s : ByteArray}
    {a : Array RuntimeValue} {m : MemoryState} (hm : NLA m)
    (g n : Nat) (h : ∀ g' n e, g ≤ g' → knotW T fi (fueled g' t) n w s a m ≠ .ub e) (e : Option OperationPtr) :
    knotW T fi (fueled g (loopT lp t)) n w s a m ≠ .ub e := by
  cases lp with
  | false => rw [loopT_false]; exact h g n e (Nat.le_refl _)
  | true =>
    intro he
    rcases knotW_loop (T := T) (fi := fi) hck g n w s id (fun _ _ h => h) a m m (MR.start hm) with
      ⟨e, h1⟩ | ⟨e, h1⟩ | ⟨r₁, r₂, h1, -⟩
    · rw [he] at h1; cases h1
    · exact h _ _ e (Nat.le_add_right _ _) h1
    · rw [he] at h1; cases h1

end PureVeir.Proof.Loop
