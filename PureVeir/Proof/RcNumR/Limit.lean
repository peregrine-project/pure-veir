module

public import PureVeir.Proof.RcNumR.Ideal
public import PureVeir.Proof.RcFrontT.Knot
public import PureVeir.Proof.RcRet.Link
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Limits of oracles, and the ideal runtime without fuel

* `limC c`: the limit of a sequence `c` of oracles that keep an answer (`MonoC`). What it returns some `c N` returns.
* `rtLim T B`: the limit over the fuel of the number functions over the ideal kernels below `B`. It runs its own functions
  (`rtLim_self`), so its entry points return within their bytes (`rtLim_entry`).
* `limP rt T t`: the limit of the plain knot, where the runtime grows with the depth and the fuel (`knotP (rt N) .. N`).
  It is `limK` of `RcFrontT/Knot.lean` for the allocator `pgAlloc`, `pgFreeModel` and a growing runtime.
-/

@[expose] public section

namespace PureVeir.Proof.RcNumR

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof
open PureVeir.Proof.Arena (rcGR rcGR_le limF_mono rcGR_mono extR tabR knotR knotR_fix knotR_mono knotR_eq rtN IsRt)
open PureVeir.Proof.Ren (limF)
open PureVeir.Proof.RcMain (fueled)
open PureVeir.Proof.RcMain.Free (decFnNLit NumM decM cntMode cntRep cntNames LiveB idxs idxs_num DFrame)
open PureVeir.Proof.RcLink (TOK ConfL)
open PureVeir.Proof.Loop (idealK idealK_lin idealK_mul idealK_shift idealExt idealExt_pos)
open PureVeir.Proof.Loop.Conv (idealKB idealB)
open PureVeir.Proof.RcRet.Bor (sne)

variable {T : MTy → TypeAttr}

/-! ## The limit of a sequence -/

/-- Later oracles keep the answers. -/
def MonoC (c : Nat → CallOracle) : Prop := ∀ {N N' : Nat}, N ≤ N' → OFLe (c N) (c N')

open Classical in
/-- **The limit of the oracles `c`.** -/
noncomputable def limC (c : Nat → CallOracle) : CallOracle :=
  fun s a m => if h : ∃ N, c N s a m ≠ .fail none then c (Classical.choose h) s a m else .fail none

section
variable {c : Nat → CallOracle} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}

theorem limC_of (hc : MonoC c) {N : Nat} (h : c N s a m ≠ .fail none) : limC c s a m = c N s a m := by
  classical
  have he : ∃ N, c N s a m ≠ .fail none := ⟨N, h⟩
  simp only [limC, he, dite_true]
  rw [((hc (Nat.le_max_left N (Classical.choose he)) s a m).resolve_left h),
    ((hc (Nat.le_max_right N (Classical.choose he)) s a m).resolve_left (Classical.choose_spec he))]

theorem limC_ge (hc : MonoC c) (h : limC c s a m ≠ .fail none) : ∃ N, ∀ n, N ≤ n → c n s a m = limC c s a m := by
  classical
  by_cases he : ∃ N, c N s a m ≠ .fail none
  · obtain ⟨N, hN⟩ := he
    exact ⟨N, fun n hn => by rw [limC_of hc hN]; exact ((hc hn s a m).resolve_left hN).symm⟩
  · exact absurd (by simp only [limC, he, dite_false]) h

theorem limC_stable (hc : MonoC c) : Stable c (limC c) := fun _ _ _ h => limC_ge hc h

/-- **What the limit returns, a member returns.** -/
theorem limC_ok (hc : MonoC c) {r : MemoryState × Array RuntimeValue} (h : limC c s a m = .ok r) :
    ∃ N, c N s a m = .ok r := by
  obtain ⟨N, hN⟩ := limC_ge hc (by rw [h]; simp)
  exact ⟨N, by rw [hN N (Nat.le_refl _), h]⟩

theorem limC_of_ok (hc : MonoC c) {N : Nat} {r : MemoryState × Array RuntimeValue} (h : c N s a m = .ok r) :
    limC c s a m = .ok r := by rw [limC_of hc (by rw [h]; simp), h]

/-- A run of a function with the limit is a run with every member from some place on. -/
theorem run_limC (hc : MonoC c) {fn : MFunc} {r : MemoryState × Array RuntimeValue}
    (h : RcRet.runFuncCFG T (limC c) 0 fn a m = .ok r) :
    ∃ N, ∀ d F, OFLe (c N) d → N ≤ F → PureVeir.Proof.runFuncCFG T d F fn a m = .ok r := by
  obtain ⟨F₀, h0⟩ := RcRet.runFuncCFG_lim h
  obtain ⟨N, hN⟩ := runFuncCFG_cont (limC_stable hc) F₀ fn a m (by rw [h0]; simp)
  refine ⟨max N F₀, fun d F hd hF => ?_⟩
  have h1 := hN (max N F₀) (Nat.le_max_left _ _)
  rw [h0] at h1
  exact (Arena.run_mono hd (Nat.le_trans (Nat.le_max_right N F₀) hF) fn a m).ok_of h1

/-- An answer that every member from 1 on gives. -/
theorem limC_const (hc : MonoC c) {y : Interp (MemoryState × Array RuntimeValue)} (h : ∀ N, c (N + 1) s a m = y) :
    limC c s a m = y := by
  by_cases hy : y = .fail none
  · by_cases hl : limC c s a m = .fail none
    · rw [hl, hy]
    · obtain ⟨N, hN⟩ := limC_ge hc hl
      rw [← hN (N + 1) (Nat.le_succ N), h]
  · rw [limC_of hc (N := 1) (by rw [h]; exact hy), h]

/-- Two sequences that agree at a symbol from 1 on have the same limit there. -/
theorem limC_congr (hc : MonoC c) {d : Nat → CallOracle} (hd : MonoC d)
    (h : ∀ N, c (N + 1) s a m = d (N + 1) s a m) : limC c s a m = limC d s a m := by
  by_cases h1 : limC c s a m = .fail none
  · by_cases h2 : limC d s a m = .fail none
    · rw [h1, h2]
    · obtain ⟨N, hN⟩ := limC_ge hd h2
      have h3 := hN (N + 1) (Nat.le_succ N)
      rw [← h3, ← h] at h2 ⊢
      exact limC_of hc h2
  · obtain ⟨N, hN⟩ := limC_ge hc h1
    have h3 := hN (N + 1) (Nat.le_succ N)
    rw [← h3, h] at h1 ⊢
    exact (limC_of hd h1).symm
end

/-! ## The runtime over the fuel -/

open PureVeir.Proof.Mpn PureVeir.Proof.Mpn.Cnt

theorem checkedRun_fle (f : MFunc) {g₁ g₂ : Mpn.Ext} (h : ∀ a m, FLe (g₁ a m) (g₂ a m)) (a : Array RuntimeValue)
    (m : MemoryState) : FLe (checkedRun T f g₁ a m) (checkedRun T f g₂ a m) := by
  unfold checkedRun
  split
  · unfold checkRes
    rcases h a m with h | h
    · rw [h]; exact .inl rfl
    · rw [h]; exact .inr rfl
  · exact .inr rfl

theorem layer_fle {c₁ c₂ : CallOracle} (hc : OFLe c₁ c₂) {F F' : Nat} (hF : F ≤ F') :
    ∀ fs, OFLe (layer (checkedRun T) T F c₁ fs) (layer (checkedRun T) T F' c₂ fs)
  | [] => hc
  | f :: fs => fun s a m => by
    simp only [layer]
    split
    · exact checkedRun_fle f (fun a m => Arena.run_mono hc hF f a m) a m
    · exact layer_fle hc hF fs s a m

/-- A layer over an oracle that fails at the names of the layer keeps its answers. -/
theorem layer_ext {c c' : CallOracle} (hc : OFLe c c') (F : Nat) :
    ∀ fs : List MFunc, (∀ f ∈ fs, ∀ a m, c (sym f.name) a m = .fail none) → OFLe c (layer (checkedRun T) T F c' fs)
  | [], _ => hc
  | f :: fs, h => fun s a m => by
    simp only [layer]
    split
    · rename_i hs; subst hs; exact .inl (h f (List.mem_cons_self ..) a m)
    · exact layer_ext hc F fs (fun g hg => h g (List.mem_cons_of_mem _ hg)) s a m

theorem limbRuntimeC_fle (K : CallOracle) {F F' : Nat} (h : F ≤ F') :
    OFLe (limbRuntimeC (checkedRun T) T F K) (limbRuntimeC (checkedRun T) T F' K) :=
  layer_fle (fun _ _ _ => .inr rfl) h _

theorem recRuntimeC_fle (K : CallOracle) {F F' : Nat} (h : F ≤ F') : ∀ {n n' : Nat}, n ≤ n' →
    OFLe (recRuntimeC (checkedRun T) T F K n) (recRuntimeC (checkedRun T) T F' K n')
  | 0, 0, _ => limbRuntimeC_fle K h
  | 0, n' + 1, _ => layer_ext (recRuntimeC_fle K h (Nat.zero_le n')) F' _ fun f hf a m =>
      limbRuntimeC_rec _ T F K _ (List.mem_map_of_mem hf) a m
  | _ + 1, 0, hn => absurd hn (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, hn => layer_fle (recRuntimeC_fle K h (Nat.le_of_succ_le_succ hn)) h _

theorem cntRuntime_fle (K : CallOracle) : MonoC fun F => cntRuntime (checkedRun T) T F K := by
  intro F F' h
  unfold cntRuntime bigRuntimeC lowRuntimeC midRuntimeC
  exact layer_fle (layer_fle (layer_fle (layer_fle (recRuntimeC_fle K h h) h _) h _) h _) h _

/-- What the functions of each layer call. -/
def base0 : List String := ["pg_free", "pg_alloc"] ++ (kernelNames ++ arrKernels)
def names (fs : List MFunc) : List String := fs.map (·.name)

theorem names_ok : (∀ n ∈ base0, ∀ f ∈ cntFns, n ≠ f.name) ∧
    (∀ f ∈ limbFnsC, callsInB base0 f.blocks = true) ∧
    (∀ f ∈ recFnsC, callsInB (base0 ++ names limbFnsC ++ names recFnsC) f.blocks = true) ∧
    (∀ f ∈ midFnsC, callsInB (base0 ++ names limbFnsC ++ names recFnsC) f.blocks = true) ∧
    (∀ f ∈ mulFnsC, callsInB (base0 ++ names limbFnsC ++ names recFnsC ++ names midFnsC) f.blocks = true) ∧
    (∀ f ∈ bigFnsC, callsInB (base0 ++ names limbFnsC ++ names recFnsC ++ names midFnsC ++ names mulFnsC) f.blocks =
      true) ∧
    (∀ f ∈ glFnsC, callsInB (base0 ++ names limbFnsC ++ names recFnsC ++ names midFnsC ++ names mulFnsC ++
      names bigFnsC) f.blocks = true) := by decide +kernel

/-- The names of a layer and of those below it are not names of the layers above. -/
theorem names_dis :
    (∀ n ∈ names limbFnsC, ∀ g ∈ recFnsC ++ (midFnsC ++ (mulFnsC ++ (bigFnsC ++ glFnsC))), n ≠ g.name) ∧
    (∀ n ∈ base0 ++ names limbFnsC ++ names recFnsC, ∀ g ∈ midFnsC ++ (mulFnsC ++ (bigFnsC ++ glFnsC)), n ≠ g.name) ∧
    (∀ n ∈ base0 ++ names limbFnsC ++ names recFnsC ++ names midFnsC, ∀ g ∈ mulFnsC ++ (bigFnsC ++ glFnsC),
      n ≠ g.name) ∧
    (∀ n ∈ base0 ++ names limbFnsC ++ names recFnsC ++ names midFnsC ++ names mulFnsC, ∀ g ∈ bigFnsC ++ glFnsC,
      n ≠ g.name) ∧
    (∀ n ∈ base0 ++ names limbFnsC ++ names recFnsC ++ names midFnsC ++ names mulFnsC ++ names bigFnsC, ∀ g ∈ glFnsC,
      n ≠ g.name) := by decide +kernel

/-- **A function of the runtime calls the runtime**: what it returns with the runtime at the fuel `F`, the runtime at the
    fuel `F + 1` returns. At equal fuel this fails for `recFnsC`, whose calls take one from the depth. -/
theorem cntRuntime_fix (F : Nat) (K : CallOracle) {fn : MFunc} (hf : fn ∈ cntFns) (a : Array RuntimeValue)
    (m : MemoryState) :
    FLe (checkedRun T fn (PureVeir.Proof.runFuncCFG T (cntRuntime (checkedRun T) T F K) F fn) a m)
      (cntRuntime (checkedRun T) T (F + 1) K (sym fn.name) a m) := by
  obtain ⟨b0, c1, cr, c2, c3, c4, c5⟩ := names_ok
  obtain ⟨d0, d1, d2, d3, d4⟩ := names_dis
  have hR : cntRuntime (checkedRun T) T F K = layer (checkedRun T) T F (bigRuntimeC (checkedRun T) T F K) glFnsC := rfl
  have hB : bigRuntimeC (checkedRun T) T F K = layer (checkedRun T) T F (lowRuntimeC (checkedRun T) T F K) bigFnsC := rfl
  have hL : lowRuntimeC (checkedRun T) T F K = layer (checkedRun T) T F (midRuntimeC (checkedRun T) T F K) mulFnsC := rfl
  have hM : midRuntimeC (checkedRun T) T F K = layer (checkedRun T) T F (recRuntimeC (checkedRun T) T F K F) midFnsC := rfl
  have hI : limbRuntimeC (checkedRun T) T F K = layer (checkedRun T) T F (baseOracleC K) limbFnsC := rfl
  -- the upper layers do not answer the names of the lower ones
  have e4 : ∀ n, (∀ g ∈ glFnsC, n ≠ g.name) →
      cntRuntime (checkedRun T) T F K (sym n) = bigRuntimeC (checkedRun T) T F K (sym n) := fun n h => by
    rw [hR, layer_none _ _ _ _ h]
  have e3 : ∀ n, (∀ g ∈ bigFnsC ++ glFnsC, n ≠ g.name) →
      cntRuntime (checkedRun T) T F K (sym n) = lowRuntimeC (checkedRun T) T F K (sym n) := fun n h => by
    rw [e4 n fun g hg => h g (by simp [hg]), hB, layer_none _ _ _ _ fun g hg => h g (by simp [hg])]
  have e2 : ∀ n, (∀ g ∈ mulFnsC ++ (bigFnsC ++ glFnsC), n ≠ g.name) →
      cntRuntime (checkedRun T) T F K (sym n) = midRuntimeC (checkedRun T) T F K (sym n) := fun n h => by
    rw [e3 n fun g hg => h g (List.mem_append_right _ hg), hL, layer_none _ _ _ _ fun g hg => h g (by simp [hg])]
  have e1 : ∀ n, (∀ g ∈ midFnsC ++ (mulFnsC ++ (bigFnsC ++ glFnsC)), n ≠ g.name) →
      cntRuntime (checkedRun T) T F K (sym n) = recRuntimeC (checkedRun T) T F K F (sym n) := fun n h => by
    rw [e2 n fun g hg => h g (List.mem_append_right _ hg), hM, layer_none _ _ _ _ fun g hg => h g (by simp [hg])]
  have el : ∀ n, (∀ g ∈ recFnsC ++ (midFnsC ++ (mulFnsC ++ (bigFnsC ++ glFnsC))), n ≠ g.name) →
      cntRuntime (checkedRun T) T F K (sym n) = limbRuntimeC (checkedRun T) T F K (sym n) := fun n h => by
    rw [e1 n fun g hg => h g (List.mem_append_right _ hg),
      recRuntimeC_none _ _ _ _ fun g hg => h g (List.mem_append_left _ hg)]
  have e0 : ∀ n, (∀ g ∈ cntFns, n ≠ g.name) →
      cntRuntime (checkedRun T) T F K (sym n) = baseOracleC K (sym n) := fun n h => by
    rw [el n fun g hg => h g (List.mem_append_right _ hg), hI,
      layer_none _ _ _ _ fun g hg => h g (List.mem_append_left _ hg)]
  -- so each layer agrees with the whole runtime on the names below it
  have a0 : ∀ n ∈ base0, baseOracleC K (sym n) = cntRuntime (checkedRun T) T F K (sym n) := fun n hn =>
    (e0 n (b0 n hn)).symm
  have a1 : ∀ n ∈ base0 ++ names limbFnsC ++ names recFnsC,
      recRuntimeC (checkedRun T) T F K F (sym n) = cntRuntime (checkedRun T) T F K (sym n) := fun n hn =>
    (e1 n (d1 n hn)).symm
  have a2 : ∀ n ∈ base0 ++ names limbFnsC ++ names recFnsC ++ names midFnsC,
      midRuntimeC (checkedRun T) T F K (sym n) = cntRuntime (checkedRun T) T F K (sym n) := fun n hn =>
    (e2 n (d2 n hn)).symm
  have a3 : ∀ n ∈ base0 ++ names limbFnsC ++ names recFnsC ++ names midFnsC ++ names mulFnsC,
      lowRuntimeC (checkedRun T) T F K (sym n) = cntRuntime (checkedRun T) T F K (sym n) := fun n hn =>
    (e3 n (d3 n hn)).symm
  have a4 : ∀ n ∈ base0 ++ names limbFnsC ++ names recFnsC ++ names midFnsC ++ names mulFnsC ++ names bigFnsC,
      bigRuntimeC (checkedRun T) T F K (sym n) = cntRuntime (checkedRun T) T F K (sym n) := fun n hn =>
    (e4 n (d4 n hn)).symm
  -- the layers without recursion: an equation at the fuel `F`
  have eq : cntRuntime (checkedRun T) T F K (sym fn.name) =
      checkedRun T fn (PureVeir.Proof.runFuncCFG T (cntRuntime (checkedRun T) T F K) F fn) →
      FLe (checkedRun T fn (PureVeir.Proof.runFuncCFG T (cntRuntime (checkedRun T) T F K) F fn) a m)
        (cntRuntime (checkedRun T) T (F + 1) K (sym fn.name) a m) := fun h => by
    rw [← h]; exact cntRuntime_fle K (Nat.le_succ F) _ a m
  have mem : ∀ {fs : List MFunc}, fn ∈ fs → fn.name ∈ names fs := fun h => List.mem_map_of_mem h
  have hf' := hf
  simp only [cntFns, List.mem_append] at hf'
  rcases hf' with h | h | h | h | h | h
  · exact eq (by rw [el _ (d0 _ (mem h)), hI, layer_mem _ _ _ _ limbFnsC_names h, run_congr a0 (c1 fn h)])
  · have hu : cntRuntime (checkedRun T) T (F + 1) K (sym fn.name) = checkedRun T fn
        (PureVeir.Proof.runFuncCFG T (recRuntimeC (checkedRun T) T (F + 1) K F) (F + 1) fn) := by
      have hd := d1 _ (List.mem_append_right _ (mem h))
      unfold cntRuntime bigRuntimeC lowRuntimeC midRuntimeC
      rw [layer_none _ _ _ _ fun g hg => hd g (by simp [hg]), layer_none _ _ _ _ fun g hg => hd g (by simp [hg]),
        layer_none _ _ _ _ fun g hg => hd g (by simp [hg]), layer_none _ _ _ _ fun g hg => hd g (by simp [hg])]
      exact layer_mem _ _ _ _ recFnsC_names h
    rw [hu, ← run_congr a1 (cr fn h)]
    exact checkedRun_fle fn (fun a m => Arena.run_mono (recRuntimeC_fle K (Nat.le_succ F) (Nat.le_refl F))
      (Nat.le_succ F) fn a m) a m
  · exact eq (by rw [e2 _ (d2 _ (List.mem_append_right _ (mem h))), hM, layer_mem _ _ _ _ midFnsC_names h,
      run_congr a1 (c2 fn h)])
  · exact eq (by rw [e3 _ (d3 _ (List.mem_append_right _ (mem h))), hL, layer_mem _ _ _ _ mulFnsC_names h,
      run_congr a2 (c3 fn h)])
  · exact eq (by rw [e4 _ (d4 _ (List.mem_append_right _ (mem h))), hB, layer_mem _ _ _ _ bigFnsC_names h,
      run_congr a3 (c4 fn h)])
  · exact eq (by rw [hR, layer_mem _ _ _ _ glFnsC_names h, run_congr a4 (c5 fn h), ← hR])

theorem cntRuntime_base (F : Nat) (K : CallOracle) {n : String} (h : n ∈ base0) :
    cntRuntime (checkedRun T) T F K (sym n) = baseOracleC K (sym n) := by
  have b0 := names_ok.1 n h
  unfold cntRuntime bigRuntimeC lowRuntimeC midRuntimeC
  rw [layer_none _ _ _ _ fun g hg => b0 g (by simp [cntFns, hg]),
    layer_none _ _ _ _ fun g hg => b0 g (by simp [cntFns, hg]),
    layer_none _ _ _ _ fun g hg => b0 g (by simp [cntFns, hg]),
    layer_none _ _ _ _ fun g hg => b0 g (by simp [cntFns, hg]),
    recRuntimeC_none _ _ _ _ fun g hg => b0 g (by simp [cntFns, hg])]
  unfold limbRuntimeC
  rw [layer_none _ _ _ _ fun g hg => b0 g (by simp [cntFns, hg])]

/-- **The ideal runtime below `B`, without fuel.** -/
noncomputable def rtLim (T : MTy → TypeAttr) (B : Nat) : CallOracle :=
  limC fun F => cntRuntime (checkedRun T) T F (idealKB B)

theorem idealKB_eq {B : Nat} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    (hs : s ∉ arrKernels.map sym) (h : m.nextBase ≤ B) : idealKB B s a m = idealK s a m := by
  unfold idealKB; rw [ite_eq_left ⟨h, hs⟩]

theorem rtLim_kern {B : Nat} {n : String} (h : n ∈ kernelNames) (h1 : n ≠ "pg_alloc") (h2 : n ≠ "pg_free")
    (a : Array RuntimeValue) (m : MemoryState) : rtLim T B (sym n) a m = idealKB B (sym n) a m :=
  limC_const (cntRuntime_fle _) fun N => by
    dsimp only
    rw [cntRuntime_base _ _ (List.mem_append_right _ (List.mem_append_left _ h)), baseOracleC_kernel _ h h1 h2]

theorem model_ok {α : Type} {x : Interp α} {Q : α → Prop} (h : PureVeir.Proof.OkOrFail x Q) (hr : ∃ r, x = .ok r) :
    RcRet.OkOrFail x Q := RcEval.okOrFail_ok h hr

/-- **The runtime without fuel runs its own functions**, below `lim ≤ B`. -/
theorem rtLim_self {lim B : Nat} (hB : lim ≤ B) : RcRet.CntSelf T lim (rtLim T B) := by
  have hm := kernelOracle_models
  have hr := hm.runs
  refine ⟨fun a m => ?_, fun a m => ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, fun fn hf a m Q ha hQ h => ?_⟩
  · exact limC_const (cntRuntime_fle _) fun N => by
      dsimp only; rw [cntRuntime_base _ _ (by decide), baseOracleC_alloc]
  · exact limC_const (cntRuntime_fle _) fun N => by
      dsimp only; rw [cntRuntime_base _ _ (by decide), baseOracleC_free]
  · intro m rp ap bp as bs n hn hp
    rw [rtLim_kern (by decide) (by decide) (by decide), idealKB_eq (not_arr (by decide)) (Nat.le_trans hn hB), idealK_lin (by decide),
      idealExt_pos ⟨_, _, _, _, _, _, rfl, hp⟩]
    exact model_ok (hr.add _ _ _ _ _ _ _ hp) ⟨_, (hm.add.run hp).choose_spec.1⟩
  · intro m rp ap bp as bs n hn hp
    rw [rtLim_kern (by decide) (by decide) (by decide), idealKB_eq (not_arr (by decide)) (Nat.le_trans hn hB), idealK_lin (by decide),
      idealExt_pos ⟨_, _, _, _, _, _, rfl, hp⟩]
    exact model_ok (hr.sub _ _ _ _ _ _ _ hp) ⟨_, (hm.sub.run hp).choose_spec.1⟩
  · intro m rp up vp us vs hn hp
    rw [rtLim_kern (by decide) (by decide) (by decide), idealKB_eq (not_arr (by decide)) (Nat.le_trans hn hB), idealK_mul,
      idealExt_pos ⟨_, _, _, _, _, rfl, hp⟩]
    obtain ⟨m', ps, rv, e, -⟩ := hm.mul _ _ _ _ _ _ hp
    exact model_ok (hr.mul _ _ _ _ _ _ hp) ⟨_, e⟩
  · intro m rp up us sh lo hn hp
    rw [rtLim_kern (by decide) (by decide) (by decide), idealKB_eq (not_arr (by decide)) (Nat.le_trans hn hB), idealK_shift,
      idealExt_pos ⟨_, _, _, _, _, rfl, hp⟩]
    obtain ⟨m', rs, rv, e, -⟩ := hm.shift _ _ _ _ _ _ hp
    exact model_ok (hr.shift _ _ _ _ _ _ hp) ⟨_, e⟩
  · intro o m rp ap bp as bs n hn hp
    rw [rtLim_kern (by cases o <;> decide) (by cases o <;> decide) (by cases o <;> decide),
      idealKB_eq (not_arr (by cases o <;> decide)) (Nat.le_trans hn hB), idealK_lin (by cases o <;> decide),
      idealExt_pos ⟨_, _, _, _, _, _, rfl, hp⟩]
    refine model_ok (RcEval.kernelRuns_bit hr o _ _ _ _ _ _ _ hp) ?_
    cases o
    · obtain ⟨m', rv, e, -⟩ := hm.and _ _ _ _ _ _ _ hp; exact ⟨_, e⟩
    · obtain ⟨m', rv, e, -⟩ := hm.ior _ _ _ _ _ _ _ hp; exact ⟨_, e⟩
    · obtain ⟨m', rv, e, -⟩ := hm.xor _ _ _ _ _ _ _ hp; exact ⟨_, e⟩
  · obtain ⟨r, h1, h2⟩ := h
    obtain ⟨N, hN⟩ := run_limC (cntRuntime_fle _) h1
    refine ⟨r, limC_of_ok (N := N + 1) (cntRuntime_fle _) ?_, h2⟩
    exact (cntRuntime_fix N _ hf a m).ok_of
      (checkedRun_iff.2 ⟨ha.fit, hN _ _ (fun _ _ _ => .inr rfl) (Nat.le_refl _), (hQ r h2).conf⟩)

/-- **The entry points of the ideal runtime return within their bytes.** -/
theorem rtLim_entry {lim B : Nat} (hT : TOK T) (hB : lim ≤ B) : RcRet.Entry lim (rtLim T B) :=
  RcRet.entry_self hT (rtLim_self hB)

section
attribute [local instance] cntStart cntMode

/-- `pg_free_big` frees a counted number (the proof of `RcRet.runM_freeOK`). -/
theorem freeBigOK_self {lim : Nat} {E : CallOracle} (hT : TOK T) (hE : RcRet.CntSelf T lim E) :
    RcRet.FreeBigOK (E (sym "pg_free_big")) := by
  obtain ⟨pa, hP⟩ := hT.ptr
  intro m e n hc
  obtain ⟨j, -, -, hw, -⟩ := hc.digits
  have hj : j ∈ idxs e := by rw [idxs_num hw]; simp
  letI : LiveB := ⟨0⟩
  have f1 := RcRet.DFrame.trans (RcRet.DFrame.depth [e] m (m.depth + 1)) (RcRet.DFrame.kill_idx hj) fun _ h => h
  have f2 := RcRet.DFrame.trans f1 (RcRet.DFrame.kill_at e) fun _ h => h
  refine hE.pass freeBigFn (by simp [cntFns, limbFnsC]) _ m _ ⟨RcRet.tokP hT _, trivial⟩
    (fun r h => ⟨_, h.1, RcRet.tokP hT _⟩)
    ⟨_, RcRet.runFuncCFG_of 0 (freeBigFn_run hP hE.free hc hw 0), rfl,
      RcRet.DFrame.trans f2 (RcRet.DFrame.popFrame [e] _ m.depth) fun _ h => h, fun i hi o ho => ?_⟩
  simp only [MemoryState.popFrame, Array.getElem?_map, Option.map_eq_some_iff] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  have hd : o'.live = false := RcMain.Free.dead_two (m := { m with depth := m.depth + 1 }) (i := j) (j := e.i) (k := i)
    (by rw [idxs_num hw] at hi; simpa [or_comm] using hi) ho'
  split <;> first | rfl | exact hd

/-! ## The limit of the plain knot -/

theorem knotP_rt_mono {rt rt' : CallOracle} (h : OFLe rt rt') (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) :
    ∀ n, OFLe (knotP rt T fi fns n) (knotP rt' T fi fns n)
  | 0 => fun _ _ _ => .inr rfl
  | n + 1 => by
    show OFLe (limF _) (limF _)
    refine limF_mono rcGR_mono rcGR_mono (rcGR_le (Nat.le_refl fi) fun s a m => ?_)
    unfold tabR
    split
    · exact runFuncCFG_fle (knotP_rt_mono h fi fns n) _ _ _ _
    · exact h s a m

/-- The plain knot at the depth and the fuel `N`, over the runtime `rt N`. -/
noncomputable def chP (rt : Nat → CallOracle) (T : MTy → TypeAttr) (t : List (ByteArray × MFunc)) (N : Nat) :
    CallOracle := knotP (rt N) T N (fueled N t) N

/-- **The limit of the plain knot.** -/
noncomputable def limP (rt : Nat → CallOracle) (T : MTy → TypeAttr) (t : List (ByteArray × MFunc)) : CallOracle :=
  limC (chP rt T t)

variable {rt : Nat → CallOracle} {t : List (ByteArray × MFunc)}

theorem chP_mono (hr : MonoC rt) : MonoC (chP rt T t) := fun h =>
  (knotP_rt_mono (hr h) _ _ _).trans (knotR_mono h h h)

theorem chP_fix (N : Nat) (s : ByteArray) (a : Array RuntimeValue) (m : MemoryState) :
    chP rt T t N s a m = rcGR pgAlloc pgFreeModel T N
      (extR pgAlloc pgFreeModel (rt N) (fun _ g => g) T N (fueled N t) N) (chP rt T t N) s a m := knotR_fix N s a m

theorem limP_dec (hr : MonoC rt) {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : RcRet.runFuncCFG T (limP rt T t) 0 decFnNLit a m = .ok r) : limP rt T t (sym "pg_dec") a m = .ok r := by
  obtain ⟨N, hN⟩ := run_limC (chP_mono hr) h
  refine limC_of_ok (N := N) (chP_mono hr) ?_
  rw [chP_fix]
  simp only [rcGR, ite_true]
  exact hN _ _ (fun _ _ _ => .inr rfl) (by omega)

theorem limP_inc (hr : MonoC rt) {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : RcRet.runFuncCFG T (limP rt T t) 0 incFnLit a m = .ok r) : limP rt T t (sym "pg_inc") a m = .ok r := by
  obtain ⟨N, hN⟩ := run_limC (chP_mono hr) h
  refine limC_of_ok (N := N) (chP_mono hr) ?_
  rw [chP_fix]
  simp only [rcGR, ite_eq_right (sne (show "pg_inc" ≠ "pg_dec" by decide)), ite_true]
  exact hN _ _ (fun _ _ _ => .inr rfl) (by omega)

theorem limP_free (hr : MonoC rt) (a : Array RuntimeValue) (m : MemoryState) :
    limP rt T t (sym "pg_free") a m = pgFreeModel a m :=
  limC_const (chP_mono hr) fun N => by
    rw [chP_fix]
    simp only [rcGR, ite_eq_right (sne (show "pg_free" ≠ "pg_dec" by decide)),
      ite_eq_right (sne (show "pg_free" ≠ "pg_inc" by decide)), ite_true]

theorem limP_alloc (hr : MonoC rt) (a : Array RuntimeValue) (m : MemoryState) :
    limP rt T t (sym "pg_alloc") a m = pgAlloc a m :=
  limC_const (chP_mono hr) fun N => by
    rw [chP_fix]
    simp only [rcGR, ite_eq_right (sne (show "pg_alloc" ≠ "pg_dec" by decide)),
      ite_eq_right (sne (show "pg_alloc" ≠ "pg_inc" by decide)),
      ite_eq_right (sne (show "pg_alloc" ≠ "pg_free" by decide)), ite_true]

theorem chP_ext {s : ByteArray} (N : Nat) (h1 : s ≠ sym "pg_inc") (h2 : s ≠ sym "pg_dec") (h3 : s ≠ sym "pg_free")
    (h4 : s ≠ sym "pg_alloc") (a : Array RuntimeValue) (m : MemoryState) :
    chP rt T t N s a m = extR pgAlloc pgFreeModel (rt N) (fun _ g => g) T N (fueled N t) N s a m := by
  rw [chP_fix]
  simp only [rcGR, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

/-- A symbol that is not in the table is answered by the runtime. -/
theorem limP_rt (hr : MonoC rt) {s : ByteArray} (h1 : s ≠ sym "pg_inc") (h2 : s ≠ sym "pg_dec")
    (h3 : s ≠ sym "pg_free") (h4 : s ≠ sym "pg_alloc") (hf : ∀ N, (fueled N t).find? (fun q => q.1 == s) = none) :
    limP rt T t s = limC rt s := by
  funext a m
  exact limC_congr (chP_mono hr) hr fun N => by rw [chP_ext _ h1 h2 h3 h4]; simp only [extR, tabR, hf]

/-- **What a function of the table returns with the limit, the limit returns.** -/
theorem limP_tab (hr : MonoC rt) {s : ByteArray} {fn : MFunc} (h1 : s ≠ sym "pg_inc") (h2 : s ≠ sym "pg_dec")
    (h3 : s ≠ sym "pg_free") (h4 : s ≠ sym "pg_alloc")
    (hf : ∀ N, (fueled N t).find? (fun q => q.1 == s) = some (s, N, fn))
    {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : RcRet.runFuncCFG T (limP rt T t) 0 fn a m = .ok r) : limP rt T t s a m = .ok r := by
  obtain ⟨N, hN⟩ := run_limC (chP_mono hr) h
  refine limC_of_ok (N := N + 1) (chP_mono hr) ?_
  rw [chP_ext _ h1 h2 h3 h4]
  simp only [extR, tabR, hf]
  exact hN _ _ ((knotP_rt_mono (hr (Nat.le_succ N)) _ _ _).trans
    (knotR_mono (Nat.le_succ N) (Nat.le_succ N) (Nat.le_refl N))) (Nat.le_succ N)

theorem limP_runsInc (hr : MonoC rt) : RcRet.RunsAt T (limP rt T t) "pg_inc" incFnLit :=
  fun _ _ _ _ _ h _ => limP_inc hr h

theorem limP_runsDec (hr : MonoC rt) : RcRet.RunsAt T (limP rt T t) "pg_dec" decM := fun _ _ _ _ _ h _ => by
  have hd : decM = decFnNLit := rfl
  rw [hd] at h; exact limP_dec hr h

/-! ## The knot over the ideal runtime -/

theorem idealB_mono (B : Nat) : MonoC (idealB T B) := fun h s a m => by
  unfold idealB rtN
  split
  · exact cntRuntime_fle _ h s a m
  · exact .inr rfl

theorem limC_idealB (B : Nat) {s : ByteArray} (hs : IsRt s) : limC (idealB T B) s = rtLim T B s := by
  funext a m
  exact limC_congr (idealB_mono B) (cntRuntime_fle _) fun N => by
    unfold idealB rtN; rw [ite_eq_left hs]

/-- **The oracle of the total simulation**: the limit of the plain knot over the ideal runtime below `B`. -/
noncomputable def limI (T : MTy → TypeAttr) (B : Nat) (t : List (ByteArray × MFunc)) : CallOracle :=
  limP (idealB T B) T t

theorem limI_rt (B : Nat) {n : String} (hn : n ∈ "pg_free_big" :: cntNames)
    (hk : n ∉ natKernels.map (·.sym)) (hf : ∀ N, (fueled N t).find? (fun q => q.1 == sym n) = none) :
    limI T B t (sym n) = rtLim T B (sym n) := by
  have key : ∀ n ∈ "pg_free_big" :: cntNames, n ≠ "pg_inc" ∧ n ≠ "pg_dec" ∧ n ≠ "pg_free" ∧ n ≠ "pg_alloc" := by decide
  obtain ⟨n1, n2, n3, n4⟩ := key n hn
  have hr : IsRt (sym n) := by
    rcases List.mem_cons.1 hn with rfl | h
    · exact isRt_big
    · exact cntNames_rt n h hk
  exact (limP_rt (idealB_mono B) (sne n1) (sne n2) (sne n3) (sne n4) hf).trans (limC_idealB B hr)

theorem limI_freeOK [LiveB] (hT : TOK T) (B : Nat)
    (hf : ∀ N, (fueled N t).find? (fun q => q.1 == sym "pg_free_big") = none) : RcRet.FreeOK (limI T B t) :=
  ⟨limP_free (idealB_mono B), fun _ => by
    rw [limI_rt B (by simp) (by decide) hf]; exact freeBigOK_self hT (rtLim_self (Nat.le_refl B))⟩

/-- **The entry points return through the limit**, in memories below `lim ≤ B`. -/
theorem limI_cnt [RcRet.LimB] (hT : TOK T) {B : Nat} (hB : RcRet.LimB.lim ≤ B)
    (hf : ∀ s ∈ "pg_free_big" :: cntNames, ∀ n, (fueled n t).find? (fun q => q.1 == sym s) = none) :
    RcRet.RtCnt cntRep (limI T B t) := by
  have h := rtLim_entry (T := T) hT hB
  have k : ∀ s, s ∈ "pg_free_big" :: cntNames ∧ s ∉ natKernels.map (·.sym) → limI T B t (sym s) = rtLim T B (sym s) :=
    fun s hs => limI_rt B hs.1 hs.2 (hf s hs.1)
  refine RcRet.rtCnt_of_entry ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun o => ?_, ?_, ?_, ?_⟩
  · rw [k _ (by decide)]; exact h.add
  · rw [k _ (by decide)]; exact h.sub
  · rw [k _ (by decide)]; exact h.mul
  · rw [k _ (by decide)]; exact h.div
  · rw [k _ (by decide)]; exact h.mod
  · rw [k _ (by decide)]; exact h.eq
  · rw [k _ (by decide)]; exact h.lt
  · rw [k _ (by decide)]; exact h.le
  · rw [k _ (by decide)]; exact h.word
  · rw [k _ (by decide)]; exact h.ovf
  · rw [k _ (by decide)]; exact h.pow
  · rw [k _ (by decide)]; exact h.shl
  · rw [k _ (by decide)]; exact h.shr
  · rw [k _ (by cases o <;> decide)]; exact h.bit o
  · rw [k _ (by decide)]; exact h.gcd
  · rw [k _ (by decide)]; exact h.log2
  · rw [k _ (by decide)]; exact h.freeBig

end

end PureVeir.Proof.RcNumR
