module

public import PureVeir.Proof.Loop.CntRt
public import PureVeir.Proof.Loop.Knot
public import PureVeir.Proof.RcNumRt.MainCnt
import all Veir.Interpreter.Memory

/-!
# The program theorem of the counted route with loops

`rcCnt_module_loop` is `rcCnt_module` for the module `loopMod lp C`: with `lp` every self tail call of the counted
program is a jump, also behind an `inc` or a `dec`. The premises are those of `rcCnt_module` with the computed
checks on the table with loops, and the computed check `loopOKT` of the pass. No premise on the kernels is added.

The proof compares the knot over the table with loops and the runtime of the module with the knot over the table
with calls and the runtime over the ideal kernels (`knotF_loop`), and applies `rcMain_num_freed` to the second.
-/

@[expose] public section

namespace PureVeir.Proof.Loop

open PureVeir.Proof.RcLink PureVeir.Proof.Mpn.Cnt
open PureVeir.Proof.Mpn (KernelRuns guardOracle guardExt_eq checkedRun checkedRun_ok moduleKernels)
open PureVeir.Proof.RcBig (tagsNB)
open PureVeir.Proof.RcBig.RcLink (binRt)
open PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Free PureVeir.Proof.RcMain.Free.CntLink
open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof

attribute [local instance] cntStart cntMode

variable {T : MTy → TypeAttr} {φ : Nat → Nat} {m₁ m₂ : MemoryState}

/-! ## The limit -/

variable {fi : Nat} {E₁ E₂ c₁ c₂ : CallOracle} {B₁ B₂ : Mpn.Ext}

theorem rcF_resp (hE : ∀ s, s ≠ sym "pg_inc" → s ≠ sym "pg_dec" → s ≠ sym "pg_free" → s ≠ sym "pg_alloc" →
    Resp (E₁ s) (E₂ s)) (hc : RespO c₁ c₂) : RespO (Free.rcF T fi [] E₁ c₁) (Free.rcF T fi [] E₂ c₂) := by
  intro s φ hφ a m₁ m₂ h
  simp only [Free.rcF, List.find?_nil]
  split
  · exact runFunc_same hc (Nat.le_refl _) incFnLit φ hφ a m₁ m₂ h
  split
  · exact runFunc_same hc (Nat.le_refl _) decM φ hφ a m₁ m₂ h
  split
  · exact pgFreeModel_resp φ hφ a m₁ m₂ h
  split
  · exact pgAlloc_resp φ hφ a m₁ m₂ h
  · rename_i h1 h2 h3 h4
    exact hE s h1 h2 h3 h4 φ hφ a m₁ m₂ h

theorem rcLim_resp (hE : ∀ s, s ≠ sym "pg_inc" → s ≠ sym "pg_dec" → s ≠ sym "pg_free" → s ≠ sym "pg_alloc" →
    Resp (E₁ s) (E₂ s)) : RespO (Free.rcLim T fi [] E₁) (Free.rcLim T fi [] E₂) := by
  have hfix : Free.rcF T fi [] E₂ (Free.rcLim T fi [] E₂) = Free.rcLim T fi [] E₂ :=
    funext fun s => funext fun a => funext fun m => Free.rcLim_fix s a m
  have hk : ∀ k, RespO (Free.rcChain T fi [] E₁ k) (Free.rcLim T fi [] E₂) := by
    intro k
    induction k with
    | zero => exact fun s => resp_fail _
    | succ k ih => rw [← hfix]; exact rcF_resp hE ih
  intro s φ hφ a m₁ m₂ h
  by_cases hex : ∃ k, Free.rcChain T fi [] E₁ k s a m₁ ≠ .fail none
  · obtain ⟨k, hn⟩ := hex
    rw [Free.rcLim_eq hn]; exact hk k s φ hφ a m₁ m₂ h
  · have e : Free.rcLim T fi [] E₁ s a m₁ = .fail none := by unfold Free.rcLim; rw [dite_eq_right hex]
    rw [e]; exact .fail

/-! ## The knot -/

/-- The answers of a level above 0. -/
def extF (T : MTy → TypeAttr) (B : Mpn.Ext) (E : CallOracle) (fns : List (ByteArray × Nat × MFunc)) (c : CallOracle) :
    CallOracle := fun s a m =>
  match fns.find? (fun q => q.1 == s) with
  | some q => runFuncCFG T c q.2.1 q.2.2 a m
  | none => restF B E s a m

theorem knotF_succ (B : Mpn.Ext) (E : CallOracle) (fns : List (ByteArray × Nat × MFunc)) (n : Nat) :
    knotF T fi B E fns (n + 1) = Free.rcLim T fi [] (extF T B E fns (knotF T fi B E fns n)) := by
  rw [knotF]; rfl

theorem extF_some {B : Mpn.Ext} {E c : CallOracle} {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray}
    {q : ByteArray × Nat × MFunc} (h : fns.find? (fun q => q.1 == s) = some q) :
    extF T B E fns c s = runFuncCFG T c q.2.1 q.2.2 := by
  funext a m; simp only [extF, h]

theorem extF_none {B : Mpn.Ext} {E c : CallOracle} {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray}
    (h : fns.find? (fun q => q.1 == s) = none) : extF T B E fns c s = restF B E s := by
  funext a m; simp only [extF, h]

theorem restF_resp (hB : Resp B₁ B₂) (hE : RespO E₁ E₂) : RespO (restF B₁ E₁) (restF B₂ E₂) := by
  intro s φ hφ a m₁ m₂ h
  unfold restF
  split
  · exact hB φ hφ a m₁ m₂ h
  · exact hE s φ hφ a m₁ m₂ h

theorem find_loopT_if (lp : Bool) (t : List (ByteArray × MFunc)) (s : ByteArray) :
    (loopT lp t).find? (fun q => q.1 == s) = (t.find? fun q => q.1 == s).map fun q => (q.1, loopFnIf lp q.2) := by
  unfold loopT; rw [List.find?_map]; rfl

/-- **S1 for the counted knot**: over the table with loops it refines, up to the frame numbers, the knot over the
    table with calls, for runtimes that keep the relation. -/
theorem knotF_loop (hB : Resp B₁ B₂) (hE : RespO E₁ E₂) {lp : Bool} {t : List (ByteArray × MFunc)}
    (hck : loopOKT lp t = true) (hbig : t.find? (fun q => q.1 == sym "pg_free_big") = none) {g fu B : Nat}
    (hle : ∀ q ∈ t, q.2.blocks.length + 1 ≤ B) (hfu : g + B ≤ fu) :
    ∀ (n N : Nat), n * (g + 1) ≤ N → RespO (knotF T fi B₁ E₁ (fueled g (loopT lp t)) n)
      (knotF T fi B₂ E₂ (fueled fu t) N)
  | 0, N, _ => by
    have h0 : RespO (fun _ _ _ => .fail none) E₂ := fun s => resp_fail _
    cases N with
    | zero => unfold knotF; exact rcLim_resp fun s _ _ _ _ => restF_resp hB (fun s => resp_fail _) s
    | succ N =>
      rw [knotF_succ]
      unfold knotF
      refine rcLim_resp fun s _ _ _ _ => ?_
      by_cases hs : s = sym "pg_free_big"
      · subst hs
        rw [extF_none (by rw [find_fueled, hbig]; rfl)]
        exact restF_resp hB h0 _
      · have e : restF B₁ (fun _ _ _ => .fail none) s = fun _ _ => .fail none := by
          funext a m; unfold restF; rw [ite_eq_right hs]
        rw [e]; exact resp_fail _
  | n + 1, N, hN => by
    have hN' : n * (g + 1) + g + 1 ≤ N := by rw [Nat.add_mul] at hN; omega
    obtain ⟨N, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
    have ih := knotF_loop hB hE hck hbig hle hfu n
    rw [knotF_succ, knotF_succ]
    refine rcLim_resp fun s h1 h2 h3 h4 => ?_
    cases hq : t.find? (fun q => q.1 == s) with
    | none =>
      rw [extF_none (by rw [find_fueled, find_loopT_if, hq]; rfl), extF_none (by rw [find_fueled, hq]; rfl)]
      exact restF_resp hB hE s
    | some q =>
      have hmem := List.mem_of_find?_eq_some hq
      have hqs : q.1 = s := by simpa using List.find?_some hq
      have hf : (fueled fu t).find? (fun q => q.1 == s) = some (q.1, fu, q.2) := by rw [find_fueled, hq]; rfl
      rw [extF_some (q := (q.1, g, loopFnIf lp q.2)) (by rw [find_fueled, find_loopT_if, hq]; rfl), extF_some hf]
      have hlen := hle q hmem
      cases lp with
      | false => exact runFunc_same (ih N (by omega)) (by dsimp only; omega) q.2
      | true =>
        have hq2 := List.all_eq_true.1 (by simpa [loopOKT] using hck : (t.all fun q =>
          decide (q.1 = sym q.2.name) && loopOK q.2) = true) q hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hq2
        refine loop_resp (lev := n * (g + 1)) (O := fun L => knotF T fi B₂ E₂ (fueled fu t) L)
          (fu := fu) hq2.2 (fun L hL => ih L hL) (fun _ L _ a m => ?_) (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega)
        have hs : sym q.2.name = s := by rw [← hq2.1, hqs]
        show knotF T fi B₂ E₂ (fueled fu t) (L + 1) (sym q.2.name) a m = _
        rw [hs, knotF_succ, Free.rcLim_other h1 h2 h3 h4, extF_some hf]

/-! ## The runtime behind its guards -/

theorem binRt_resp (h : RespW c₁ c₂) : RespO (binRt c₁) (binRt (guardOracle c₂)) := by
  have hdis : ∀ n ∈ rtNames, n ∉ weakNames := by decide +kernel
  intro s φ hφ a m₁ m₂ hm
  unfold binRt
  split
  · rename_i hs
    have hnw : s ∉ weakNames.map sym := by
      intro hw
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hs.1
      obtain ⟨k, hk, e⟩ := List.mem_map.1 hw
      exact hdis n hn (sym_inj e ▸ hk)
    show Ref _ (c₁ s a m₁) (Mpn.guardExt (c₂ s) a m₂)
    rw [guardExt_eq (hm.nla₂ hφ)]
    exact (h s).2 hnw φ hφ a m₁ m₂ hm
  · exact .fail

/-! ## The result -/

theorem MR.bytesVal (h : MR φ m₁ m₂) {b k v : Nat} (hb : BytesVal m₂ b k v) : BytesVal m₁ b k v :=
  ⟨hb.1, fun j hj => by rw [← h.byte]; exact hb.2 j hj⟩

theorem MR.objAt (h : MR φ m₁ m₂) {i a s : Nat} (ho : ObjAt m₂ i a s) : ObjAt m₁ i a s := by
  obtain ⟨o', h1, h2, h3, h4, h5, h6⟩ := ho
  obtain ⟨o, g1, g2, g3, g4, g5⟩ := h.get_inv h1
  have hl : o.live = true := by rw [← g4]; exact h2
  have hf := g5 hl
  rw [h3] at hf
  exact ⟨o, g1, hl, by simpa using hf.symm, by rw [← g2]; exact h4, by rw [← g3]; exact h5, h6⟩

theorem MR.scalarAt (h : MR φ m₁ m₂) {a k w : Nat} (hs : ScalarAt m₂ a k w) : ScalarAt m₁ a k w :=
  ⟨hs.1, h.heapHolds hs.2.1, fun i hi => by rw [← h.byte]; exact hs.2.2 i hi⟩

theorem MR.cntObj (h : MR φ m₁ m₂) {a d : Nat} {ls : List Nat} (hc : CntObj m₂ a d ls) : CntObj m₁ a d ls :=
  ⟨hc.even, h.heapHolds hc.holds, h.scalarAt hc.tag, h.scalarAt hc.sign, h.scalarAt hc.size, h.scalarAt hc.digits,
    ⟨h.heapHolds hc.limbs.1, hc.limbs.2.1, fun k hk j hj => by rw [← h.byte]; exact hc.limbs.2.2 k hk j hj⟩, hc.low⟩

/-- An object of the first memory is one of the second, with the same place; a live heap object stays one. -/
theorem MR.excl (h : MR φ m₁ m₂) {i a s : Nat} (he : ∀ (j : Nat) (o : MemoryObject), m₂.objects[j]? = some o →
    j ≠ i → 0 < o.size → o.base.toNat + o.size ≤ a ∨ a + s ≤ o.base.toNat) (j : Nat) (o : MemoryObject)
    (ho : m₁.objects[j]? = some o) (hj : j ≠ i) (hs : 0 < o.size) :
    o.base.toNat + o.size ≤ a ∨ a + s ≤ o.base.toNat := by
  obtain ⟨o', g1, g2, g3, -⟩ := h.get ho
  rw [← g2, ← g3]; exact he j o' g1 hj (by rw [g3]; exact hs)

theorem MR.cNum (h : MR φ m₁ m₂) {e : CEnt} {n : Nat} (hc : CNum m₂ e n) : CNum m₁ e n := by
  refine ⟨hc.even, hc.ne0, hc.size, h.objAt hc.obj, fun j o ho h1 h2 h3 h4 => ?_, h.bytesVal hc.count,
    h.bytesVal hc.tag, h.bytesVal hc.mid, h.excl hc.excl, ?_, fun hs => ?_⟩
  · obtain ⟨o', g1, g2, g3, g4, g5⟩ := h.get ho
    exact hc.uniq j o' g1 (by rw [g2]; exact h1) (by rw [g5 h3, h2]; rfl) (by rw [g4]; exact h3)
      (by rw [g3]; exact h4)
  · obtain ⟨j, b, s, d, l, h1, h2, h3, h4, h5, h6, h7⟩ := hc.arr
    exact ⟨j, b, s, d, l, h1, h2, h.objAt h3, h.bytesVal h4, h.bytesVal h5, h6, h.excl h7⟩
  · obtain ⟨j, b, s, h1, h2, h3⟩ := hc.start hs
    exact ⟨j, b, s, h1, h.objAt h2, h.bytesVal h3.1, h3.2⟩

/-- **The conclusion of the run theorem goes from the second memory to the first.** -/
theorem runFreed_mr {b k : Nat} {r₁ r₂ : MemoryState × Array RuntimeValue} (hv : r₁.2 = r₂.2)
    (h : MR φ r₁.1 r₂.1) (hr : RunFreed b k r₂) : RunFreed b k r₁ := by
  obtain ⟨p, h1, h2, h3, h4, h5⟩ := hr
  refine ⟨p, h1, hv.trans h2, h.heapInv h3, ?_, ?_⟩
  · rcases h4 with h4 | ⟨h4, h6, d, ls, h7, h8⟩
    · exact .inl h4
    · exact .inr ⟨h4, h6, d, ls, h.cntObj h7, h8⟩
  · rcases h5 with ⟨h5, h6, h7⟩ | ⟨h5, e, h6, h7, h8⟩
    · refine .inl ⟨h5, h6, fun i o ho hi hf => ?_⟩
      cases hl : o.live with
      | false => rfl
      | true =>
        obtain ⟨o', g1, -, -, g4, g5⟩ := h.get ho
        have := h7 i o' g1 hi (by rw [g5 hl, hf]; rfl)
        rw [g4, hl] at this; cases this
    · refine .inr ⟨h5, e, h6, h.cNum h7, fun i o ho hi hf hl => ?_⟩
      obtain ⟨o', g1, -, -, g4, g5⟩ := h.get ho
      exact h8 i o' g1 hi (by rw [g5 hl, hf]; rfl) (by rw [g4]; exact hl)

/-! ## The computed checks -/

/-- The functions that the knot over the table `t` runs. -/
def bodiesT (t : List (ByteArray × MFunc)) : List MFunc := incFnLit :: decFnNLit :: t.map (·.2)

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}

/-- `rcShapesNB` for a table: the functions that the knot runs have their shapes in the parsed module. -/
def shapesNT (M : ModuleEnv vctx) (T : MTy → TypeAttr) (t : List (ByteArray × MFunc)) : Bool :=
  (bodiesT t).all (shapedB M T t)

/-- `rcModNB` with loops: the functions that the knot runs are functions of the module with loops. -/
def modNL (lp : Bool) (t : List (ByteArray × MFunc)) (C : Compiled) : Bool :=
  (bodiesT (loopT lp t)).all fun fn => !fn.blocks.isEmpty &&
    (loopMod lp C).module.funcs.any fun fn' => decide (fn' = fn)

/-- `numShapesB` with loops: the functions of the module with loops have their shapes in the parsed module. -/
def numShapesL (M : ModuleEnv vctx) (T : MTy → TypeAttr) (lp : Bool) (t : List (ByteArray × MFunc))
    (C : Compiled) : Bool :=
  (loopMod lp C).module.funcs.all fun fn => fn.blocks.isEmpty ||
    ((!decide (fn ∈ cntFns) || funcShapedA M T cntTy fn (vmList M fn) (ptrList M fn)) &&
      (decide (fn ∈ cntFns ∧ fn ∉ bodiesT (loopT lp t)) || shapedB M T (loopT lp t) fn))

theorem tailArgs_last {self : String} {bs : List MBlock} {b : MBlock} {o : MOp}
    (hb : b.ops.toList.getLast? = some o) (ho : ∀ r ty as, o ≠ .call r ty self as) : tailArgs self bs b = none := by
  unfold tailArgs
  rw [hb]
  split
  · rename_i r ty f args he
    rw [ite_eq_right]
    rintro ⟨rfl, -⟩
    exact ho r ty args (Option.some.inj he)
  · rfl

/-- **A stub has no self tail call**, for every entry that is not named as the function it ends with. -/
theorem stubFn_loop {A : ArrCall} (hA : A.sym ≠ "pg_limbs_nat") :
    loopFn (Prim.Arr.stubFn A) = Prim.Arr.stubFn A := by
  open Prim.Arr in
  have h1 : tailArgs A.sym [stEntry A, stGo A, stNo] (stEntry A) = none :=
    tailArgs_last (o := .icmp (Prim.rg .e 0) 0 (.i 64) (Prim.rg .c A.args.length) (Prim.rg .z 0))
      (by simp [stEntry, List.getLast?_cons, List.getLast?_append]) (fun _ _ _ h => by cases h)
  have h2 : tailArgs A.sym [stEntry A, stGo A, stNo] (stGo A) = none :=
    tailArgs_last (o := .call (Prim.rg .h 0) .ptr "pg_limbs_nat" [(Prim.rg .d 0, .ptr), (Prim.rg .n 1, .i 64)])
      (by simp [stGo, goOps, List.getLast?_cons, List.getLast?_append])
      (fun r ty as h => by injection h with _ _ h; exact hA h.symm)
  have h3 : tailArgs A.sym [stEntry A, stGo A, stNo] stNo = none :=
    tailArgs_last rfl (fun _ _ _ h => by cases h)
  unfold loopFn stubFn
  dsimp only
  split
  · rfl
  · simp only [List.any_cons, List.any_nil, h1, h2, h3, Option.isSome_none, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte]

/-- **The runtime has no self tail call**: the pass keeps its functions. -/
theorem cntFns_loop : ∀ fn ∈ cntFns, loopFn fn = fn := by
  intro f hf
  have key : ∀ l : List MFunc, (l.all fun f => decide (loopFn f = f)) = true → f ∈ l → loopFn f = f :=
    fun l h hm => of_decide_eq_true (List.all_eq_true.mp h f hm)
  unfold cntFns bigFnsC at hf
  simp only [List.mem_append (s := limbFnsC), List.mem_append (s := recFnsC), List.mem_append (s := midFnsC),
    List.mem_append (s := mulFnsC), List.mem_append (t := glFnsC), List.mem_append (t := arrCalls.map Prim.Arr.stubFn)] at hf
  rcases hf with h | h | h | h | (h | h) | h
  · exact key _ (by decide +kernel) h
  · exact key _ (by decide +kernel) h
  · exact key _ (by decide +kernel) h
  · exact key _ (by decide +kernel) h
  · exact key _ (by decide +kernel) h
  · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp h
    exact stubFn_loop ((show ∀ A ∈ arrCalls, A.sym ≠ "pg_limbs_nat" by decide) A hA)
  · exact key _ (by decide +kernel) h

theorem cntFns_mem {C : Compiled} (hC : ∀ fn ∈ cntFns, fn ∈ C.module.funcs) (lp : Bool) :
    ∀ fn ∈ cntFns, fn ∈ (loopMod lp C).module.funcs := by
  intro fn hfn
  rw [loopMod_funcs]
  refine List.mem_map.2 ⟨fn, hC fn hfn, ?_⟩
  cases lp with
  | false => rfl
  | true => exact cntFns_loop fn hfn

theorem shapesNT_sound {t : List (ByteArray × MFunc)} (h : shapesNT M T t = true) (fuel : Nat) :
    CntLink.RcShapedN M T (fueled fuel t) := by
  have hall := List.all_eq_true.1 h
  have hd : tyFor (fueled 0 t) decFnNLit = tyPtrAll := by
    unfold tyFor; rw [ite_eq_left (by decide)]
  unfold CntLink.RcShapedN
  rw [tyFor_fueled fuel]
  refine ⟨shapedB_sound (hall _ (by simp [bodiesT])), hd ▸ shapedB_sound (hall _ (by simp [bodiesT])),
    fun q hq => ?_⟩
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  exact shapedB_sound (hall _ (by
    simp only [bodiesT, List.mem_cons]
    exact .inr (.inr (List.mem_map.2 ⟨q', hq', rfl⟩))))

theorem cntShapesB_loop {C : Compiled} {lp : Bool} {t : List (ByteArray × MFunc)}
    (hC : ∀ fn ∈ cntFns, fn ∈ C.module.funcs) (hsh : numShapesL M T lp t C = true) : cntShapesB M T = true := by
  refine List.all_eq_true.2 fun fn hfn => ?_
  have h := List.all_eq_true.1 hsh fn (cntFns_mem hC lp fn hfn)
  rw [cntFns_blocks fn hfn, Bool.false_or, Bool.and_eq_true, decide_eq_true hfn] at h
  simpa using h.1

theorem shapesNT_loop {C : Compiled} {lp : Bool} {t : List (ByteArray × MFunc)} (h : modNL lp t C = true)
    (hsh : numShapesL M T lp t C = true) : shapesNT M T (loopT lp t) = true := by
  refine List.all_eq_true.2 fun fn hfn => ?_
  have h1 := List.all_eq_true.1 h fn hfn
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq] at h1
  obtain ⟨hb, fn', hm, rfl⟩ := h1
  have h2 := List.all_eq_true.1 hsh fn' hm
  rw [hb, Bool.false_or, Bool.and_eq_true] at h2
  have h3 := h2.2
  rwa [decide_eq_false (p := fn' ∈ cntFns ∧ fn' ∉ bodiesT (loopT lp t)) fun h => h.2 hfn, Bool.false_or] at h3

/-! ## The run theorems -/

section
variable {ds : List (Decl .impure)} {Cs Bs : List Name} {lp : Bool}

theorem loopT_fst (t : List (ByteArray × MFunc)) : (loopT lp t).map (·.1) = t.map (·.1) := by
  unfold loopT; rw [List.map_map]; rfl

/-- The declaration `root` meets its specification in the counted knot over the table `t`, at every fuel and level. -/
def RootSpecC (T : MTy → TypeAttr) (ds : List (Decl .impure)) (Cs : List Name) (t : List (ByteArray × MFunc))
    (root : Name) : Prop :=
  ∀ [LiveB] [NumRt], RtCnt cntRep NumRt.rt → ∀ fi fuel n,
    Free.CallSpecC (rtF ds) (RC.rcProg (progC ds) true) (Free.knotRC T fi (fueled fuel t) n) root (arC ds root)
      (costF (progC ds) root) (PreE (progC ds) Cs (arC ds) root)

theorem rootSpecC_table (hT : TOK T) (h : rcFragB ds Cs Bs = true) (hcomp : compB ds = true) (htag : tagsNB ds = true)
    (hbig : "pg_free_big" ∉ namesC ds Cs Bs) {root : Name} (hroot : root ∈ ds.map (·.name)) :
    RootSpecC T ds Cs (tableC ds Cs Bs) root := by
  intro _ _ hC fi fuel n
  obtain ⟨_, h8⟩ := hT.int 8
  obtain ⟨_, h16⟩ := hT.int 16
  obtain ⟨_, h32⟩ := hT.int 32
  obtain ⟨_, h64⟩ := hT.int 64
  obtain ⟨_, hp⟩ := id hT.ptr
  exact callSpecC_of_rcCheck h8 h32 h16 h64 hp fi fuel h hcomp (fun _ => htag) (fun _ => hbig) hC n root hroot

variable {t : List (ByteArray × MFunc)}

/-- **The run of the counted knot with loops over any table**, from the specification of `root` with calls. -/
theorem rcCnt_freed_loopT (hT : TOK T) {K : CallOracle} (hK : KernelRuns K) (hA : ArrRuns K)
    (h : rcFragB ds Cs Bs = true) (hfst : t.map (·.1) = (namesC ds Cs Bs).map sym)
    (hbig : "pg_free_big" ∉ namesC ds Cs Bs) (hL : loopOKT lp t = true) {root : Name}
    (hS : RootSpecC T ds Cs t root) (har : arC ds root = 0) {n₀ k : Nat}
    (hev : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) (F fi fuel n : Nat) :
    OkOrFail (knotF T fi (cntRuntime (checkedRun T) T F K (sym "pg_free_big"))
      (binRt (cntRuntime (checkedRun T) T F K)) (fueled fuel (loopT lp t)) n
      (sym (mangle (nameStr root))) #[] m) (RunFreed m.objects.size k) := by
  have hC : RtCnt cntRep (binRt (guardOracle (cntRuntime (checkedRun T) T F idealK))) :=
    rtCnt_bin (rtCnt_cntRuntime (checkedRun_ok T) hT.int hT.ptr F idealK_runs idealK_arrRuns)
  letI R : NumRt := ⟨binRt (guardOracle (cntRuntime (checkedRun T) T F idealK)),
    cntRuntime (checkedRun T) T F idealK (sym "pg_free_big"),
    fun _ => cntRuntime_freeOK (checkedRun_ok T) hT.ptr F _⟩
  have hW := cntRuntime_resp (T := T) hK hA F
  have hnw : sym "pg_free_big" ∉ weakNames.map sym := by decide +kernel
  have hbf : t.find? (fun q => q.1 == sym "pg_free_big") = none := by
    have h1 := tabC_none hfst hbig 0
    rw [find_fueled] at h1
    simpa using h1
  have hrel := knotF_loop (T := T) (fi := fi) ((hW _).2 hnw) (binRt_resp hW) hL hbf (g := fuel) le_maxBlocks
    (Nat.le_refl _) n _ (Nat.le_refl _) (sym (mangle (nameStr root))) id (fun _ _ h => h) #[] m m (MR.start hnla)
  have hnum := rcMain_num_freed_spec h
    (letI : LiveB := ⟨m.objects.size⟩; hS hC fi (fuel + maxBlocks t) (n * (fuel + 1))) har hev hcost hinv hgl
  rw [← knotF_rc R] at hnum
  change OkOrFail (knotF T fi (cntRuntime (checkedRun T) T F idealK (sym "pg_free_big"))
    (binRt (guardOracle (cntRuntime (checkedRun T) T F idealK))) _ _ _ _ _) _ at hnum
  rcases hrel with ⟨e, he⟩ | ⟨e, he⟩ | ⟨r₁, r₂, h1, h2, h3, h4⟩
  · exact .inl ⟨e, he⟩
  · rw [he] at hnum; rcases hnum with ⟨_, h⟩ | ⟨_, h, -⟩ <;> cases h
  · rw [h2] at hnum
    rcases hnum with ⟨_, h⟩ | ⟨_, h, h5⟩
    · cases h
    · cases h; exact .inr ⟨r₁, h1, runFreed_mr h3 h4.mr h5⟩

/-- `rcCnt_link` with loops, over any table: every run of the knot of the module fails, or returns the number `k` and
    leaves only the result allocated, and is the run of VeIR's interpreter. -/
theorem rcCnt_link_loopT (hT : TOK T) (hM : RcHandlers M) (hrun : cntShapesB M T = true)
    (hK : KernelRuns (interpretSym M))
    (h : rcFragB ds Cs Bs = true) (hfst : t.map (·.1) = (namesC ds Cs Bs).map sym)
    (hbig : "pg_free_big" ∉ namesC ds Cs Bs) (hL : loopOKT lp t = true)
    (hty : typedRC (fueled 0 (loopT lp t)) = true)
    (hsh : shapesNT M T (loopT lp t) = true) {root : Name}
    (hroot : root ∈ ds.map (·.name)) (hS : RootSpecC T ds Cs t root) (har : arC ds root = 0) {n₀ k : Nat}
    (hev : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) (F fi fuel n : Nat) :
    OkOrFail (knotCnt M T F fi (fueled fuel (loopT lp t)) n (sym (mangle (nameStr root))) #[] m)
      fun r => interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size k r := by
  have hres := rcCnt_freed_loopT hT (cntKernels_runs hK) (cntKernels_arr M T) h hfst
    hbig hL hS har hev hcost hinv hgl hnla F fi fuel n
  rcases hres with hf | ⟨r, hr, hq⟩
  · exact .inl hf
  refine .inr ⟨r, hr, ?_, hq⟩
  have hr : knotCnt M T F fi (fueled fuel (loopT lp t)) n (sym (mangle (nameStr root))) #[] m =
    .ok r := hr
  have hty' : typedRC (fueled fuel (loopT lp t)) = true := by rw [typedRC_fueled]; exact hty
  have hbf : (fueled fuel (loopT lp t)).find? (fun q => q.1 == sym "pg_free_big") = none := by
    have h1 := tabC_none hfst hbig 0
    rw [find_fueled] at h1
    have h2 : t.find? (fun q => q.1 == sym "pg_free_big") = none := by simpa using h1
    rw [find_fueled, find_loopT_if, h2]; rfl
  have hbel := knotCnt_below hT hM hrun hty' (shapesNT_sound hsh fuel) hbf F fi n
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hroot
  obtain ⟨h1, h2, h3, h4⟩ := rcNames_sound
    (h.2 _ (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))).1
  have hs : sgRt (sym (mangle (nameStr d.name))) = none := by simp [sgRt, h1, h2, h3, h4]
  have hndt : (t.map (·.1)).Nodup := by
    rw [hfst]
    exact List.Pairwise.map _ (fun _ _ hne e => hne (sym_inj e)) (nodupS_sound h.1.2)
  obtain ⟨⟨s, fn⟩, hm, he⟩ : ∃ q ∈ t, q.1 = sym (mangle (nameStr d.name)) := by
    have : sym (mangle (nameStr d.name)) ∈ t.map (·.1) := by
      rw [hfst]; exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))
    simpa using List.mem_map.1 this
  obtain rfl : s = _ := he
  obtain ⟨q, hq⟩ : ∃ q, (fueled fuel (loopT lp t)).find?
      (fun q => q.1 == sym (mangle (nameStr d.name))) = some q := by
    rw [find_fueled, find_loopT_if, find_of_mem hndt hm]
    exact ⟨_, rfl⟩
  have hne : sym (mangle (nameStr d.name)) ≠ sym "pg_free_big" := fun e => by
    rw [e] at hq; rw [hq] at hbf; cases hbf
  -- `root` has no parameters
  have hsg : ∃ rt, sgRC (fueled fuel (loopT lp t)) (sym (mangle (nameStr d.name))) =
      some ([], rt) := by
    cases n with
    | zero =>
      unfold knotCnt knotF at hr
      rw [Free.rcLim_other h1 h2 h3 h4] at hr
      unfold restF at hr
      rw [ite_eq_right hne] at hr; cases hr
    | succ n =>
      unfold knotCnt knotF at hr
      rw [Free.rcLim_other h1 h2 h3 h4] at hr
      simp only [hq] at hr
      have ht := List.all_eq_true.1 hty' _ (find?_some_mem hq).1
      simp only [Bool.and_eq_true] at ht
      have hsz := runFuncCFG_size ht.1.1 hr
      have hnil : q.2.2.params = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz.symm)
      exact ⟨q.2.2.ret, by simp only [sgRC, hs, hq, hnil]⟩
  obtain ⟨rt, hrt⟩ := hsg
  exact (hbel.dir _ [] rt #[] m r hrt trivial hr).1

/-- **The program theorem of the counted route over any table and any module `C`** that contains the functions of the
    number runtime (`hrt`), from the specification of `root`. -/
theorem rcCnt_module_loopT (hT : TOK T) (hM : RcHandlers M) (hK : KernelRuns (interpretSym M))
    (h : rcFragB ds Cs Bs = true) (hfst : t.map (·.1) = (namesC ds Cs Bs).map sym)
    (hbig : "pg_free_big" ∉ namesC ds Cs Bs) (hL : loopOKT lp t = true)
    (hty : typedRC (fueled 0 (loopT lp t)) = true) {root : Name} {C : Compiled}
    (hrt : ∀ fn ∈ cntFns, fn ∈ C.module.funcs) (hmod : modNL lp t C = true) (hsh : numShapesL M T lp t C = true)
    (hroot : root ∈ ds.map (·.name)) (hS : RootSpecC T ds Cs t root) (har : arC ds root = 0) {n₀ k : Nat}
    (hev : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size k r) ∨
    ∀ F fi fuel n, ∃ op, knotCnt M T F fi (fueled fuel (loopT lp t)) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  have key := fun F fi fuel n => rcCnt_link_loopT hT hM (cntShapesB_loop hrt hsh) hK h hfst hbig hL hty
    (shapesNT_loop hmod hsh) hroot hS har hev hcost hinv hgl hnla F fi fuel n
  by_cases hex : ∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size k r
  · exact .inl hex
  · refine .inr fun F fi fuel n => ?_
    rcases key F fi fuel n with hf | ⟨r, -, hr⟩
    · exact hf
    · exact absurd ⟨r, hr⟩ hex

/-- **The program theorem of the counted route with loops.** The statement of `rcCnt_module` for the module
    `loopMod lp C`: VeIR's run of the parsed module returns the number `k` and leaves only the result allocated, or
    the model fails at every fuel and level. `hty`, `hmod`, `hsh` are the premises of `rcCnt_module` for the
    functions with loops; `hL` is the computed check of the pass. -/
theorem rcCnt_module_loop (hT : TOK T) (hM : RcHandlers M) (hK : KernelRuns (interpretSym M))
    (h : rcFragB ds Cs Bs = true) (hcomp : compB ds = true) (htag : tagsNB ds = true)
    (hbig : "pg_free_big" ∉ namesC ds Cs Bs) (hL : loopOKT lp (tableC ds Cs Bs) = true)
    (hty : typedRC (fueled 0 (loopT lp (tableC ds Cs Bs))) = true) {root : Name} {C : Compiled}
    (hC : compileProgRCN (progC ds) [root] = .ok C) (hmod : modNL lp (tableC ds Cs Bs) C = true)
    (hsh : numShapesL M T lp (tableC ds Cs Bs) C = true)
    (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0) {n₀ k : Nat}
    (hev : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size k r) ∨
    ∀ F fi fuel n, ∃ op, knotCnt M T F fi (fueled fuel (loopT lp (tableC ds Cs Bs))) n
      (sym (mangle (nameStr root))) #[] m = .fail op :=
  rcCnt_module_loopT hT hM hK h (tableC_fst ds Cs Bs) hbig hL hty (compileProgRCN_rt hC) hmod hsh hroot
    (rootSpecC_table hT h hcomp htag hbig hroot) har hev hcost hinv hgl hnla

end

end PureVeir.Proof.Loop
