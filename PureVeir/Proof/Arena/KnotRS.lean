module

public import PureVeir.Proof.Arena.KnotR
public import PureVeir.Proof.Arena.Knot
public import PureVeir.Proof.Arena.CheckN
import all Veir.Interpreter.Memory

/-!
# The knots over a runtime with number objects are related

The text of `Arena/Knot.lean` for `knotR`. `rtTabR`: the table with the `pg_dec` that frees numbers and with the
declarations `rtDecls` of the runtime's entry points. `RtR rtW rtA`: every entry point keeps the relation.
`knot_soundR`: then every function of the knots does, for a table that passes both checks.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.RtHandlers PureVeir.Proof.Ren
open PureVeir.Proof.RcMain

variable {T : MTy → TypeAttr}

/-! ## The declarations -/

/-- The declaration of a function of the runtime. -/
def rtDecl (s : String) (ps : List MTy) (r : MTy) : ByteArray × MFunc :=
  (sym s, { name := s, params := ps, ret := r, blocks := [] })

/-- **The declarations of the runtime's entry points.** -/
def rtDecls : List (ByteArray × MFunc) :=
  [rtDecl "lean_nat_big_add" [.ptr, .ptr] .ptr, rtDecl "lean_nat_big_sub" [.ptr, .ptr] .ptr,
   rtDecl "lean_nat_big_mul" [.ptr, .ptr] .ptr, rtDecl "lean_nat_big_div" [.ptr, .ptr] .ptr,
   rtDecl "lean_nat_big_mod" [.ptr, .ptr] .ptr, rtDecl "lean_nat_big_eq" [.ptr, .ptr] (.i 8),
   rtDecl "lean_nat_big_lt" [.ptr, .ptr] (.i 8), rtDecl "lean_nat_big_le" [.ptr, .ptr] (.i 8),
   rtDecl "lean_big_usize_to_nat" [.i 64] .ptr, rtDecl "lean_nat_overflow_mul" [.i 64, .i 64] .ptr,
   rtDecl "lean_nat_pow" [.ptr, .ptr] .ptr, rtDecl "lean_nat_shiftl" [.ptr, .ptr] .ptr,
   rtDecl "lean_nat_big_shiftr" [.ptr, .ptr] .ptr, rtDecl "lean_nat_big_land" [.ptr, .ptr] .ptr,
   rtDecl "lean_nat_big_lor" [.ptr, .ptr] .ptr, rtDecl "lean_nat_big_xor" [.ptr, .ptr] .ptr,
   rtDecl "lean_nat_gcd" [.ptr, .ptr] .ptr, rtDecl "lean_nat_log2" [.ptr] .ptr,
   rtDecl "pg_free_big" [.ptr] .ptr]

/-- The table with the runtime's functions and declarations. -/
def rtTabR (t : List (ByteArray × MFunc)) : List (ByteArray × MFunc) :=
  (sym "pg_inc", incFnLit) :: (sym "pg_dec", Free.decFnNLit) :: (t ++ rtDecls)

/-- The companions are functions of the table that return an address, and no function of the runtime. -/
def compsOKR (C : List ByteArray) (t : List (ByteArray × MFunc)) : Bool :=
  (C.all fun s => decide (s ≠ sym "pg_inc") && decide (s ≠ sym "pg_dec") && decide (s ≠ sym "pg_free") &&
    decide (s ≠ sym "pg_alloc") && (rtDecls.all fun q => decide (q.1 ≠ s)) && decide (s ≠ sym "pg_apply_1")) &&
  t.all fun q => decide (q.1 ∈ C → q.2.ret = .ptr)

/-! ## The oracles are related -/

section
variable {al fr : AllocFn} {fi : Nat} {E : CallOracle} [DecC]

theorem rcGR_free (c : CallOracle) (a : Array RuntimeValue) (m : MemoryState) :
    rcGR al fr T fi E c (sym "pg_free") a m = fr a m := by
  simp only [rcGR, if_neg symfd, if_neg symfi, if_true]

theorem rcGR_alloc (c : CallOracle) (a : Array RuntimeValue) (m : MemoryState) :
    rcGR al fr T fi E c (sym "pg_alloc") a m = al a m := by
  simp only [rcGR, if_neg symad, if_neg symai, if_neg symaf, if_true]

theorem rcGR_dec (c : CallOracle) (a : Array RuntimeValue) (m : MemoryState) :
    rcGR al fr T fi E c (sym "pg_dec") a m = runFuncCFG T c (fi + 6) DecC.code a m := by
  simp only [rcGR, ite_true]

theorem rcGR_inc (c : CallOracle) (a : Array RuntimeValue) (m : MemoryState) :
    rcGR al fr T fi E c (sym "pg_inc") a m = runFuncCFG T c (fi + 4) incFnLit a m := by
  simp only [rcGR, if_neg symdi.symm, if_true]

theorem rcGR_ext (c : CallOracle) {s : ByteArray} (h1 : s ≠ sym "pg_dec") (h2 : s ≠ sym "pg_inc")
    (h3 : s ≠ sym "pg_free") (h4 : s ≠ sym "pg_alloc") (a : Array RuntimeValue) (m : MemoryState) :
    rcGR al fr T fi E c s a m = E s a m := by
  simp only [rcGR, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
end

/-- The iterates of the arena from `baseA`. -/
noncomputable def chainAR (T : MTy → TypeAttr) (fi : Nat) (E : CallOracle) : Nat → CallOracle
  | 0 => baseA T
  | k + 1 => rcGR (raAlloc T slowFail) (raFree T) T fi E (chainAR T fi E k)

theorem chain_le_chainAR {fi : Nat} {E : CallOracle} (k : Nat) :
    OFLe (chainF (rcGR (raAlloc T slowFail) (raFree T) T fi E) k) (chainAR T fi E k) := by
  induction k with
  | zero => exact fun _ _ _ => .inl rfl
  | succ k ih => exact rcGR_mono ih

variable [NumB] {lo hi : Nat} {fi : Nat} {t : List (ByteArray × MFunc)} {C : List ByteArray}

/-- The entry points of the runtime, `rtW w` in the world `w` and `rtA` in the arena run, keep the relation. -/
structure RtR (lo hi : Nat) (Comp : ByteArray → Bool) (rtW : W → CallOracle) (rtA : CallOracle) : Prop where
  fn : ∀ q ∈ rtDecls, FunR lo hi Comp q.2.params q.2.ret (fun w => rtW w q.1) (rtA q.1)
  unk : ∀ f, (∀ q ∈ rtDecls, q.1 ≠ f) → ∀ a m, ∃ e, rtA f a m = .fail e

/-- `ExtR`, which is about runs without number objects, for every instance of `NumB`. -/
structure ExtRR (lo hi : Nat) (Comp : ByteArray → Bool) (sig : Sig) (EW : W → CallOracle) (EA : CallOracle) :
    Prop where
  unk : ∀ f, sig f = none → ∀ a m, ∃ e, EA f a m = .fail e
  fn : ∀ f ps rt, f ≠ sym "pg_dec" → f ≠ sym "pg_inc" → sig f = some (ps, rt) → Comp f = false →
    FunR lo hi Comp ps rt (fun i => EW i f) (EA f)
  comp : ∀ f, Comp f = true → CompR lo hi Comp (fun i => EW i f) (EA f)

/-- The oracle of a world for the functions of the table. -/
noncomputable def extWR (rt : W → CallOracle) (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc))
    (n : Nat) : W → CallOracle := fun w => extR (wAl w) wFree (rt w) (wEnt w) T fi fns n

/-- The knot of the arena run over the runtime `rt`. -/
noncomputable def knotAR (rt : CallOracle) (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc))
    (n : Nat) : CallOracle := knotR (raAlloc T slowFail) (raFree T) rt (fun _ g => g) T fi fns n

/-- The oracle of the arena run for the functions of the table. -/
noncomputable def extAR (rt : CallOracle) (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc))
    (n : Nat) : CallOracle := extR (raAlloc T slowFail) (raFree T) rt (fun _ g => g) T fi fns n

/-- Both checks of the table. -/
structure TabOK (C : List ByteArray) (t : List (ByteArray × MFunc)) : Prop where
  ar : arTable C (rtTabR t) = true
  ar2 : arTableN C (rtTabR t) = true
  comps : compsOKR C t = true

theorem TabOK.compNe (h : TabOK C t) {s : ByteArray} (hs : s ∈ C) :
    s ≠ sym "pg_inc" ∧ s ≠ sym "pg_dec" ∧ s ≠ sym "pg_free" ∧ s ≠ sym "pg_alloc" ∧ (∀ q ∈ rtDecls, q.1 ≠ s) ∧
      s ≠ sym "pg_apply_1" := by
  have h1 := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h.comps).1 s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
  exact ⟨h1.1.1.1.1.1, h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩

/-- The kind of the entry of a function of the table. -/
def kindOf (C : List ByteArray) (s : ByteArray) : Entry :=
  if s ∈ C then .comp else if s = sym "pg_apply_1" then .app else .plain

theorem TabOK.fn (h : TabOK C t) {q : ByteArray × MFunc} (hq : q ∈ rtTabR t) :
    arOK (sigOf (rtTabR t)) (fun s => decide (s ∈ C)) (kindOf C q.1) q.2 = true ∧
      arN (sigOf (rtTabR t)) (fun s => decide (s ∈ C)) (kindOf C q.1) q.2 = true :=
  ⟨List.all_eq_true.1 h.ar q hq, List.all_eq_true.1 h.ar2 q hq⟩

/-- The oracles of the worlds are the fixed points, the oracle of the arena an iterate. -/
theorem chain_orcR (hT : TyOK T) (hs : TabOK C t) {rtW : W → CallOracle}
    {fns : List (ByteArray × Nat × MFunc)} {n : Nat} {EA : CallOracle}
    (hE : ExtRR lo hi (fun s => decide (s ∈ C)) (sigOf (rtTabR t)) (extWR rtW T fi fns n) EA) :
    ∀ k, Orc lo hi (fun s => decide (s ∈ C)) (sigOf (rtTabR t)) T (knotWR rtW T fi fns n) (chainAR T fi EA k) := by
  have hW : ∀ w s a m, knotWR rtW T fi fns n w s a m =
      rcGR (wAl w) wFree T fi (extWR rtW T fi fns n w) (knotWR rtW T fi fns n w) s a m := fun w => knotR_fix n
  have hsi : sigOf (rtTabR t) (sym "pg_inc") = some (incFnLit.params, incFnLit.ret) := by
    simp [sigOf, rtTabR]
  have hsd : sigOf (rtTabR t) (sym "pg_dec") = some (Free.decFnNLit.params, Free.decFnNLit.ret) := by
    simp [sigOf, rtTabR, symdi.symm]
  have hki : kindOf C (sym "pg_inc") = .plain := by
    unfold kindOf
    rw [if_neg fun h => (hs.compNe h).1 rfl, if_neg (sym_ne (by decide))]
  have hkd : kindOf C (sym "pg_dec") = .plain := by
    unfold kindOf
    rw [if_neg fun h => (hs.compNe h).2.1 rfl, if_neg (sym_ne (by decide))]
  have hoki := hs.fn (q := (sym "pg_inc", incFnLit)) (by simp [rtTabR])
  have hokd := hs.fn (q := (sym "pg_dec", Free.decFnNLit)) (by simp [rtTabR])
  rw [hki] at hoki
  rw [hkd] at hokd
  intro k
  induction k with
  | zero =>
    refine ⟨fun a m => ?_, fun c a m => ?_, fun a m => ?_, fun a m => ?_, fun c a m => ?_, fun a m => ?_,
      fun f _ h1 h2 a m => ⟨none, ?_⟩, fun f ps rt _ _ h1 h2 => ?_, fun f hf => ?_⟩
    · rw [hW, rcGR_alloc]; rfl
    · rw [hW, rcGR_alloc]; rfl
    · simp only [chainAR, baseA, if_neg symaf, if_true]
    · rw [hW, rcGR_free]
    · rw [hW, rcGR_free]
    · simp only [chainAR, baseA, if_true]
    · simp only [chainAR, baseA, if_neg h1, if_neg h2]
    · intro H L M m _ vs us _
      refine .inl ⟨none, ?_⟩
      simp only [chainAR, baseA, if_neg h1, if_neg h2]
    · intro H L M m _ vs us _
      have h := hs.compNe (s := f) (by simpa using hf)
      refine .inl ⟨none, ?_⟩
      simp only [chainAR, baseA, if_neg h.2.2.1, if_neg h.2.2.2.1]
  | succ k ih =>
    refine ⟨ih.alloc0, ih.allocS, fun a m => rcGR_alloc _ a m, ih.free0, ih.freeS, fun a m => rcGR_free _ a m,
      fun f hf h1 h2 a m => ?_, fun f ps rt hf hc h1 h2 => ?_, fun f hf => ?_⟩
    · have hd : f ≠ sym "pg_dec" := by rintro rfl; rw [hsd] at hf; cases hf
      have hi : f ≠ sym "pg_inc" := by rintro rfl; rw [hsi] at hf; cases hf
      show ∃ e, rcGR _ _ T fi EA _ f a m = _
      rw [rcGR_ext _ hd hi h2 h1]
      exact hE.unk f hf a m
    · by_cases hd : f = sym "pg_dec"
      · subst hd
        rw [hsd] at hf; cases hf
        intro H L M m hm vs us hv
        exact SimO.congr (fun_sound hT ih hokd.1 (fi + 6) (.inr hokd.2) H L M m hm vs us hv)
          (fun i => by dsimp only; rw [hW, rcGR_dec]; rfl) (rcGR_dec _ _ _)
      by_cases hi : f = sym "pg_inc"
      · subst hi
        rw [hsi] at hf; cases hf
        intro H L M m hm vs us hv
        exact SimO.congr (fun_sound hT ih hoki.1 (fi + 4) (.inr hoki.2) H L M m hm vs us hv)
          (fun i => by dsimp only; rw [hW, rcGR_inc]) (rcGR_inc _ _ _)
      intro H L M m hm vs us hv
      exact SimO.congr (hE.fn f ps rt hd hi hf hc H L M m hm vs us hv)
        (fun i => by dsimp only; rw [hW, rcGR_ext _ hd hi h2 h1]) (rcGR_ext _ hd hi h2 h1 _ _)
    · have h := hs.compNe (s := f) (by simpa using hf)
      intro H L M m hm vs us hv
      exact SimO.congr (hE.comp f hf H L M m hm vs us hv)
        (fun i => by dsimp only; rw [hW, rcGR_ext _ h.2.1 h.1 h.2.2.1 h.2.2.2.1])
        (rcGR_ext _ h.2.1 h.1 h.2.2.1 h.2.2.2.1 _ _)

omit [NumB] in
/-- An answer of the arena's limit is an answer of an iterate from `baseA`. -/
theorem limAR_eq {E : CallOracle} (s : ByteArray) (a : Array RuntimeValue) (m : MemoryState) :
    limF (rcGR (raAlloc T slowFail) (raFree T) T fi E) s a m = .fail none ∨
    ∃ k, limF (rcGR (raAlloc T slowFail) (raFree T) T fi E) s a m = chainAR T fi E k s a m := by
  by_cases h : ∃ n, chainF (rcGR (raAlloc T slowFail) (raFree T) T fi E) n s a m ≠ .fail none
  · obtain ⟨n, hn⟩ := h
    refine .inr ⟨n, ?_⟩
    rw [limF_eq rcGR_mono hn]
    exact (chain_le_chainAR n s a m).resolve_left hn
  · refine .inl ?_
    unfold limF; rw [dif_neg h]

/-- **The knots are related**, at a level whose table functions are related. -/
theorem lim_orcR (hT : TyOK T) (hs : TabOK C t) {rtW : W → CallOracle} {rtA : CallOracle}
    {fns : List (ByteArray × Nat × MFunc)} {n : Nat}
    (hE : ExtRR lo hi (fun s => decide (s ∈ C)) (sigOf (rtTabR t)) (extWR rtW T fi fns n) (extAR rtA T fi fns n)) :
    Orc lo hi (fun s => decide (s ∈ C)) (sigOf (rtTabR t)) T (knotWR rtW T fi fns n) (knotAR rtA T fi fns n) := by
  have h := chain_orcR (T := T) (fi := fi) (lo := lo) (hi := hi) hT hs hE
  have hA : ∀ s a m, knotAR rtA T fi fns n s a m = .fail none ∨
      ∃ k, knotAR rtA T fi fns n s a m = chainAR T fi (extAR rtA T fi fns n) k s a m := by
    intro s a m
    unfold knotAR; rw [knotR_eq]
    exact limAR_eq s a m
  have hf : ∀ s a m, knotAR rtA T fi fns n s a m =
      rcGR (raAlloc T slowFail) (raFree T) T fi (extAR rtA T fi fns n) (knotAR rtA T fi fns n) s a m :=
    fun s a m => knotR_fix n s a m
  refine ⟨(h 0).alloc0, (h 0).allocS, fun a m => ?_, (h 0).free0, (h 0).freeS, fun a m => ?_,
      fun f hf h1 h2 a m => ?_, fun f ps rt hf hc h1 h2 => ?_, fun f hf => ?_⟩
  · rw [hf, rcGR_alloc]
  · rw [hf, rcGR_free]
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

/-- **The knots of the worlds and of the arena are related at every level**, for a table that passes the
    checks and a runtime whose entry points are related. -/
theorem knot_soundR (hT : TyOK T) (hs : TabOK C t) {rtW : W → CallOracle} {rtA : CallOracle}
    (hR : RtR lo hi (fun s => decide (s ∈ C)) rtW rtA) (fuel : Nat) :
    ∀ n, Orc lo hi (fun s => decide (s ∈ C)) (sigOf (rtTabR t)) T (knotWR rtW T fi (fueled fuel t) n)
      (knotAR rtA T fi (fueled fuel t) n)
  | 0 => lim_orcR hT hs ⟨fun _ _ _ _ => ⟨none, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨none, rfl⟩,
      fun _ _ _ _ _ _ _ _ _ _ => .inl ⟨none, rfl⟩⟩
  | n + 1 => by
    have ih := knot_soundR hT hs hR fuel n
    have hN : ∀ (rt : CallOracle) (ent : ByteArray → AllocFn → AllocFn) (c : CallOracle) (f : ByteArray),
        t.find? (fun q => q.1 == f) = none → tabR T rt ent (fueled fuel t) c f = rt f := by
      intro rt ent c f h; funext a m
      simp only [tabR, find_fueled, h, Option.map_none]
    have hS : ∀ (rt : CallOracle) (ent : ByteArray → AllocFn → AllocFn) (c : CallOracle) (f : ByteArray)
        (q : ByteArray × MFunc), t.find? (fun q => q.1 == f) = some q →
        tabR T rt ent (fueled fuel t) c f = ent f (runFuncCFG T c fuel q.2) := by
      intro rt ent c f q h; funext a m
      simp only [tabR, find_fueled, h, Option.map_some]
    refine lim_orcR hT hs ⟨fun f hf a m => ?_, fun f ps rt hd hi hf hc => ?_, fun f hf => ?_⟩
    · simp only [sigOf, rtTabR, Option.map_eq_none_iff, List.find?_eq_none] at hf
      have h : t.find? (fun q => q.1 == f) = none :=
        List.find?_eq_none.2 fun q hq => hf q (by simp [hq])
      show ∃ e, tabR T rtA (fun _ g => g) (fueled fuel t) (knotAR rtA T fi (fueled fuel t) n) f a m = _
      rw [hN _ _ _ _ h]
      exact hR.unk f (fun q hq he => hf q (by simp [hq]) (by simp [he])) a m
    · have hf' : ((t.find? fun q => q.1 == f).or (rtDecls.find? fun q => q.1 == f)).map
          (fun q => (q.2.params, q.2.ret)) = some (ps, rt) := by
        have h1 : (sym "pg_inc" == f) = false := by simpa using hi.symm
        have h2 : (sym "pg_dec" == f) = false := by simpa using hd.symm
        simpa only [sigOf, rtTabR, List.find?_cons (a := (sym "pg_inc", incFnLit)),
          List.find?_cons (a := (sym "pg_dec", Free.decFnNLit)), h1, h2, List.find?_append] using hf
      cases hq : t.find? (fun q => q.1 == f) with
      | none =>
        -- an entry point of the runtime
        rw [hq, Option.none_or] at hf'
        obtain ⟨q, hq1, hq2⟩ := Option.map_eq_some_iff.1 hf'
        cases hq2
        have hqf : q.1 = f := by simpa using List.find?_some hq1
        have h := hR.fn q (List.mem_of_find?_eq_some hq1)
        rw [hqf] at h
        intro H L M m hm vs us hv
        exact SimO.congr (h H L M m hm vs us hv)
          (fun w => congrFun (congrFun (hN (rtW w) (wEnt w) (knotWR rtW T fi (fueled fuel t) n w) f hq) _) _)
          (congrFun (congrFun (hN rtA (fun _ g => g) (knotAR rtA T fi (fueled fuel t) n) f hq) _) _)
      | some q =>
        rw [hq, Option.some_or] at hf'; cases hf'
        have hqf : q.1 = f := by simpa using List.find?_some hq
        have hmem : q ∈ rtTabR t := by simp [rtTabR, List.mem_of_find?_eq_some hq]
        obtain ⟨hck, hckN⟩ := hs.fn hmem
        have hnc : f ∉ C := by simpa using hc
        rw [hqf, kindOf, if_neg hnc] at hck hckN
        have hA : extAR rtA T fi (fueled fuel t) (n + 1) f =
            runFuncCFG T (knotAR rtA T fi (fueled fuel t) n) fuel q.2 :=
          hS rtA (fun _ g => g) (knotAR rtA T fi (fueled fuel t) n) f q hq
        have hW : ∀ w, extWR rtW T fi (fueled fuel t) (n + 1) w f =
            wEnt w f (runFuncCFG T (knotWR rtW T fi (fueled fuel t) n w) fuel q.2) := fun w => hS _ _ _ _ _ hq
        rw [hA]
        by_cases hap : f = sym "pg_apply_1"
        · rw [if_pos hap] at hck hckN
          refine app_sound hT ih hck fuel (fun a m => ?_) (fun c a m => ?_) (.inr hckN)
          · rw [hW]; rfl
          · simp only [hW, wEnt, if_pos hap]
        · rw [if_neg hap] at hck hckN
          have h := fun_sound hT ih hck fuel (.inr hckN)
          intro H L M m hm vs us hv
          refine SimO.congr (h H L M m hm vs us hv) (fun w => ?_) rfl
          cases w with
          | none => dsimp only; rw [hW]; rfl
          | some c => simp only [hW, wEnt, if_neg hap]
    · have hfC : f ∈ C := by simpa using hf
      have hne := hs.compNe hfC
      cases hq : t.find? (fun q => q.1 == f) with
      | none =>
        intro H L M m _ vs us _
        obtain ⟨e, he⟩ := hR.unk f hne.2.2.2.2.1 us.toArray m
        refine .inl ⟨e, ?_⟩
        rw [← he]
        exact congrFun (congrFun (hN rtA (fun _ g => g) (knotAR rtA T fi (fueled fuel t) n) f hq) _) _
      | some q =>
        have hqf : q.1 = f := by simpa using List.find?_some hq
        have hmem : q ∈ rtTabR t := by simp [rtTabR, List.mem_of_find?_eq_some hq]
        obtain ⟨hck, hckN⟩ := hs.fn hmem
        rw [hqf, kindOf, if_pos hfC] at hck hckN
        have hr : q.2.ret = .ptr := by
          have h := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hs.comps).2 q (List.mem_of_find?_eq_some hq)
          exact of_decide_eq_true h (hqf ▸ hfC)
        have h := comp_sound hT ih hck hr fuel (.inr hckN)
        intro H L M m hm vs us hv
        refine SimO.congr (h H L M m hm vs us hv) (fun w => ?_)
          (congrFun (congrFun (hS rtA (fun _ g => g) (knotAR rtA T fi (fueled fuel t) n) f q hq) _) _)
        have hW : extWR rtW T fi (fueled fuel t) (n + 1) w f =
            wEnt w f (runFuncCFG T (knotWR rtW T fi (fueled fuel t) n w) fuel q.2) := hS _ _ _ _ _ hq
        dsimp only
        rw [hW]
        cases w with
        | none => rfl
        | some c => simp only [wEnt, if_neg hne.2.2.2.2.2]

end PureVeir.Proof.Arena
