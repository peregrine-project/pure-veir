module

public import PureVeir.Proof.RcTag.Fn
public import PureVeir.Proof.RcBorrow.DecN
public import PureVeir.Proof.InlineDec.Knot
public import PureVeir.Proof.RcMain.RunP
import all Veir.Interpreter.Memory
import all PureVeir.Compiler.Mlir

/-!
# The counted knots with the flag `natTag`

`natTag on` (`Compiler/NatTag.lean`) replaces the `Nat` functions of a module by their forms on the tagged
words. `tagFns on fns` is the same on the table of a knot. When every function of the table that has the
name of a replaced builtin is the emitter's function of it (the computed check `tagOK`):

* `knotRC_tag`: each level of the knot over `tagFns on fns` refines the same level over `fns`, on every
  memory: a run fails or is the run over `fns`;
* `knotRC_tag_okOrFail`, `knotRCN_tag_okOrFail`: so every `OkOrFail` theorem on the counted knot over `fns`
  holds with the flag, also with the emitter's `pg_dec`.

These are one lemma for the owned, the borrowing and the reuse chain.
-/

@[expose] public section

namespace PureVeir.Proof.RcTag

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.Ren PureVeir.Proof.RcMain

/-! ## The functions of a table -/

/-- A function with the flag. -/
def tagFn (on : Bool) (fn : MFunc) : MFunc := if on then natTagFn fn else fn

/-- The table of a knot with the flag. -/
def tagFns (on : Bool) (fns : List (ByteArray × Nat × MFunc)) : List (ByteArray × Nat × MFunc) :=
  fns.map fun q => (q.1, q.2.1, tagFn on q.2.2)

/-- A table before the fuel, with the flag. -/
def tagT (on : Bool) (t : List (ByteArray × MFunc)) : List (ByteArray × MFunc) :=
  t.map fun q => (q.1, tagFn on q.2)

/-- **The check of a function**: if it has the name of a replaced builtin, it is the emitter's function of
    that builtin. `Nat.pred` has no function in `primLit`, so a function with its name does not pass. -/
def tagOK (fn : MFunc) : Bool :=
  natTagPrims.all fun g => mangle (nameStr g) != fn.name || decide (primLit g = some fn)

/-- The check of a table; with the flag off there is nothing to check. -/
def tagOKT (on : Bool) (t : List (ByteArray × MFunc)) : Bool := !on || t.all fun q => tagOK q.2

theorem tagFns_fueled (on : Bool) (fuel : Nat) (t : List (ByteArray × MFunc)) :
    tagFns on (fueled fuel t) = fueled fuel (tagT on t) := by
  simp [tagFns, tagT, fueled]

theorem tagFns_off (fns : List (ByteArray × Nat × MFunc)) : tagFns false fns = fns := by
  simp [tagFns, tagFn]

theorem tagT_off (t : List (ByteArray × MFunc)) : tagT false t = t := by simp [tagT, tagFn]

theorem natTagLit_name {g : Name} {fT : MFunc} (h : natTagLit g = some fT) :
    fT.name = mangle (nameStr g) := by
  unfold natTagLit at h
  split at h <;> cases h <;> rfl

/-- **A function with the flag refines the function without it.** -/
theorem tagFn_ref (T : MTy → TypeAttr) (call : CallOracle) {on : Bool} {fn : MFunc}
    (h : on = true → tagOK fn = true) (k : Nat) (a : Array RuntimeValue) (m : MemoryState) :
    RefR Eq (runFuncCFG T call k (tagFn on fn) a m) (runFuncCFG T call k fn a m) := by
  cases on with
  | false => exact RefR.refl _
  | true =>
    show RefR Eq (runFuncCFG T call k (natTagFn fn) a m) _
    unfold natTagFn
    cases hf : natTagFns.find? (·.name == fn.name) with
    | none => exact RefR.refl _
    | some fT =>
      have hn : fT.name = fn.name := by simpa using List.find?_some hf
      obtain ⟨g, hg, hT⟩ := List.mem_filterMap.1 (List.mem_of_find?_eq_some hf)
      have h1 := List.all_eq_true.1 (h rfl) g hg
      rw [← natTagLit_name hT, hn] at h1
      simp only [bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at h1
      exact natTagLit_ref T call hT h1 k a m

/-! ## The knot -/

theorem refR_trans {α : Type} {x y z : Interp α} (h : RefR Eq x y) (h' : RefR Eq y z) : RefR Eq x z := by
  cases x with
  | fail o => exact trivial
  | ok a => rw [h.eq_of_ok rfl] at h'; exact h'
  | ub o =>
    cases y with
    | ub o' => cases h; exact h'
    | ok _ => exact h.elim
    | fail _ => exact h.elim

variable {T : MTy → TypeAttr}

/-- The limit refines the limit when its outer oracle does: at the runtime's symbols the outer oracle is
    not used. -/
theorem rcLim_ref {fi : Nat} {E' E : CallOracle} (h : ORef E' E) : ORef (rcLim T fi [] E') (rcLim T fi [] E) := by
  intro s a m
  by_cases hs : RtSym s
  · rw [rcLim_rt_indep fi E' E hs]; exact RefR.refl _
  · simp only [RtSym, not_or] at hs
    rw [rcLim_other hs.1 hs.2.1 hs.2.2.1 hs.2.2.2, rcLim_other hs.1 hs.2.1 hs.2.2.1 hs.2.2.2]
    exact h s a m

/-- **Every level of the counted knot with the flag refines the level without it.** -/
theorem knotRC_tag [OvfRt] (fi : Nat) {on : Bool} {fns : List (ByteArray × Nat × MFunc)}
    (h : on = true → ∀ q ∈ fns, tagOK q.2.2 = true) :
    ∀ n, ORef (knotRC T fi (tagFns on fns) n) (knotRC T fi fns n)
  | 0 => fun _ _ _ => RefR.refl _
  | n + 1 => by
    refine rcLim_ref fun s a m => ?_
    have hf : (tagFns on fns).find? (fun q => q.1 == s) =
        (fns.find? fun q => q.1 == s).map fun q => (q.1, q.2.1, tagFn on q.2.2) := by
      unfold tagFns; rw [List.find?_map]; rfl
    rw [hf]
    cases hq : fns.find? fun q => q.1 == s with
    | none => exact RefR.refl _
    | some q =>
      exact refR_trans (tagFn_ref T _ (fun ho => h ho q (List.mem_of_find?_eq_some hq)) _ a m)
        (runFuncCFG_oref (knotRC_tag fi h n) _ _ a m)

theorem tagOKT_sound {on : Bool} {t : List (ByteArray × MFunc)} (h : tagOKT on t = true) (fuel : Nat) :
    on = true → ∀ q ∈ fueled fuel t, tagOK q.2.2 = true := by
  intro ho q hq
  subst ho
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  exact List.all_eq_true.1 (show (t.all fun q => tagOK q.2) = true from h) q' hq'

/-- **Every `OkOrFail` theorem on the counted knot holds with the flag.** -/
theorem knotRC_tag_okOrFail [OvfRt] {fi fuel n : Nat} {on : Bool} {t : List (ByteArray × MFunc)}
    (h : tagOKT on t = true) {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {Q : MemoryState × Array RuntimeValue → Prop} (hk : OkOrFail (knotRC T fi (fueled fuel t) n s a m) Q) :
    OkOrFail (knotRC T fi (fueled fuel (tagT on t)) n s a m) Q := by
  rw [← tagFns_fueled]
  exact (knotRC_tag fi (tagOKT_sound h fuel) n s a m).okOrFail hk

theorem noBig_tagT {on : Bool} {fuel : Nat} {t : List (ByteArray × MFunc)} (h : NoBig (fueled fuel t)) :
    NoBig (fueled fuel (tagT on t)) := by
  rw [← tagFns_fueled]
  intro q hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  exact h q' hq'

/-- **The same with the emitter's `pg_dec`**, from the theorem on the knot `knotRC`. -/
theorem knotRCN_tag_okOrFail [OvfRt] {fi fuel n : Nat} {on : Bool} {t : List (ByteArray × MFunc)}
    (h : tagOKT on t = true) (hno : NoBig (fueled fuel t)) {s : ByteArray} {a : Array RuntimeValue}
    {m : MemoryState} {Q : MemoryState × Array RuntimeValue → Prop}
    (hk : OkOrFail (knotRC T fi (fueled fuel t) n s a m) Q) :
    OkOrFail (knotRCN T fi (fueled fuel (tagT on t)) n s a m) Q :=
  knotRCN_okOrFail (noBig_tagT hno) (knotRC_tag_okOrFail h hk)

/-! ## The module -/

/-- The functions of the module with the flag. -/
theorem natTag_funcs (on : Bool) (C : Compiled) :
    (natTag on C).module.funcs = C.module.funcs.map (tagFn on) := by
  cases on with
  | false => exact (List.map_id' C.module.funcs).symm
  | true => rfl

end PureVeir.Proof.RcTag
