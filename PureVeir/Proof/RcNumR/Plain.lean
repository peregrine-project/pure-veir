module

public import PureVeir.Proof.Arena.LinkR
public import PureVeir.Proof.RcFront.KnotW
import all Veir.Interpreter.Memory

/-!
# The plain world of the worlds' knot

`knotP rt`: the knot over the runtime `rt` with the plain allocator `pgAlloc` and the model's `pg_free`. It is the world
`none` of `knotB` without numbers that are apart (`knotP_world`).

The plain knot and `knotF` run the same functions with the same allocator. They differ at level 0: `knotF` answers
`pg_free_big` there, `knotP` answers only the four symbols of the counted runtime. So they are not equal at each level, but
each is between two levels of the other (`knotP_le_knotF`, `knotF_le_knotP`), and a statement about all levels goes from
one to the other (`knotF_okOrFail`, `knotP_okOrFail`).
-/

@[expose] public section

namespace PureVeir.Proof.RcNumR

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Arena
open PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.Ren
open PureVeir.Proof.RcMain.Free (cntMode)
open PureVeir.Proof.Mpn.Cnt (cntStart)
open PureVeir.Proof.RcMain.Free.CntLink (knotF restF knotF_nla)

attribute [local instance] cntStart cntMode

variable {T : MTy → TypeAttr} {rt : CallOracle} {fi : Nat} {fns : List (ByteArray × Nat × MFunc)}

/-- **The knot over the runtime `rt` with the plain allocator.** -/
noncomputable def knotP [DecC] (rt : CallOracle) (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc))
    (n : Nat) : CallOracle := knotR pgAlloc pgFreeModel rt (fun _ g => g) T fi fns n

/-- No number object is apart. -/
@[reducible] def plainB : NumB := ⟨none⟩

/-- **It is the world `none`.** -/
theorem knotP_world [DecC] (n : Nat) : @Free.Bor.knotB plainB _ rt none T fi fns n = knotP rt T fi fns n := rfl

/-! ## The limit -/

theorem rcGR_plain (E c : CallOracle) : rcGR pgAlloc pgFreeModel T fi E c = Free.rcF T fi [] E c := by
  have hne : sym "pg_dec" ≠ sym "pg_inc" := sym_ne (by decide)
  funext s a m
  unfold rcGR Free.rcF
  by_cases h1 : s = sym "pg_inc"
  · subst h1; rw [ite_eq_right hne.symm, ite_eq_left rfl, ite_eq_left rfl]
  · by_cases h2 : s = sym "pg_dec"
    · subst h2; rw [ite_eq_left rfl, ite_eq_right h1, ite_eq_left rfl]; rfl
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]; rfl

theorem limF_plain (E : CallOracle) : limF (rcGR pgAlloc pgFreeModel T fi E) = Free.rcLim T fi [] E := by
  have hc : ∀ n, chainF (rcGR pgAlloc pgFreeModel T fi E) n = Free.rcChain T fi [] E n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => show rcGR _ _ T fi E (chainF _ n) = Free.rcF T fi [] E _; rw [ih, rcGR_plain]
  have h : chainF (rcGR pgAlloc pgFreeModel T fi E) = Free.rcChain T fi [] E := funext hc
  funext s a m
  unfold limF Free.rcLim
  rw [h]

/-! ## Between the levels -/

/-- The handler of `pg_free_big` that the runtime has. -/
theorem restF_self : restF (rt (sym "pg_free_big")) rt = rt := by
  funext s a m
  unfold restF
  split
  · rename_i h; rw [h]
  · rfl

/-- `knotF` with the runtime `rt`. -/
noncomputable abbrev knotFr (rt : CallOracle) (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc))
    (n : Nat) : CallOracle := knotF T fi (rt (sym "pg_free_big")) rt fns n

theorem knotFr_eq (n : Nat) : knotFr rt T fi fns (n + 1) =
    limF (rcGR pgAlloc pgFreeModel T fi (tabR T rt (fun _ g => g) fns (knotFr rt T fi fns n))) := by
  rw [limF_plain, knotFr, knotF, restF_self]; rfl

theorem limP_le {E E' : CallOracle} (h : OFLe E E') : OFLe (limF (rcGR pgAlloc pgFreeModel T fi E))
    (limF (rcGR pgAlloc pgFreeModel T fi E')) :=
  limF_mono rcGR_mono rcGR_mono (rcGR_le (Nat.le_refl fi) h)

theorem tabR_le {c c' : CallOracle} (h : OFLe c c') :
    OFLe (tabR T rt (fun _ g => g) fns c) (tabR T rt (fun _ g => g) fns c') := by
  intro s a m
  unfold tabR
  split
  · exact runFuncCFG_fle h _ _ _ _
  · exact .inr rfl

/-- **A level of the plain knot is below the same level of `knotF`.** -/
theorem knotP_le_knotF : ∀ n, OFLe (knotP rt T fi fns n) (knotFr rt T fi fns n)
  | 0 => by
    show OFLe (limF _) (knotF _ _ _ _ _ 0)
    rw [knotF, ← limF_plain]
    exact limP_le fun _ _ _ => .inl rfl
  | n + 1 => by
    rw [knotFr_eq]
    exact limP_le (tabR_le (knotP_le_knotF n))

/-- **A level of `knotF` is below the next level of the plain knot**, for a table without `pg_free_big`. -/
theorem knotF_le_knotP (hb : NoBig fns) : ∀ n, OFLe (knotFr rt T fi fns n) (knotP rt T fi fns (n + 1))
  | 0 => by
    show OFLe (knotF _ _ _ _ _ 0) (limF _)
    rw [knotF, ← limF_plain]
    refine limP_le fun s a m => ?_
    unfold restF
    split
    · rename_i h; subst h; exact .inr (by rw [tabR_big hb])
    · exact .inl rfl
  | n + 1 => by
    rw [knotFr_eq]
    exact limP_le (tabR_le (knotF_le_knotP hb n))

section
variable {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState} {Q : MemoryState × Array RuntimeValue → Prop}

theorem okOrFail_of_fle {x y : Interp (MemoryState × Array RuntimeValue)} (h : FLe x y) (hy : OkOrFail y Q) :
    OkOrFail x Q := by
  rcases h with h | h
  · exact .inl ⟨none, h⟩
  · rw [h]; exact hy

/-- A specification of the plain knot at every level is one of `knotF`. -/
theorem knotF_okOrFail (hb : NoBig fns) (h : ∀ n, OkOrFail (knotP rt T fi fns n s a m) Q) (n : Nat) :
    OkOrFail (knotFr rt T fi fns n s a m) Q := okOrFail_of_fle (knotF_le_knotP hb n s a m) (h (n + 1))

/-- A specification of `knotF` is one of the plain knot. -/
theorem knotP_okOrFail {n : Nat} (h : OkOrFail (knotFr rt T fi fns n s a m) Q) :
    OkOrFail (knotP rt T fi fns n s a m) Q := okOrFail_of_fle (knotP_le_knotF n s a m) h

/-- **The two knots fail together at every level.** -/
theorem knotP_fail_iff (hb : NoBig fns) :
    (∀ n, ∃ e, knotP rt T fi fns n s a m = .fail e) ↔ ∀ n, ∃ e, knotFr rt T fi fns n s a m = .fail e := by
  refine ⟨fun h n => ?_, fun h n => ?_⟩
  · rcases knotF_le_knotP hb n s a m with h1 | h1
    · exact ⟨none, h1⟩
    · rw [h1]; exact h (n + 1)
  · rcases knotP_le_knotF n s a m with h1 | h1
    · exact ⟨none, h1⟩
    · rw [h1]; exact h n
end

/-! ## `NLA`, and the interpreter -/

theorem knotP_nla (hr : OracleNLA rt) (fns : List (ByteArray × Nat × MFunc)) (n : Nat) :
    OracleNLA (knotP rt T fi fns n) := fun s a m r h hm =>
  knotF_nla (hr _) hr fi fns n s a m r ((knotP_le_knotF n s a m).ok_of h) hm

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}

/-- **The plain knot over a runtime of the module is below VeIR's interpreter**, at every level, on the memories with
    `NLA`. -/
theorem knotP_below (hT : TOK T) (hM : RcHandlers M) (hb : BelowRt M T rt) (hr : OracleNLA rt)
    (hty : typedRC fns = true) (hsh : RcBlink.RcShapedN M T fns) (n : Nat) :
    Below M T fns (RcBlink.nlaO (knotP rt T fi fns n)) := by
  obtain ⟨pa, hpa⟩ := hT.ptr
  exact (knotR_below hT (rcGR_step (fun a m r h => ⟨⟨by rw [hM.free]; exact h, pgFree_conf hT h⟩, pgFreeModel_nla h⟩)
    fun a m r h => ⟨⟨by rw [hM.alloc]; exact h, pgAlloc_conforms hpa h⟩, pgAlloc_nla h⟩) hb hr hty hsh n).1

end PureVeir.Proof.RcNumR
