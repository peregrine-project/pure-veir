module

public import PureVeir.Proof.Mpn.Link
public import PureVeir.Proof.RcBig.RunDef
import all Veir.Interpreter.Memory

/-!
# The runtime of VeIR functions as the runtime of the counted knot

`binRt E` is the oracle `E` at the entry points `rtNames`, with a failure for a call on one pointer, except of
a linked primitive of `natCalls`. These are the only such calls that a builtin of `natPrimsC` makes: the other entry
points take two arguments or one machine word. `RtBelow.ind` asks that a call on one pointer returns a pointer
(`Census`: an indirect call of the knot has one pointer argument). It holds for the linked primitives, whose results
are objects (`bigTy_calls`), and it is false for the entry points that
return a machine word (`lean_uint8_of_big_nat`, …).

* `binRt_models`: `binRt` keeps `RtModels`.
* `rtBelow_bin`: for an oracle below `moduleFull M T F` (the 24 entry points as VeIR functions of the
  module `M`), `RtBelow` holds, from the shape checks of the runtime's functions.
-/

@[expose] public section

namespace PureVeir.Proof.RcBig.RcLink

open PureVeir.Proof.RcLink PureVeir.Proof.Mpn
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

open Classical in
/-- `E` at the entry points of the runtime, with a failure for a call on one pointer, except of a linked primitive. -/
noncomputable def binRt (E : CallOracle) : CallOracle := fun s a m =>
  if s ∈ rtNames.map sym ∧ ((∀ v, a ≠ #[.addr v]) ∨ s ∈ natCalls.map fun e => sym e.sym) then E s a m else .fail none

theorem binRt_iff {E : CallOracle} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} :
    binRt E s a m = .ok r ↔ (s ∈ rtNames.map sym ∧ ((∀ v, a ≠ #[.addr v]) ∨ s ∈ natCalls.map fun e => sym e.sym)) ∧
      E s a m = .ok r := by
  unfold binRt
  split
  · rename_i h; exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · rename_i h; exact ⟨fun h' => (by cases h'), fun h' => absurd h'.1 h⟩

theorem binRt_le (E : CallOracle) : OracleLe (binRt E) E := fun _ _ _ _ h => (binRt_iff.mp h).2

theorem binRt_ok {E : CallOracle} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {Q : MemoryState × Array RuntimeValue → Prop} (h : OkOrFail (E s a m) Q) :
    OkOrFail (binRt E s a m) Q := by
  unfold binRt
  split
  · exact h
  · exact .inl ⟨none, rfl⟩

theorem binRt_models {N : NatRep} {E : CallOracle} (h : RtModels N E) : RtModels N (binRt E) :=
  h.of_okOrFail fun _ _ _ _ _ h' => binRt_ok h'

theorem binRt_good {N : NatRep} {E : CallOracle} (h : RtGoodN N E) : RtGoodN N (binRt E) :=
  ⟨fun s hs m p q a b h1 h2 h3 h4 r h' => h.two s hs m p q a b h1 h2 h3 h4 r (binRt_le E _ _ _ _ h'),
    fun m x h1 h2 r h' => h.word m x h1 h2 r (binRt_le E _ _ _ _ h'),
    fun m x y h1 r h' => h.ovf m x y h1 r (binRt_le E _ _ _ _ h'),
    fun e he m xs h1 h2 h3 r h' => h.calls e he m xs h1 h2 h3 r (binRt_le E _ _ _ _ h')⟩

/-- The entry points have the result types of the emitter's declarations. -/
theorem bigTy_ext : ∀ e ∈ rtExterns, bigTy (sym e.name) = some e.ret := by decide +kernel

/-- The result of a linked primitive is an object. -/
theorem bigTy_calls : ∀ e ∈ natCalls, bigTy (sym e.sym) = some .ptr := by decide +kernel

/-- The counted knot with number objects as the VeIR runtime represents them, and the runtime `E`. -/
@[reducible] noncomputable def limbMode (E : CallOracle) : NumMode := ⟨limbRep, True, binRt E⟩

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}

/-- The results of `moduleFull` are typed results of the module. -/
theorem moduleFull_le_mask (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hrun : runtimeShapesB M T = true) (hgl : glShapesB M T = true) (F : Nat) :
    OracleLe (moduleFull M T F) (maskOracle M T bigTy) :=
  layer_le_mask' (moduleRuntime_le_mask hptr halloc (runtime_link hrun) F) glFns
    (fun fn hf => ⟨glFns_ty fn hf, funcLinkMask_of_shaped
      (funcShapedA_sound' (glFns_noInd fn hf) (List.all_eq_true.mp hgl fn hf))⟩)

/-- At the names `N` a returning call of `c` has fewer than three arguments. -/
def Fit3 (N : List String) (c : CallOracle) : Prop :=
  ∀ n ∈ N, ∀ a m r, c (sym n) a m = .ok r → a.size < 3

/-- A layer of checked functions keeps `Fit3`, if its functions with a name of `N` have fewer than three parameters. -/
theorem layer_fit3 {N : List String} {F : Nat} {c : CallOracle} (hc : Fit3 N c) :
    ∀ fs : List MFunc, (∀ f ∈ fs, f.name ∈ N → f.params.length < 3) → Fit3 N (layer (checkedRun T) T F c fs)
  | [], _ => hc
  | f :: fs, hf => fun n hn a m r h => by
    simp only [layer] at h
    split at h
    · rename_i hs
      have h1 := hf f (List.mem_cons_self ..) (sym_inj hs ▸ hn)
      have h2 : a.size = f.params.length := (checkedRun_iff.mp h).1.1
      omega
    · exact layer_fit3 hc fs (fun f h => hf f (List.mem_cons_of_mem _ h)) n hn a m r h

theorem baseOracle_fit3 {N : List String} (K : CallOracle) (h : ∀ n ∈ N, n ≠ "pg_alloc" ∧ n ∉ kernelNames) :
    Fit3 N (baseOracle K) := by
  intro n hn a m r h'
  unfold baseOracle at h'
  rw [ite_eq_right (sym_ne (h n hn).1), ite_eq_right (fun hk => by
    obtain ⟨k, hk, he⟩ := List.mem_map.1 hk
    exact (h n hn).2 (sym_inj he ▸ hk))] at h'
  cases h'

/-- **No entry point of the runtime returns on three arguments.** -/
theorem moduleFull_fit3 (F : Nat) : Fit3 rtNames (moduleFull M T F) :=
  layer_fit3 (layer_fit3 (layer_fit3 (layer_fit3 (layer_fit3 (baseOracle_fit3 _ (by decide +kernel)) limbFns
    (by decide +kernel)) midFns (by decide +kernel)) mulFns (by decide +kernel)) bigFns (by decide +kernel)) glFns
    (by decide +kernel)

/-- **The hypothesis on the runtime of the knot** (`RtBelow`), for every oracle below `moduleFull`. -/
theorem rtBelow_bin (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hrun : runtimeShapesB M T = true) (hgl : glShapesB M T = true) {F : Nat} {E : CallOracle}
    (hE : OracleLe E (moduleFull M T F)) (fns : List (ByteArray × Nat × MFunc)) :
    @RtBelow (limbMode E) vctx M T fns := by
  have hle : OracleLe (binRt E) (maskOracle M T bigTy) := fun s a m r h =>
    moduleFull_le_mask hptr halloc hrun hgl F s a m r (hE s a m r (binRt_le E s a m r h))
  refine @RtBelow.mk (limbMode E) vctx M T fns
    (fun s a m r h => mask_oracleLe M T bigTy s a m r (hle s a m r h)) ?_ ?_ ?_
  · intro s ps rt a m r hs hf hsg h
    have hmem := (binRt_iff.mp h).1.1
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hmem
    have hne : sym n ≠ sym "pg_unsupported" := fun e =>
      absurd (sym_inj e ▸ hn) (by decide)
    simp only [sgRC, hs, hf, ite_eq_right hne, Option.map_eq_some_iff, Prod.mk.injEq] at hsg
    obtain ⟨e, he, -, rfl⟩ := hsg
    obtain ⟨hem, hes⟩ := find?_some_mem he
    simp only [beq_iff_eq] at hes
    have hty := bigTy_ext e hem
    rw [hes] at hty
    exact mask_conforms M T bigTy _ _ a m r.1 r.2 hty (hle _ _ _ _ h)
  · intro s v m r _ hv h
    obtain ⟨pa, hP⟩ := hptr
    rcases (binRt_iff.mp h).1.2 with h1 | h1
    case inr =>
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
      exact mask_conforms M T bigTy _ _ _ _ _ _ (bigTy_calls e he) (hle _ _ _ _ h)
    generalize T .ptr = τ at hP hv
    obtain ⟨val, pf⟩ := τ
    simp only at hP; subst hP
    cases v with
    | addr p => exact absurd rfl (h1 p)
    | _ => simp [RuntimeValue.Conforms] at hv
  · intro s a m r _ h3 _ h
    have h3 := ptrN_three h3
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp (binRt_iff.mp h).1.1
    have := moduleFull_fit3 F n hn a m r (hE _ _ _ _ (binRt_le E _ _ _ _ h))
    omega

end PureVeir.Proof.RcBig.RcLink
