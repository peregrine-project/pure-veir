module

public import PureVeir.Proof.RcNumR.Jump
import all Veir.Interpreter.Memory

/-!
# A call gives no live object to a frame of its callers

`KeepF c`: a call from a memory with `NLA` keeps the depth and `NLA`, and a live object of a frame up to the depth of the
caller was live before (`KL`). `NLA` alone does not say this: it speaks of the frames above the depth.

* `limI_keepF`: the limit of the plain knot over the ideal runtime has the property.
-/

@[expose] public section

namespace PureVeir.Proof.RcNumR

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof
open PureVeir.Proof.Arena (rcGR extR tabR knotR rtN)
open PureVeir.Proof.Ren (limF chainF)
open PureVeir.Proof.RcMain (fueled)
open PureVeir.Proof.Loop (KL MR Res Ref RespK Resp kernel_resp idealK idealK_runs idealK_arrRuns pgAlloc_resp pgFreeModel_resp)
open PureVeir.Proof.Loop.Conv (idealKB idealB idealKB_ok)
open PureVeir.Proof.Mpn PureVeir.Proof.Mpn.Cnt

variable {T : MTy → TypeAttr} {c : CallOracle}

/-- From `m` to `m'`: the depth and `NLA` are kept, and no live object of a frame up to `j` is new. -/
structure FKept (j : Nat) (m m' : MemoryState) : Prop where
  nla : NLA m'
  kl : KL j m m'
  dep : m'.depth = m.depth

/-- **A call gives no live object to a frame of its callers.** -/
def KeepF (c : CallOracle) : Prop := ∀ s a m r, c s a m = .ok r → NLA m → FKept m.depth m r.1

section
variable {j : Nat} {m m' m'' : MemoryState}

theorem FKept.refl (h : NLA m) : FKept j m m := ⟨h, .refl, rfl⟩

theorem FKept.trans (h : FKept j m m') (h' : FKept j m' m'') : FKept j m m'' :=
  ⟨h'.nla, h.kl.trans h'.kl, h'.dep.trans h.dep⟩

theorem FKept.of_objects (h : NLA m) (ho : m'.objects = m.objects) (hd : m'.depth = m.depth) : FKept j m m' :=
  ⟨h.of_objects ho hd, .of_objects ho, hd⟩

theorem FKept.alloc (h : NLA m) (hj : j < m.depth) {n : UInt64} {p : Pointer}
    (ha : m.alloc n (some m.depth) = .ok (m', p)) : FKept j m m' := by
  obtain ⟨h1, h2⟩ := alloc_nla h ha
  refine ⟨h1, fun i o ho hl k hk hkj => ?_, h2⟩
  rw [(alloc_ok ha).1] at ho
  rcases Loop.getElem?_push' ho with ⟨-, rfl⟩ | ho
  · cases hk; omega
  · exact ⟨o, ho, hl, hk⟩

theorem execOp_keepF (hc : KeepF c) (o : MOp) {regs regs' : Regs} (h : execOp T c o (regs, m) = .ok (regs', m'))
    (hm : NLA m) (hj : j < m.depth) : FKept j m m' := by
  have same : ∀ (r : Regs), Interp.ok (r, m) = (Interp.ok (regs', m') : Interp (Regs × MemoryState)) → FKept j m m' := by
    intro r he; cases he; exact .refl hm
  have call : ∀ {s a} {f : MemoryState × Array RuntimeValue → Interp (Regs × MemoryState)},
      (∀ r, f r = .ok (regs', m') → r.1 = m') → (c s a m >>= f) = .ok (regs', m') → FKept j m m' := by
    intro s a f hf h
    obtain ⟨r, h1, h2⟩ := Interp.bind_eq_ok h
    have h3 := hc _ _ _ _ h1 hm
    rw [hf r h2] at h3
    exact ⟨h3.nla, h3.kl.le (Nat.le_of_lt hj), h3.dep⟩
  have store : ∀ {p v}, m.llvmStore p v = .ok m' → FKept j m m' := fun h => by
    obtain ⟨ho, -, -, hd⟩ := MemoryState.llvmStore_objects h
    exact .of_objects hm ho hd
  have copy : ∀ {p q n}, m.memcpy p q n = .ok m' → FKept j m m' := fun h =>
    .of_objects hm (memcpy_objects h).1 (memcpy_objects h).2
  cases o <;> (try (rename_i ty _; cases (ty : MTy))) <;> (try (rename_i ty _ _; cases (ty : MTy))) <;>
    simp only [execOp] at h <;> repeat' split at h
  all_goals first
    | exact same _ h
    | (cases h; done)
    | exact absurd h binopFail_ne_ok
    | (obtain ⟨v, -, h2⟩ := Interp.bind_eq_ok h; exact same _ h2)
    | (obtain ⟨m1, h1, h2⟩ := Interp.bind_eq_ok h; cases h2; first | exact store h1 | exact copy h1 | exact .alloc hm hj h1)
    | exact call (fun r hr => by grind) h

theorem execOps_keepF (hc : KeepF c) : ∀ (os : List MOp) {regs regs' : Regs} {m m' : MemoryState},
    execOps T c os (regs, m) = .ok (regs', m') → NLA m → j < m.depth → FKept j m m'
  | [], _, _, _, _, h, hm, _ => by cases h; exact .refl hm
  | o :: os, regs, regs', m, m', h, hm, hj => by
    rw [execOps_cons] at h
    obtain ⟨⟨r1, m1⟩, h1, h2⟩ := Interp.bind_eq_ok h
    have h3 := execOp_keepF hc o h1 hm hj
    exact h3.trans (execOps_keepF hc os h2 h3.nla (by rw [h3.dep]; exact hj))

theorem runFrom_keepF (hc : KeepF c) (bs : List MBlock) :
    ∀ (fuel : Nat) (ops : List MOp) (term : MTerm) (regs : Regs) (m : MemoryState)
      (r : RuntimeValue × MemoryState), runFrom T c bs fuel ops term regs m = .ok r → NLA m → j < m.depth → FKept j m r.2
  | 0, _, _, _, _, _, h, _, _ => by cases h
  | fuel + 1, ops, term, regs, m, r, h, hm, hj => by
    obtain ⟨⟨regs', m'⟩, h1, h2⟩ := Loop.Conv.run_ok h
    have h3 := execOps_keepF hc ops h1 hm hj
    rcases h2 with ⟨v, -, rfl⟩ | ⟨l, args, b, vs, r', -, -, -, -, h4⟩
    · exact h3
    · exact h3.trans (runFrom_keepF hc bs fuel _ _ _ _ r h4 h3.nla (by rw [h3.dep]; exact hj))

theorem runFuncCFG_keepF (hc : KeepF c) {fuel : Nat} {fn : MFunc} {a : Array RuntimeValue}
    {r : MemoryState × Array RuntimeValue} (h : runFuncCFG T c fuel fn a m = .ok r) (hm : NLA m) :
    FKept m.depth m r.1 := by
  unfold runFuncCFG at h
  repeat' split at h
  · obtain ⟨⟨rv, m'⟩, h1, h2⟩ := Interp.bind_eq_ok h
    cases h2
    have h3 := runFrom_keepF hc _ _ _ _ _ _ _ h1 hm.depth_succ (Nat.lt_succ_self _)
    refine ⟨popFrame_nla h3.nla h3.dep, fun i o ho hl k hk hkj => ?_, rfl⟩
    simp only [MemoryState.popFrame, Array.getElem?_map, Option.map_eq_some_iff] at ho
    obtain ⟨o', ho', rfl⟩ := ho
    split at hl
    · cases hl
    · rename_i hne
      rw [ite_eq_right hne] at hk
      exact h3.kl i o' ho' hl k hk hkj
  all_goals cases h
end

/-! ## The runtime -/

theorem keepF_fail : KeepF fun _ _ _ => .fail none := fun _ _ _ _ h => by cases h

theorem FKept.of_resp {f : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)} (hf : RespK f f)
    {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue} (h : f a m = .ok r) (hm : NLA m) :
    FKept m.depth m r.1 := by
  rcases hf id (fun _ _ h => h) a m m (MR.start hm) with ⟨e, he⟩ | ⟨e, he⟩ | ⟨r₁, r₂, h1, h2, h3⟩ <;> rw [h] at * <;>
    first | (cases he; done) | (cases h1; exact ⟨h3.2.mr.nla, h3.2.kl, h3.2.dep⟩)

theorem idealKB_keepF (B : Nat) : KeepF (idealKB B) := fun s _ _ _ h hm =>
  .of_resp (kernel_resp idealK_runs idealK_arrRuns s).1 (idealKB_ok h).2.1 hm

theorem baseC_keepF {K : CallOracle} (hK : KeepF K) : KeepF (baseOracleC K) := by
  intro s a m r h hm
  unfold baseOracleC baseOracle at h
  repeat' split at h
  all_goals first
    | exact hK _ _ _ _ h hm
    | exact .of_resp pgFreeModel_resp.weak h hm
    | exact .of_resp pgAlloc_resp.weak h hm
    | cases h

theorem layer_keepF {W : Wrapper} (hW : W.Ok) {F : Nat} (hc : KeepF c) : ∀ fs, KeepF (layer W T F c fs)
  | [] => hc
  | f :: fs => fun s a m r h hm => by
    simp only [layer] at h
    split at h
    · exact runFuncCFG_keepF hc (hW.le _ _ _ _ _ h) hm
    · exact layer_keepF hW hc fs s a m r h hm

theorem idealB_keepF (B F : Nat) : KeepF (idealB T B F) := by
  intro s a m r h hm
  unfold idealB rtN at h
  split at h
  · have hW := checkedRun_ok T
    exact layer_keepF hW (layer_keepF hW (layer_keepF hW (layer_keepF hW (recRuntimeC_ind (P := KeepF)
      (layer_keepF hW (baseC_keepF (idealKB_keepF B)) _) (fun _ h => layer_keepF hW h _) F) _) _) _) _ s a m r h hm
  · cases h

/-! ## The knot -/

variable {fi : Nat} {rt : CallOracle}

theorem rcGR_keepF {E : CallOracle} (hE : KeepF E) (hc : KeepF c) : KeepF (rcGR pgAlloc pgFreeModel T fi E c) := by
  intro s a m r h hm
  unfold rcGR at h
  repeat' split at h
  all_goals first
    | exact runFuncCFG_keepF hc h hm
    | exact .of_resp pgFreeModel_resp.weak h hm
    | exact .of_resp pgAlloc_resp.weak h hm
    | exact hE _ _ _ _ h hm

theorem limGR_keepF {E : CallOracle} (hE : KeepF E) : KeepF (limF (rcGR pgAlloc pgFreeModel T fi E)) := by
  have hk : ∀ k, KeepF (chainF (rcGR pgAlloc pgFreeModel T fi E) k) := fun k => by
    induction k with
    | zero => exact keepF_fail
    | succ k ih => exact rcGR_keepF hE ih
  intro s a m r h hm
  unfold limF at h
  split at h
  · exact hk _ s a m r h hm
  · cases h

theorem knotP_keepF (hr : KeepF rt) (fns : List (ByteArray × Nat × MFunc)) : ∀ n, KeepF (knotP rt T fi fns n)
  | 0 => limGR_keepF keepF_fail
  | n + 1 => limGR_keepF fun s a m r h hm => by
    unfold tabR at h
    split at h
    · exact runFuncCFG_keepF (knotP_keepF hr fns n) h hm
    · exact hr _ _ _ _ h hm

/-- **The oracle of the total simulation gives no live object to a frame of the callers.** -/
theorem limI_keepF (B : Nat) (t : List (ByteArray × MFunc)) : KeepF (limI T B t) := fun s a m r h hm => by
  obtain ⟨N, hN⟩ := limP_ok (idealB_mono B) h 0
  exact knotP_keepF (idealB_keepF B _) _ _ s a m r hN hm

end PureVeir.Proof.RcNumR
