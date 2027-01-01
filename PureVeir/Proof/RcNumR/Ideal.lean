module

public import PureVeir.Proof.RcFrontT.LoopSim
public import PureVeir.Proof.RcNumR.Linked
public import PureVeir.Proof.RcEval.Kern
import all Veir.Interpreter.Memory

/-!
# The ideal number runtime below a bound, and the module's runtime that returns with it

`idealB T B F`: the number functions over the ideal kernels, which compute the result on good arguments in memories with
`nextBase ≤ B` and fail in larger ones. It does not see the call depth, so the comparison of calls with jumps can use it; a
module's own kernels may see the depth outside of their contracts.

`numRt_con`: with kernels that return below `B` (`EvalKernels M B`), what `idealB T B F` returns, `numRt M T F` returns, up to
the frame numbers. It is the converse of `rtN_resp` (`RcNumR/Linked.lean`): `Con` for `Ref`.
-/

@[expose] public section

namespace PureVeir.Proof.Loop.Conv

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof
open PureVeir.Proof.Arena (rtN IsRt rtDecls numRt)
open PureVeir.Proof.RcLink (TOK)
open PureVeir.Proof.RcNumR (rtDecls_weak)
open PureVeir.Proof.RcEval (EvalKernels)
open PureVeir.Proof.RcMain.Free.CntLink (moduleCnt objK objK_iff arrK cntKernels cntKernels_runs cntKernels_arr)
open PureVeir.Proof.Mpn PureVeir.Proof.Mpn.Cnt

variable {T : MTy → TypeAttr} {φ : Nat → Nat} {m₁ m₂ : MemoryState} {c₁ c₂ : CallOracle}

/-- **The ideal kernels in memories below `B`.** The kernels on arrays fail: `EvalKernels` does not say that those of the
    module return, and no entry point of `rtDecls` calls one. -/
noncomputable def idealKB (B : Nat) : CallOracle := fun s a m =>
  if m.nextBase ≤ B ∧ s ∉ arrKernels.map sym then idealK s a m else .fail none

/-- **The ideal number runtime below `B`**, at the fuel `F`. -/
noncomputable def idealB (T : MTy → TypeAttr) (B F : Nat) : CallOracle :=
  rtN (cntRuntime (checkedRun T) T F (idealKB B))

theorem idealKB_ok {B : Nat} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h : idealKB B s a m = .ok r) :
    m.nextBase ≤ B ∧ idealK s a m = .ok r ∧ s ∉ arrKernels.map sym := by
  unfold idealKB at h
  split at h
  · rename_i hb; exact ⟨hb.1, h, hb.2⟩
  · cases h

/-! ## Outcomes -/

theorem Con.of_ref {α β : Type} {R : α → β → Prop} {x : Interp α} {y : Interp β} (h : Ref R x y)
    (hr : ∀ b, y = .ok b → ∃ a, x = .ok a) : Con R x y := by
  rintro b rfl
  obtain ⟨a, rfl⟩ := hr b rfl
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨a, _, h1, h2, h3⟩
  · cases h
  · cases h
  · cases h1; cases h2; exact ⟨_, rfl, h3⟩

/-- The relation without the values returned. -/
def ConK (g₁ g₂ : Ext) : Prop :=
  ∀ φ, SMono φ → ∀ a m₁ m₂, MR φ m₁ m₂ →
    Con (fun r₁ r₂ => r₁.2.size = r₂.2.size ∧ Res φ m₁.depth m₁ r₁.1 r₂.1) (g₁ a m₁) (g₂ a m₂)

theorem ConK.of {g₁ g₂ : Ext} (h : RespF g₁ g₂) : ConK g₁ g₂ := fun φ hφ a m₁ m₂ hm =>
  (h φ hφ a m₁ m₂ hm).mono fun _ _ hr => ⟨by rw [hr.1], hr.2⟩

/-- The oracles, at `weakNames` without the values returned. -/
def ConW (c₁ c₂ : CallOracle) : Prop :=
  ∀ s, ConK (c₁ s) (c₂ s) ∧ (s ∉ weakNames.map sym → RespF (c₁ s) (c₂ s))

theorem ConW.of {s : ByteArray} (h : RespF (c₁ s) (c₂ s)) :
    ConK (c₁ s) (c₂ s) ∧ (s ∉ weakNames.map sym → RespF (c₁ s) (c₂ s)) := ⟨ConK.of h, fun _ => h⟩

/-! ## The kernels -/

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {B : Nat}

theorem idealExt_ok {P : Array RuntimeValue → MemoryState → Prop} {f : Ext} {a : Array RuntimeValue}
    {m : MemoryState} {r : MemoryState × Array RuntimeValue} (h : idealExt P f a m = .ok r) : P a m := by
  unfold idealExt at h
  split at h
  · assumption
  · cases h

theorem objCheck_ok {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (hs : s ∉ arrKernels.map sym) (h : interpretSym M s a m = .ok r) (hc : RsConform T (.i 64) r.2)
    (ho : r.1.objects = m.objects) (hd : r.1.depth = m.depth) : ∃ r, objK (cntKernels M T) s a m = .ok r := by
  refine ⟨r, objK_iff.2 ⟨?_, ho, hd⟩⟩
  unfold cntKernels arrK
  rw [ite_eq_right fun hc => hs hc.1]
  exact checkRes_iff.2 ⟨h, hc⟩

theorem int_conf (hT : TOK T) (x : LLVM.Int 64) : RsConform T (.i 64) #[.int 64 x] := by
  obtain ⟨_, h⟩ := hT.int 64
  intro rv hrv
  simp only [List.mem_singleton] at hrv; subst hrv
  exact conforms_intT h x

/-- **The kernels of the module return on good arguments below `B`.** -/
theorem kernels_ret (hT : TOK T) (hK : EvalKernels M B) {s : ByteArray} {a : Array RuntimeValue}
    {r : MemoryState × Array RuntimeValue} (h : MR φ m₁ m₂) (hr : idealKB B s a m₂ = .ok r) :
    ∃ r, objK (cntKernels M T) s a m₁ = .ok r := by
  obtain ⟨hb, hr, hs⟩ := idealKB_ok hr
  have hb1 : m₁.nextBase ≤ B := by rw [← h.nextBase]; exact hb
  have lin : ∀ {f : List Nat → List Nat → List Nat × Nat}, LinP a m₂ →
      LinRun f (interpretSym M s) → RcEval.LinReturns B (interpretSym M s) →
      ∃ r, objK (cntKernels M T) s a m₁ = .ok r := by
    rintro f ⟨rp, ap, bp, as, bs, n, rfl, hp⟩ h1 h2
    have hp' := LinearPre.mr h hp
    obtain ⟨r, e, h3, h4, -⟩ := RcEval.okOrFail_ok (h1 _ _ _ _ _ _ _ hp') (h2 _ _ _ _ _ _ _ hb1 hp')
    exact objCheck_ok hs e (h3 ▸ int_conf hT _) h4.objects h4.depth
  have bit : ∀ o : BitOp, s = sym o.kern → LinP a m₂ → ∃ r, objK (cntKernels M T) s a m₁ = .ok r := by
    rintro o rfl ⟨rp, ap, bp, as, bs, n, rfl, hp⟩
    have hp' := LinearPre.mr h hp
    obtain ⟨m', x, h0⟩ := hK.bit o _ _ _ _ _ _ _ hb1 hp'
    obtain ⟨r, e, _, _, h4, -⟩ := RcEval.okOrFail_ok (RcEval.kernelRuns_bit hK.runs o _ _ _ _ _ _ _ hp') ⟨_, h0⟩
    rw [h0] at e; cases e
    exact objCheck_ok hs h0 (int_conf hT _) h4.objects h4.depth
  by_cases h1 : s = sym addName
  · subst h1; rw [idealK_lin (by decide)] at hr; exact lin (idealExt_ok hr) hK.runs.add hK.add
  by_cases h2 : s = sym subName
  · subst h2; rw [idealK_lin (by decide)] at hr; exact lin (idealExt_ok hr) hK.runs.sub hK.sub
  by_cases h3 : s = sym mulName
  · subst h3; rw [idealK_mul] at hr
    obtain ⟨rp, up, vp, us, vs, rfl, hp⟩ := idealExt_ok hr
    have hp' : MulPre m₁ rp up vp us vs :=
      ⟨h.heapInv hp.inv, h.wordsAt hp.u, h.wordsAt hp.v, h.wordsAt hp.r, hp.ou, hp.ov⟩
    obtain ⟨m', x, h0⟩ := hK.mul _ _ _ _ _ _ hb1 hp'
    obtain ⟨r, e, _, _, h4, -⟩ := RcEval.okOrFail_ok (hK.runs.mul _ _ _ _ _ _ hp') ⟨_, h0⟩
    rw [h0] at e; cases e
    exact objCheck_ok hs h0 (int_conf hT _) h4.objects h4.depth
  by_cases h4 : s = sym andName
  · subst h4; rw [idealK_lin (by decide)] at hr; exact bit .land rfl (idealExt_ok hr)
  by_cases h5 : s = sym iorName
  · subst h5; rw [idealK_lin (by decide)] at hr; exact bit .lor rfl (idealExt_ok hr)
  by_cases h6 : s = sym xorName
  · subst h6; rw [idealK_lin (by decide)] at hr; exact bit .xor rfl (idealExt_ok hr)
  by_cases h7 : s = sym shiftName
  · subst h7; rw [idealK_shift] at hr
    obtain ⟨rp, up, us, sh, lo, rfl, hp⟩ := idealExt_ok hr
    have hp' : ShiftPre m₁ rp up us sh lo :=
      ⟨h.heapInv hp.inv, h.wordsAt hp.u, h.liveHolds hp.r, h.wordsAt hp.r0, hp.sh0, hp.sh64, hp.lo_lt, hp.ou⟩
    obtain ⟨m', x, h0⟩ := hK.shift _ _ _ _ _ _ hb1 hp'
    obtain ⟨r, e, _, _, h4, -⟩ := RcEval.okOrFail_ok (hK.runs.shift _ _ _ _ _ _ hp') ⟨_, h0⟩
    rw [h0] at e; cases e
    exact objCheck_ok hs h0 (int_conf hT _) h4.objects h4.depth
  · have e : idealK s = fun _ _ => .ub none := by
      unfold idealK
      rw [ite_eq_right (by simp [linNames, h1, h2, h4, h5, h6]), ite_eq_right h3, ite_eq_right h7]
      unfold idealArr
      split
      · rename_i A hA
        refine absurd ?_ hs
        have he : sym A.kernel = s := by simpa using List.find?_some hA
        exact he ▸ List.mem_map_of_mem (List.mem_map_of_mem (List.mem_of_find?_eq_some hA))
      · rfl
    rw [e] at hr; cases hr

/-- **The kernels of the module return with the ideal ones below `B`.** -/
theorem kernel_con (hT : TOK T) (hK : EvalKernels M B) : ConW (objK (cntKernels M T)) (idealKB B) := by
  have hR : RespW (objK (cntKernels M T)) idealK := kernel_resp (cntKernels_runs hK.runs) (cntKernels_arr M T)
  refine fun s => ⟨fun φ hφ a m₁ m₂ h b hb => ?_, fun hs φ hφ a m₁ m₂ h b hb => ?_⟩
  · exact Con.of_ref ((hR s).1 φ hφ a m₁ m₂ h) (fun _ _ => kernels_ret hT hK h hb) b (idealKB_ok hb).2.1
  · exact Con.of_ref ((hR s).2 hs φ hφ a m₁ m₂ h) (fun _ _ => kernels_ret hT hK h hb) b (idealKB_ok hb).2.1

/-! ## Functions that do not read `kv` -/

/-- `c` that fails at `weakNames`. -/
theorem strong_con (h : ConW c₁ c₂) : RespC c₁ (strong c₂) := by
  intro s
  unfold strong
  split
  · exact fun _ _ _ _ _ _ => .fail
  · rename_i hs; exact (h s).2 hs

theorem execOp_kvC (hc : ConW c₁ c₂) (hφ : SMono φ) (h : MR φ m₁ m₂) {r₁ r₂ : Regs} (hr : Akv r₁ r₂) (o : MOp)
    (ho : kvOp o = true) {j : Nat} (hj : j < m₁.depth) :
    Con (fun a b => Akv a.1 b.1 ∧ Res φ j m₁ a.2 b.2) (execOp T c₁ o (r₁, m₁)) (execOp T c₂ o (r₂, m₂)) := by
  simp only [kvOp, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at ho
  obtain ⟨ho, hrd⟩ := ho
  have key : execOp T c₂ o (r₂, m₂) = execOp T (strong c₂) o (r₂, m₂) →
      Con (fun a b => Akv a.1 b.1 ∧ Res φ j m₁ a.2 b.2) (execOp T c₁ o (r₁, m₁)) (execOp T c₂ o (r₂, m₂)) := by
    intro e
    rw [e]
    exact (Conv.execOp_sim (strong_con hc) hφ h (P := fun s => s ≠ "kv") hr o (fun s hs he => hrd (he ▸ hs))
      (Nat.le_of_lt hj) (fun _ => hj)).mono fun a b hab => ⟨fun s hs => hab.1 s (.inl hs), hab.2⟩
  cases o with
  | const _ ty _ => exact key (by cases ty <;> rfl)
  | binop _ _ ty _ _ => exact key (by cases ty <;> rfl)
  | icmp _ _ ty _ _ => exact key (by cases ty <;> rfl)
  | cast => exact key rfl
  | gep => exact key rfl
  | gepDyn => exact key rfl
  | load => exact key rfl
  | store => exact key rfl
  | callInd => cases ho
  | addressof => exact key rfl
  | alloca => exact key rfl
  | memcpy => exact key rfl
  | call r ty f args =>
    by_cases hw : f ∈ weakNames
    · obtain rfl : r = "kv" := by simpa [kvCall, hw] using ho
      have hrd' : ∀ a ∈ args, r₁ a.1 = r₂ a.1 := fun a ha =>
        hr _ fun he => hrd (by rw [← he]; exact List.mem_map.2 ⟨a, ha, rfl⟩)
      simp only [execOp, mapM_regs_congr args hrd']
      split
      · rename_i vs _
        refine Con.bind ((hc (sym f)).1 φ hφ vs.toArray m₁ m₂ h) ?_
        rintro ⟨n₁, rs₁⟩ ⟨n₂, rs₂⟩ ⟨h1, h2⟩
        obtain ⟨rs₁⟩ := rs₁
        obtain ⟨rs₂⟩ := rs₂
        have h1 : rs₁.length = rs₂.length := h1
        match rs₁, rs₂, h1 with
        | [], [], _ => exact .fail
        | _ :: _ :: _, _ :: _ :: _, _ => exact .fail
        | [v₁], [v₂], _ =>
          refine .ok ⟨fun s hs => ?_, h2.mr, h2.dep, h2.kl.le (Nat.le_of_lt hj)⟩
          simp only [Regs.set, ite_eq_right hs]; exact hr s hs
      · exact .fail
    · refine key ?_
      have : strong c₂ (sym f) = c₂ (sym f) := by
        unfold strong
        rw [ite_eq_right fun hm => by
          obtain ⟨k, hk, e⟩ := List.mem_map.1 hm
          exact hw (sym_inj e ▸ hk)]
      simp only [execOp, this]

theorem execOps_kvC (hc : ConW c₁ c₂) (hφ : SMono φ) {j : Nat} : ∀ (os : List MOp) {r₁ r₂ : Regs}
    {m₁ m₂ : MemoryState}, os.all kvOp = true → Akv r₁ r₂ → MR φ m₁ m₂ → j < m₁.depth →
    Con (fun a b => Akv a.1 b.1 ∧ Res φ j m₁ a.2 b.2) (execOps T c₁ os (r₁, m₁)) (execOps T c₂ os (r₂, m₂))
  | [], _, _, _, _, _, hr, h, _ => .ok ⟨hr, h.res⟩
  | o :: os, r₁, r₂, m₁, m₂, ho, hr, h, hj => by
    rw [List.all_cons, Bool.and_eq_true] at ho
    rw [execOps_cons, execOps_cons]
    refine Con.bind (execOp_kvC hc hφ h hr o ho.1 hj) ?_
    rintro ⟨r₁', n₁⟩ ⟨r₂', n₂⟩ ⟨h1, h2⟩
    have hd : n₁.depth = m₁.depth := h2.dep
    exact (execOps_kvC hc hφ os ho.2 h1 h2.mr (by rw [hd]; exact hj)).mono fun a b hab => ⟨hab.1, h2.trans hab.2⟩

theorem runFrom_kvC (hc : ConW c₁ c₂) (hφ : SMono φ) {bs : List MBlock}
    (hbs : ∀ b ∈ bs, b.ops.toList.all kvOp = true ∧ "kv" ∉ termReads b.term) {j : Nat} :
    ∀ (g : Nat) (ops : List MOp) (term : MTerm) (r₁ r₂ : Regs) {m₁ m₂ : MemoryState}, ops.all kvOp = true →
      "kv" ∉ termReads term → Akv r₁ r₂ → MR φ m₁ m₂ → j < m₁.depth →
      Con (fun a b => a.1 = b.1 ∧ Res φ j m₁ a.2 b.2) (runFrom T c₁ bs g ops term r₁ m₁)
        (runFrom T c₂ bs g ops term r₂ m₂)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => by simp only [runFrom]; exact .fail
  | g + 1, ops, term, r₁, r₂, m₁, m₂, ho, ht, hr, h, hj => by
    intro x hx
    obtain ⟨⟨q₂, n₂⟩, h1, h2⟩ := run_ok hx
    obtain ⟨⟨q₁, n₁⟩, h3, h4, h5⟩ := execOps_kvC hc hφ ops ho hr h hj _ h1
    simp only at h4 h5 h2
    have hd : n₁.depth = m₁.depth := h5.dep
    have hag : ∀ s ∈ termReads term, q₁ s = q₂ s := fun s hs => h4 s fun he => ht (he ▸ hs)
    have hte := termExit_ag term hag
    rcases h2 with ⟨v, h6, rfl⟩ | ⟨l, args, b, vs, r', h6, h7, h8, h9, h10⟩
    · refine ⟨(v, n₁), ?_, rfl, h5⟩
      rw [PureVeir.Proof.runFrom_succ, h3, Interp.bind_ok]; dsimp only; rw [hte, h6]; rfl
    · obtain ⟨-, harg⟩ := termExit_jump h6
      have hl : b.args.length = vs.length := by
        by_cases hl : b.args.length = vs.length
        · exact hl
        · rw [bindInto_none _ _ _ hl] at h9; cases h9
      obtain ⟨r'', h9'⟩ := bindInto_some q₁ b.args vs hl
      obtain ⟨hb1, hb2⟩ := hbs b (List.mem_of_find?_eq_some h7)
      obtain ⟨a, h11, h12, h13⟩ := runFrom_kvC hc hφ hbs g _ _ r'' r' hb1 hb2
        (fun s hs => bindInto_agree _ _ h9' h9 s (.inr (h4 s hs))) h5.mr (by rw [hd]; exact hj) _ h10
      refine ⟨a, ?_, h12, h5.trans h13⟩
      rw [PureVeir.Proof.runFrom_succ, h3, Interp.bind_ok]
      dsimp only
      rw [hte, h6, Interp.bind_ok]
      simp only [h7, mapM_regs_congr args fun a ha => hag a.1 (harg a ha), h8, h9', h11]

/-- **A function that does not read `kv`** returns with the second run. -/
theorem runFunc_kvC (hc : ConW c₁ c₂) (g : Nat) {f : MFunc} (hf : kvFn f = true) :
    RespF (runFuncCFG T c₁ g f) (runFuncCFG T c₂ g f) := by
  have hbs : ∀ b ∈ f.blocks, b.ops.toList.all kvOp = true ∧ "kv" ∉ termReads b.term := fun b hb => by
    have := List.all_eq_true.1 hf b hb
    simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at this
    exact this
  intro φ hφ a m₁ m₂ h
  unfold runFuncCFG
  split
  · rename_i b₀ bs hB
    split
    · obtain ⟨h1, h2⟩ := hbs b₀ (by rw [hB]; exact List.mem_cons_self)
      exact call_con hφ h (runFrom_kvC hc (upφ_mono hφ _) hbs _ _ _ _ _ h1 h2 (fun _ _ => rfl)
        h.enter (Nat.lt_succ_self _))
    · exact .fail
  · exact .fail

/-! ## The runtime -/

theorem checkedRun_con (f : MFunc) {g₁ g₂ : Ext} (h : RespF g₁ g₂) :
    RespF (checkedRun T f g₁) (checkedRun T f g₂) := by
  intro φ hφ a m₁ m₂ hm b hb
  obtain ⟨h1, h2, h3⟩ := checkedRun_iff.1 hb
  obtain ⟨r, e, h4, h5⟩ := h φ hφ a m₁ m₂ hm b h2
  exact ⟨r, checkedRun_iff.2 ⟨h1, e, by rw [h4]; exact h3⟩, h4, h5⟩

theorem layer_con (F : Nat) (hc : ConW c₁ c₂) : ∀ (fs : List MFunc), (∀ f ∈ fs, kvFn f = true) →
    ConW (layer (checkedRun T) T F c₁ fs) (layer (checkedRun T) T F c₂ fs)
  | [], _ => hc
  | f :: fs, hf => by
    intro s
    have ih := layer_con F hc fs (fun g hg => hf g (List.mem_cons_of_mem _ hg)) s
    simp only [layer]
    split
    · exact ConW.of (c₁ := fun _ => _) (c₂ := fun _ => _) (s := s)
        (checkedRun_con (T := T) f (runFunc_kvC (T := T) hc F (hf f List.mem_cons_self)))
    · exact ih

theorem base_con {K₁ K₂ : CallOracle} (hK : ConW K₁ K₂) : ConW (baseOracleC K₁) (baseOracleC K₂) := by
  intro s
  unfold baseOracleC
  split
  · exact ⟨ConK.of pgFree_con, fun _ => pgFree_con⟩
  split
  · exact hK s
  unfold baseOracle
  split
  · exact ⟨ConK.of pgAlloc_con, fun _ => pgAlloc_con⟩
  split
  · exact hK s
  · have h : RespF (fun _ _ => .fail none) (fun _ _ => .fail none) := fun _ _ _ _ _ _ => .fail
    exact ⟨ConK.of h, fun _ => h⟩

/-- The runtime over kernels that return with others. -/
theorem cntRuntime_con {K₁ K₂ : CallOracle} (hK : ConW K₁ K₂) (F : Nat) :
    ConW (cntRuntime (checkedRun T) T F K₁) (cntRuntime (checkedRun T) T F K₂) := by
  have hf := kvFns
  have hr : ∀ n, ConW (recRuntimeC (checkedRun T) T F K₁ n) (recRuntimeC (checkedRun T) T F K₂ n) := fun n => by
    induction n with
    | zero => exact layer_con F (base_con hK) limbFnsC fun f h => hf f (by simp [cntFns, h])
    | succ n ih => exact layer_con F ih recFnsC fun f h => hf f (by simp [cntFns, h])
  unfold cntRuntime bigRuntimeC lowRuntimeC midRuntimeC
  exact layer_con F (layer_con F (layer_con F (layer_con F (hr F) _ fun f h => hf f (by simp [cntFns, h])) _
    fun f h => hf f (by simp [cntFns, h])) _ fun f h => hf f (by simp [cntFns, h])) _
    fun f h => hf f (by simp [cntFns, h])

theorem rtN_con (h : ConW c₁ c₂) : RespC (rtN c₁) (rtN c₂) := by
  intro s
  unfold rtN
  split
  · rename_i hs
    obtain ⟨q, hq, rfl⟩ := id hs
    exact (h q.1).2 (rtDecls_weak q hq)
  · exact fun _ _ _ _ _ _ => .fail

/-- **(S4) What the ideal runtime below `B` returns, the runtime of the module returns**, with kernels that return below
    `B`. -/
theorem numRt_con (hT : TOK T) (hK : EvalKernels M B) (F : Nat) : RespC (numRt M T F) (idealB T B F) :=
  rtN_con (cntRuntime_con (kernel_con hT hK) F)

end PureVeir.Proof.Loop.Conv
