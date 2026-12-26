module

public import PureVeir.Proof.RcEval.Rel
public import PureVeir.Proof.Mpn.Link
public import PureVeir.Proof.Mpn.BitOp
public import PureVeir.Proof.RcLink.KnotLink
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The handlers of the evaluator

`EvalKernels M B`: the kernels of the module `M` meet their contracts (`KernelRuns`, as in `rcCnt_module`), and add,
subtract, multiply and shift return in memories with `nextBase ≤ B`. A bound is needed: linked machine code does not return in
a memory without room for its stack frame (`KernelLink.not_models`), and it does with room (`Linked.lean`).
`evalExt_sound`: a run of `evalExt` that returns is a run of `interpretSym M`.
-/

@[expose] public section

namespace PureVeir.Proof.RcEval

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.Mpn PureVeir.Proof.RcLink

/-- The runtime value `rv` is the value of the evaluator. -/
def VR : KV → RuntimeValue → Prop
  | .i w n, rv => n < 2 ^ w ∧ rv = .int w (.val (BitVec.ofNat w n))
  | .p a, rv => a < 2 ^ 64 ∧ rv = .addr (.val (ptrAt a))
  | .u, rv => ∃ x, rv = .int 64 x

/-- The same for lists. -/
def VRs : List KV → List RuntimeValue → Prop
  | [], [] => True
  | v :: vs, rv :: rvs => VR v rv ∧ VRs vs rvs
  | _, _ => False

theorem VRs.cons {v : KV} {vs : List KV} : ∀ {rvs : List RuntimeValue}, VRs (v :: vs) rvs →
    ∃ rv rs, rvs = rv :: rs ∧ VR v rv ∧ VRs vs rs
  | [], h => h.elim
  | rv :: rs, h => ⟨rv, rs, rfl, h⟩

theorem VRs.nil : ∀ {rvs : List RuntimeValue}, VRs [] rvs → rvs = []
  | [], _ => rfl
  | _ :: _, h => h.elim

variable {n₀ d₀ B : Nat} {k k' : KM} {m m' : MemoryState}

theorem MR.wordsAt (h : MR n₀ d₀ B k m) {a n : Nat} {ws : List Nat} (hk : k.ok a (8 * n) = true)
    (hw : k.words a n = some ws) : ws.length = n ∧ Mpn.WordsAt m a ws := by
  obtain ⟨h1, h2, h3⟩ := words_br h.bytes hw
  subst h1
  exact ⟨rfl, LiveHolds.of_heapHolds (h.holds hk).1, h2, h3⟩

/-- A function that writes the words `ws`. -/
theorem MR.putWords (h : MR n₀ d₀ B k m) {r : Nat} {ws : List Nat} (hp : k.putWords r ws = some k')
    (hw : Writes m m' r (8 * ws.length)) (hb : Mpn.WordsAt m' r ws) : MR n₀ d₀ B k' m' := by
  obtain ⟨⟨M, rfl⟩, h2⟩ := putWords_br (g := bytesOf m') h.bytes hp hb.2.1 (Nat.le_of_lt hb.1.lt) hw.bytes hb.2.2
  exact h.writes hw h2

/-- A kernel call of the evaluator is in a memory below `B`. -/
theorem MR.nextBase_le (h : MR n₀ d₀ B k m) (hn : k.next ≤ k.lim) : m.nextBase ≤ B := by
  rw [h.next]; exact Nat.le_trans hn h.lim.2.2

/-- What `evalLin g` needs of the function `f`. -/
def LinOk (B : Nat) (g : Nat → List Nat → List Nat → List Nat × KV) (f : Ext) : Prop :=
  ∀ m rp ap bp as bs n, m.nextBase ≤ B → LinearPre m rp ap bp as bs n →
    ∃ m' rv, f (args3 rp ap bp n) m = .ok (m', #[rv]) ∧ VR (g n as bs).2 rv ∧ (g n as bs).1.length = n ∧
      Writes m m' rp (8 * n) ∧ Mpn.WordsAt m' rp (g n as bs).1

/-- The function returns on arrays of `n` words, in memories below `B`. -/
def LinReturns (B : Nat) (f : Ext) : Prop :=
  ∀ m rp ap bp as bs n, m.nextBase ≤ B → LinearPre m rp ap bp as bs n → ∃ r, f (args3 rp ap bp n) m = .ok r

/-- A contract that allows failure, with a run that returns. -/
theorem okOrFail_ok {α : Type} {x : Interp α} {Q : α → Prop} (h : OkOrFail x Q) (hr : ∃ r, x = .ok r) :
    ∃ r, x = .ok r ∧ Q r := by
  obtain ⟨r, hr⟩ := hr
  rcases h with ⟨op, h⟩ | h
  · rw [hr] at h; cases h
  · exact h

theorem linOk_add {f : Ext} (h : LinRun kAdd f) (hr : LinReturns B f) : LinOk B evalAdd f := by
  intro m rp ap bp as bs n hB hp
  obtain ⟨⟨m', rs⟩, h1, h0, h2, h3⟩ := okOrFail_ok (h m rp ap bp as bs n hp) (hr m rp ap bp as bs n hB hp)
  simp only at h0 h2 h3
  subst h0
  obtain rfl := hp.la
  unfold evalAdd
  rw [force_eq]
  have ha := lval_lt hp.a.2.1
  have hb := lval_lt hp.b.2.1
  rw [hp.lb] at hb
  refine ⟨m', _, h1, ⟨?_, rfl⟩, toWords_length _ _, h2, h3⟩
  have : (lval as + lval bs) / 2 ^ (64 * as.length) < 2 := Nat.div_lt_of_lt_mul (by omega)
  omega

theorem linOk_sub {f : Ext} (h : LinRun kSub f) (hr : LinReturns B f) : LinOk B evalSub f := by
  intro m rp ap bp as bs n hB hp
  obtain ⟨⟨m', rs⟩, h1, h0, h2, h3⟩ := okOrFail_ok (h m rp ap bp as bs n hp) (hr m rp ap bp as bs n hB hp)
  simp only at h0 h2 h3
  subst h0
  obtain rfl := hp.la
  unfold evalSub
  rw [force_eq, force_eq]
  refine ⟨m', _, h1, ⟨by split <;> decide, ?_⟩, toWords_length _ _, h2, h3⟩
  have : (if Nat.ble (lval bs) (lval as) = true then 0 else 1) = if lval as < lval bs then 1 else 0 := by
    simp only [Nat.ble_eq]
    by_cases hc : lval as < lval bs
    · rw [ite_eq_left hc, ite_eq_right (by omega)]
    · rw [ite_eq_right hc, ite_eq_left (by omega)]
  simp only [this]
  rfl

theorem evalLin_sound {g : Nat → List Nat → List Nat → List Nat × KV} {f : Ext} (hf : LinOk B g f)
    {args : List KV} {v : KV} {rvs : List RuntimeValue} (he : evalLin g args k = some (v, k'))
    (h : MR n₀ d₀ B k m) (hv : VRs args rvs) :
    ∃ m' rv, f rvs.toArray m = .ok (m', #[rv]) ∧ VR v rv ∧ MR n₀ d₀ B k' m' ∧ m'.depth = m.depth := by
  unfold evalLin at he
  split at he
  · rename_i r a b n
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv1⟩ := hv.cons
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv2⟩ := hv1.cons
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv3⟩ := hv2.cons
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv4⟩ := hv3.cons
    obtain rfl := hv4.nil
    · split at he
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hc
        obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
        split at he
        · rename_i as bs ha hb
          obtain ⟨la, wa⟩ := h.wordsAt h4 ha
          obtain ⟨lb, wb⟩ := h.wordsAt h5 hb
          obtain ⟨m', rv, e1, e2, e3, e4, e5⟩ := hf m r a b as bs n (h.nextBase_le h6)
            ⟨h.inv, la, lb, wa, wb, LiveHolds.of_heapHolds (h.holds h3).1, h1, h2⟩
          split at he
          · rename_i k1 hp
            cases he
            exact ⟨m', rv, e1, e2, h.putWords hp (by rw [e3]; exact e4) e5, e4.depth⟩
          · cases he
        · cases he
      · cases he
  · cases he

/-- The multiplication returns a word on its arrays, in memories below `B`. The word is not specified. -/
def MulReturns (B : Nat) (f : Ext) : Prop :=
  ∀ m rp up vp us vs, m.nextBase ≤ B → MulPre m rp up vp us vs →
    ∃ m' x, f (mulArgs rp up vp us.length vs.length) m = .ok (m', #[.int 64 x])

theorem evalMul_sound {f : Ext} (hf : MulRun f) (hr : MulReturns B f)
    {args : List KV} {v : KV} {rvs : List RuntimeValue} (he : evalMul args k = some (v, k'))
    (h : MR n₀ d₀ B k m) (hv : VRs args rvs) :
    ∃ m' rv, f rvs.toArray m = .ok (m', #[rv]) ∧ VR v rv ∧ MR n₀ d₀ B k' m' ∧ m'.depth = m.depth := by
  unfold evalMul at he
  split at he
  · rename_i r a b un vn
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv1⟩ := hv.cons
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv2⟩ := hv1.cons
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv3⟩ := hv2.cons
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv4⟩ := hv3.cons
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv5⟩ := hv4.cons
    obtain rfl := hv5.nil
    · simp only at he
      split at he
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hc
        obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
        split at he
        · rename_i us vs zs ha hb hz
          split at he
          · rename_i hzs
            subst hzs
            obtain ⟨rfl, wa⟩ := h.wordsAt h4 ha
            obtain ⟨rfl, wb⟩ := h.wordsAt h5 hb
            obtain ⟨-, wz⟩ := h.wordsAt h3 hz
            have hpre : MulPre m r a b us vs := ⟨h.inv, wa, wb, wz, h1, h2⟩
            obtain ⟨m', x, e1⟩ := hr m r a b us vs (h.nextBase_le h6) hpre
            obtain ⟨r', e0, -, -, e2, e4⟩ := okOrFail_ok (hf m r a b us vs hpre) ⟨_, e1⟩
            rw [e1] at e0; cases e0
            have hlt := mul_lt wa.2.1 wb.2.1
            have e3 : kMul us vs = toWords (us.length + vs.length) (lval us * lval vs) ++ [0] := by
              refine lval_inj (limbs_toWords _ _) (limbs_append.mpr ⟨limbs_toWords _ _, limbs_replicate_zero 1⟩)
                (by simp [kMul]) ?_
              unfold kMul
              rw [lval_append, lval_toWords_of_lt hlt, lval_toWords_of_lt]
              · simp
              · exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
            rw [e3] at e4
            split at he
            · rename_i k1 hp
              cases he
              exact ⟨m', _, e1, ⟨x, rfl⟩, h.putWords hp (by simpa using e2) e4, e2.depth⟩
            · cases he
          · cases he
        · cases he
      · cases he
  · cases he

/-- The shift returns a word on its arrays, in memories below `B`. The word is not specified. -/
def ShiftReturns (B : Nat) (f : Ext) : Prop :=
  ∀ m rp up us sh lo, m.nextBase ≤ B → ShiftPre m rp up us sh lo →
    ∃ m' x, f (shiftArgs rp up us.length sh) m = .ok (m', #[.int 64 x])

theorem evalShift_sound {f : Ext} (hf : ShiftRun f) (hr : ShiftReturns B f)
    {args : List KV} {v : KV} {rvs : List RuntimeValue} (he : evalShift args k = some (v, k'))
    (h : MR n₀ d₀ B k m) (hv : VRs args rvs) :
    ∃ m' rv, f rvs.toArray m = .ok (m', #[rv]) ∧ VR v rv ∧ MR n₀ d₀ B k' m' ∧ m'.depth = m.depth := by
  unfold evalShift at he
  split at he
  · rename_i r a n sh
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv1⟩ := hv.cons
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv2⟩ := hv1.cons
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv3⟩ := hv2.cons
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv4⟩ := hv3.cons
    obtain rfl := hv4.nil
    split at he
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hc
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
      split at he
      · rename_i us lo hu hlo
        split at he
        · rename_i hl
          rw [Nat.ble_eq] at hl
          obtain ⟨rfl, wu⟩ := h.wordsAt h3 hu
          have hlo' : k.words r 1 = some [lo] := by simp only [KM.words, hlo]
          have hk1 : k.ok r (8 * 1) = true := (load_br h.bytes hlo).1
          obtain ⟨-, wr⟩ := h.wordsAt hk1 hlo'
          have hpre : ShiftPre m r a us sh lo :=
            ⟨h.inv, wu, LiveHolds.of_heapHolds (h.holds h2).1, wr, h4, h5, hl, h1⟩
          obtain ⟨m', x, e1⟩ := hr m r a us sh lo (h.nextBase_le h6) hpre
          obtain ⟨r', e0, -, -, e2, e4⟩ := okOrFail_ok (hf m r a us sh lo hpre) ⟨_, e1⟩
          rw [e1] at e0; cases e0
          split at he
          · rename_i k1 hp
            cases he
            exact ⟨m', _, e1, ⟨x, rfl⟩, h.putWords hp (by simpa using e2) e4, e2.depth⟩
          · cases he
        · cases he
      · cases he
    · cases he
  · cases he

/-- A kernel that works word by word returns a word on its arrays, in memories below `B`. The word is not specified. -/
def BitReturns (B : Nat) (f : Ext) : Prop :=
  ∀ m rp ap bp as bs n, m.nextBase ≤ B → LinearPre m rp ap bp as bs n →
    ∃ m' x, f (args3 rp ap bp n) m = .ok (m', #[.int 64 x])

theorem kernelRuns_bit {K : CallOracle} (h : KernelRuns K) (o : BitOp) : BitRun o.sem (K (sym o.kern)) := by
  cases o
  · exact h.and
  · exact h.ior
  · exact h.xor

/-- **What the evaluator needs of the kernels of the module `M`.** The evaluator does not run the kernels of `BitOp`;
    the theorems on runs that return (`RcRet`) use `bit`. -/
structure EvalKernels {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (B : Nat) : Prop where
  runs : KernelRuns (interpretSym M)
  add : LinReturns B (interpretSym M (sym addName))
  sub : LinReturns B (interpretSym M (sym subName))
  mul : MulReturns B (interpretSym M (sym mulName))
  shift : ShiftReturns B (interpretSym M (sym shiftName))
  bit : ∀ o : BitOp, BitReturns B (interpretSym M (sym o.kern))

/-- **A handler of the evaluator that returns is the handler of the interpreter.** -/
theorem evalExt_sound {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} (hM : RcHandlers M) (hK : EvalKernels M B)
    {f : String} {args : List KV} {v : KV} {rvs : List RuntimeValue} (he : evalExt f args k = some (v, k'))
    (h : MR n₀ d₀ B k m) (hv : VRs args rvs) :
    ∃ m' rv, interpretSym M (sym f) rvs.toArray m = .ok (m', #[rv]) ∧ VR v rv ∧ MR n₀ d₀ B k' m' ∧
      m'.depth = m.depth := by
  unfold evalExt at he
  split at he
  · rename_i hf; subst hf
    split at he
    · rename_i s
      obtain ⟨_, _, rfl, ⟨hs, rfl⟩, hv1⟩ := hv.cons
      obtain rfl := hv1.nil
      · split at he
        · rename_i k1 a ha
          cases he
          obtain ⟨h1, m', h2, h3, h4⟩ := h.alloc ha hs
          exact ⟨m', _, (hM.alloc _ _).trans h2, ⟨h1, rfl⟩, h3, h4⟩
        · cases he
    · cases he
  · split at he
    · rename_i hf; subst hf
      split at he
      · rename_i a
        obtain ⟨_, _, rfl, ⟨hs, rfl⟩, hv1⟩ := hv.cons
        obtain rfl := hv1.nil
        · split at he
          · rename_i k1 ha
            cases he
            obtain ⟨m', h2, h3, h4⟩ := h.free ha
            exact ⟨m', _, (hM.free _ _).trans h2, ⟨hs, rfl⟩, h3, h4⟩
          · cases he
      · cases he
    · split at he
      · rename_i hf; subst hf; exact evalLin_sound (linOk_add hK.runs.add hK.add) he h hv
      · split at he
        · rename_i hf; subst hf; exact evalLin_sound (linOk_sub hK.runs.sub hK.sub) he h hv
        · split at he
          · rename_i hf; subst hf; exact evalMul_sound hK.runs.mul hK.mul he h hv
          · split at he
            · rename_i hf; subst hf; exact evalShift_sound hK.runs.shift hK.shift he h hv
            · cases he

end PureVeir.Proof.RcEval
