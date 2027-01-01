module

public import PureVeir.Proof.RcNumAlloc.EvalMem
public import PureVeir.Proof.RcNumAlloc.Link
public import PureVeir.Proof.Arena.StartMod
public import PureVeir.Proof.Arena.BorArena
import all Veir.Interpreter.Memory

/-!
# A run of the evaluator is a run of the module with both allocators

`evalCallS_sound`: if the evaluator returns, VeIR's interpreter returns the same value and the memory that the
evaluator describes (the proof of `evalCall_sound`, on the three memories).

`num_returns`: **the run theorem without a second alternative and without a bound on the products**: if the evaluator
ends in a state that `endS` accepts, VeIR's run from every start memory of the arena returns the number, every block
of the arena is on a free list, and every block of the second allocator is freed.
-/

@[expose] public section

namespace PureVeir.Proof.NumAlloc

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Mpn PureVeir.Proof.RcLink
open PureVeir.Proof.RcEval
open PureVeir.Proof.Arena (ArHandlers ArStart ArFreed freeSlot stLen Tiles)
open PureVeir.Proof.RcMain.Live.Bor (RunArena)

/-- The calls of the evaluator are calls of the oracle `c`, for the callees with result types that `ty` allows. -/
def CallOkS (p : Par) (ty : ByteArray → Option MTy) (call : KCallS) (c : CallOracle) : Prop :=
  ∀ {f : String} {args : List KV} {v : KV} {k k' : KS} {t : MTy} {rvs : List RuntimeValue} {m : MemoryState},
    call f args k = some (v, k') → v.hasTy t = true → (∀ u, ty (sym f) = some u → u = t) → VRs args rvs →
    RR p k m → p.d₀ ≤ m.depth →
    ∃ m' rv, c (sym f) rvs.toArray m = .ok (m', #[rv]) ∧ VR v rv ∧ RR p k' m' ∧ m'.depth = m.depth

variable {p : Par} {k k' : KS} {m m' : MemoryState} {T : MTy → TypeAttr} {ty : ByteArray → Option MTy}
  {call : KCallS} {oc : CallOracle}

theorem evalOpS_sound (hT : TOK T) (hc : CallOkS p ty call oc) {α : Type} {o : MOp} {e : RcEval.Env}
    {c : RcEval.Env → KS → Option α} {x : α} (ho : opTy ty o = true) (h : evalOpS call o e k c = some x)
    {regs : Regs} (hr : ER e regs) (hm : RR p k m) (hd : p.d₀ ≤ m.depth) :
    ∃ e' k' regs' m', c e' k' = some x ∧ execOp T oc o (regs, m) = .ok (regs', m') ∧ ER e' regs' ∧
      RR p k' m' ∧ m'.depth = m.depth := by
  unfold evalOpS at h
  split at h
  · -- const
    rename_i r w v
    rw [put_eq] at h
    exact ⟨_, _, _, _, h, rfl, hr.set r ⟨BitVec.isLt _, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩, hm, rfl⟩
  · -- binop
    rename_i r op w a b
    split at h
    · rename_i w1 x1 w2 y1 ha hb
      split at h
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := hw
        split at h
        · rename_i z hz
          rw [put_eq] at h
          obtain ⟨h1, h2⟩ := hr.int ha
          obtain ⟨h3, h4⟩ := hr.int hb
          obtain ⟨h5, h6⟩ := evalBin_sound h1 h3 hz
          exact ⟨_, _, _, _, h, by simp only [execOp, Regs.int_of h2, Regs.int_of h4, h6], hr.set r ⟨h5, rfl⟩,
            hm, rfl⟩
        · cases h
      · cases h
    · cases h
  · -- icmp
    rename_i r pred w a b
    split at h
    · rename_i w1 x1 w2 y1 ha hb
      split at h
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := hw
        obtain ⟨h1, h2⟩ := hr.int ha
        obtain ⟨h3, h4⟩ := hr.int hb
        split at h
        · rename_i hz
          obtain ⟨pr, h5, h6⟩ := evalCmp_sound h1 h3 hz
          exact ⟨_, _, _, _, h, by simp only [execOp, Regs.int_of h2, Regs.int_of h4, h5, h6]; rfl,
            hr.set r (v := .i 1 1) ⟨by decide, rfl⟩, hm, rfl⟩
        · rename_i hz
          obtain ⟨pr, h5, h6⟩ := evalCmp_sound h1 h3 hz
          exact ⟨_, _, _, _, h, by simp only [execOp, Regs.int_of h2, Regs.int_of h4, h5, h6]; rfl,
            hr.set r (v := .i 1 0) ⟨by decide, rfl⟩, hm, rfl⟩
        · cases h
      · cases h
    · cases h
  · -- cast
    rename_i r op src dst a
    split at h
    · rename_i v hv
      split at h
      · rename_i z hz
        rw [put_eq] at h
        obtain ⟨rv, h1, h2⟩ := hr _ _ hv
        obtain ⟨rz, h3, h4⟩ := evalCast_sound m h2 hz
        exact ⟨_, _, _, _, h, by simp only [execOp, h1, h3], hr.set r h4, hm, rfl⟩
      · cases h
    · cases h
  · -- gep
    rename_i r b off
    split at h
    · rename_i a ha
      rw [put_eq] at h
      obtain ⟨h1, h2⟩ := hr.ptr ha
      obtain ⟨h3, h4⟩ := addOff_sound h1 off
      exact ⟨_, _, _, _, h, by simp only [execOp, h2, h4], hr.set r ⟨h3, rfl⟩, hm, rfl⟩
    · cases h
  · -- gepDyn
    rename_i r b i
    split at h
    · rename_i a n ha hi
      rw [put_eq] at h
      obtain ⟨h1, h2⟩ := hr.ptr ha
      obtain ⟨h3, h4⟩ := hr.int hi
      have he : ptrAt (a + n) = ptrAt ((a + n) % 2 ^ 64) := by
        unfold ptrAt; congr 1; apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_mod]
      exact ⟨_, _, _, _, h, by simp only [execOp, h2, h4, gepDyn_ptr, he], hr.set r ⟨Nat.mod_lt _ (by decide), rfl⟩,
        hm, rfl⟩
    · cases h
  · -- load of an integer
    rename_i r w a
    split at h
    · rename_i a s ha hs
      split at h
      · rename_i n hn
        rw [put_eq] at h
        obtain ⟨h1, h2⟩ := hr.ptr ha
        obtain ⟨h3, h4⟩ := hm.loadInt hT hs hn
        exact ⟨_, _, _, _, h, by simp only [execOp, h2, h4]; rfl, hr.set r ⟨h3, rfl⟩, hm, rfl⟩
      · cases h
    · cases h
  · -- load of a pointer
    rename_i r a
    split at h
    · rename_i a ha
      split at h
      · rename_i n hn
        rw [put_eq] at h
        obtain ⟨h1, h2⟩ := hr.ptr ha
        obtain ⟨h3, h4⟩ := hm.loadPtr hT hn
        exact ⟨_, _, _, _, h, by simp only [execOp, h2, h4]; rfl, hr.set r ⟨h3, rfl⟩, hm, rfl⟩
      · cases h
    · cases h
  · -- store
    rename_i v _ a
    split at h
    · rename_i w n a hv ha
      split at h
      · rename_i s hs
        split at h
        · rename_i k1 hk
          obtain ⟨h1, h2⟩ := hr.int hv
          obtain ⟨h3, h4⟩ := hr.ptr ha
          obtain ⟨m', h5, h6, h7⟩ := hm.storeInt hs hk h1 h3
          exact ⟨_, _, _, _, h, by simp only [execOp, h2, h4, h5]; rfl, hr, h6, h7⟩
        · cases h
      · cases h
    · rename_i n a hv ha
      split at h
      · rename_i k1 hk
        obtain ⟨h1, h2⟩ := hr.ptr hv
        obtain ⟨h3, h4⟩ := hr.ptr ha
        obtain ⟨m', h5, h6, h7⟩ := hm.storePtr hk h1 h3
        exact ⟨_, _, _, _, h, by simp only [execOp, h2, h4, h5]; rfl, hr, h6, h7⟩
      · cases h
    · cases h
  · -- call
    rename_i r t f args
    split at h
    · rename_i vs hvs
      split at h
      · rename_i v k1 hf
        split at h
        · rename_i ht
          rw [put_eq] at h
          obtain ⟨rvs, h1, h2⟩ := getAll_sound hr hvs
          obtain ⟨m', rv, h3, h4, h5, h6⟩ := hc hf ht (fun u hu => by
            simp only [opTy, hu, decide_eq_true_eq] at ho; exact ho) h2 hm hd
          exact ⟨_, _, _, _, h, by simp only [execOp, h1, h3]; rfl, hr.set r h4, h5, h6⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem evalOpsS_sound (hT : TOK T) (hc : CallOkS p ty call oc) {α : Type} {c : RcEval.Env → KS → Option α} {x : α} :
    ∀ {os : List MOp} {e : RcEval.Env} {k : KS} {regs : Regs} {m : MemoryState}, os.all (opTy ty) = true →
      evalOpsS call os e k c = some x → ER e regs → RR p k m → p.d₀ ≤ m.depth →
      ∃ e' k' regs' m', c e' k' = some x ∧ execOps T oc os (regs, m) = .ok (regs', m') ∧ ER e' regs' ∧
        RR p k' m' ∧ m'.depth = m.depth
  | [], e, k, regs, m, _, h, hr, hm, _ => ⟨e, k, regs, m, h, rfl, hr, hm, rfl⟩
  | o :: os, e, k, regs, m, ho, h, hr, hm, hd => by
    simp only [List.all_cons, Bool.and_eq_true] at ho
    simp only [evalOpsS] at h
    obtain ⟨e1, k1, r1, m1, h1, h2, h3, h4, h5⟩ := evalOpS_sound hT hc ho.1 h hr hm hd
    obtain ⟨e2, k2, r2, m2, g1, g2, g3, g4, g5⟩ := evalOpsS_sound hT hc ho.2 h1 h3 h4 (by rw [h5]; exact hd)
    exact ⟨e2, k2, r2, m2, g1, by rw [execOps_cons, h2]; exact g2, g3, g4, g5.trans h5⟩

theorem evalFromS_sound (hT : TOK T) (hc : CallOkS p ty call oc) {bs : List MBlock}
    (hbs : (bs.all fun b => b.ops.toList.all (opTy ty)) = true) :
    ∀ {n : Nat} {ops : List MOp} {t : MTerm} {e : RcEval.Env} {k k' : KS} {v : KV} {regs : Regs} {m : MemoryState},
      ops.all (opTy ty) = true → evalFromS call bs n ops t e k = some (v, k') → ER e regs → RR p k m →
      p.d₀ ≤ m.depth → ∃ rv m', runFrom T oc bs n ops t regs m = .ok (rv, m') ∧ VR v rv ∧ RR p k' m' ∧
        m'.depth = m.depth
  | 0, _, _, _, _, _, _, _, _, _, h, _, _, _ => by cases h
  | n + 1, ops, t, e, k, k', v, regs, m, ho, h, hr, hm, hd => by
    simp only [evalFromS] at h
    obtain ⟨e1, k1, r1, m1, h1, h2, h3, h4, h5⟩ := evalOpsS_sound hT hc ho h hr hm hd
    -- a jump
    have jump : ∀ {l : String} {args : List MArg},
        (match jumpTo bs e1 l args with
          | some (b, e) => evalFromS call bs n b.ops.toList b.term e k1
          | none => none) = some (v, k') →
        ∃ rv m', (match blockOf bs l, args.mapM (fun a => r1 a.1) with
          | some b, some vs =>
            match bindInto r1 b.args vs with
            | some regs' => runFrom T oc bs n b.ops.toList b.term regs' m1
            | none => .fail none
          | _, _ => .fail none) = .ok (rv, m') ∧ VR v rv ∧ RR p k' m' ∧ m'.depth = m.depth := by
      intro l args hj
      split at hj
      · rename_i b e2 hjt
        unfold jumpTo at hjt
        split at hjt
        · rename_i b' vs hb hvs
          split at hjt
          · rename_i e3 hbd
            cases hjt
            obtain ⟨rvs, g1, g2⟩ := getAll_sound h3 hvs
            obtain ⟨r2, g3, g4⟩ := bindK_sound h3 hbd g2
            obtain ⟨rv, m2, g5, g6, g7, g8⟩ := evalFromS_sound hT hc hbs
              (List.all_eq_true.mp hbs b (List.mem_of_find?_eq_some hb)) hj g4 h4 (by rw [h5]; exact hd)
            exact ⟨rv, m2, by rw [hb, g1]; simp only [g3]; exact g5, g6, g7, g8.trans h5⟩
          · cases hjt
        · cases hjt
      · cases hj
    simp only [runFrom, h2, Interp.bind_ok]
    cases t with
    | ret a =>
      simp only [nextOf] at h1
      cases hv : e1.get a.1 with
      | none => rw [hv] at h1; cases h1
      | some u =>
        rw [hv] at h1; cases h1
        obtain ⟨rv, g1, g2⟩ := h3 _ _ hv
        exact ⟨rv, m1, by simp only [g1], g2, h4, h5⟩
    | br l args => exact jump h1
    | condBr c l1 a1 l2 a2 =>
      simp only [nextOf] at h1
      split at h1 <;> rename_i hn
      · split at hn
        · split at hn <;> cases hn
        · cases hn
      · rename_i l args
        split at hn
        · rename_i b hb
          obtain ⟨g1, g2⟩ := h3.int hb
          have hb2 : (BitVec.ofNat 1 b = 1#1) ↔ b = 1 := by
            rw [← BitVec.toNat_inj, ofNat_toNat_lt g1]; rfl
          simp only [g2]
          split at hn
          · rename_i hb1
            cases hn
            simp only [show (BitVec.ofNat 1 b = 1) from hb2.mpr hb1, ite_true]
            exact jump h1
          · rename_i hb1
            cases hn
            simp only [show ¬ (BitVec.ofNat 1 b = 1) from fun h => hb1 (hb2.mp h), ite_false]
            exact jump h1
        · cases hn
      · cases h1
    | switch a tt d cases' =>
      cases tt with
      | ptr => cases h1
      | i w =>
        simp only [nextOf] at h1
        split at h1 <;> rename_i hn
        · split at hn
          · split at hn <;> cases hn
          · cases hn
        · rename_i l args
          split at hn
          · rename_i w' b hb
            split at hn
            · rename_i hw; subst hw
              cases hn
              obtain ⟨g1, g2⟩ := h3.int hb
              have hp : (fun c : Nat × String => BitVec.ofNat w' c.1 == BitVec.ofNat w' b) =
                  fun c => Nat.beq (c.1 % 2 ^ w') b := by
                funext c
                rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq, ← BitVec.toNat_inj, ofNat_toNat_lt g1, BitVec.toNat_ofNat]
              simp only [Regs.int_of g2, hp]
              exact jump h1
            · cases hn
          · cases hn
        · cases h1
    | unreachable => cases h1

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}

theorem evalFnS_sound (hT : TOK T) {fn : MFunc} (hl : FuncLinkMask M T ty fn) (hf : fnTy ty fn = true)
    (hc : CallOkS p ty call (maskOracle M T ty)) {F : Nat} {args : List KV} {v : KV} {rvs : List RuntimeValue}
    (h : evalFnS call F fn args k = some (v, k')) (hv : VRs args rvs) (hm : RR p k m) (hd : p.d₀ ≤ m.depth) :
    ∃ m' rv, interpretSym M (sym fn.name) rvs.toArray m = .ok (m', #[rv]) ∧ VR v rv ∧ RR p k' m' ∧
      m'.depth = m.depth := by
  unfold evalFnS at h
  split at h
  · rename_i b more hbs
    split at h
    · rename_i hty
      split at h
      · rename_i e he
        split at h
        · rename_i v1 k1 hrun
          split at h
          · cases h
            obtain ⟨regs, h1, h2⟩ := bindK_sound (ER.nil fun _ => none) he hv
            obtain ⟨rv, m1, h3, h4, h5, h6⟩ := evalFromS_sound hT hc hf
              (List.all_eq_true.mp hf b (by rw [hbs]; exact List.mem_cons_self)) hrun h2 (hm.depth (m.depth + 1))
              (Nat.le_succ_of_le hd)
            obtain ⟨g1, g2⟩ := argsTy_fit hT hty hv
            refine ⟨m1.popFrame m.depth, rv, hl _ m F _ ⟨by simpa using g1, fun j hj1 hj2 => by
              simpa using g2 j (by simpa using hj1) hj2⟩ ?_, h4, h5.popFrame hd, rfl⟩
            unfold runFuncCFG
            rw [hbs]
            simp only [bindArgs_eq_bindInto, h1]
            rw [← hbs, h3]; rfl
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- **If the evaluator returns, VeIR's interpreter returns the same.** -/
theorem evalCallS_sound (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M) (hK : EvalKernels M p.B)
    {P : List MFunc} (hP : RcEval.Linked M T P) {F : Nat} : ∀ {n : Nat} {f : String} {args : List KV} {k k' : KS}
      {v : KV} {rvs : List RuntimeValue} {m : MemoryState}, evalCallS P F n f args k = some (v, k') → VRs args rvs →
      RR p k m → p.d₀ ≤ m.depth →
      ∃ m' rv, interpretSym M (sym f) rvs.toArray m = .ok (m', #[rv]) ∧ VR v rv ∧ RR p k' m' ∧ m'.depth = m.depth
  | 0, _, _, _, _, _, _, _, h, _, _, _ => by cases h
  | n + 1, f, args, k, k', v, rvs, m, h, hv, hm, hd => by
    simp only [evalCallS] at h
    split at h
    · rename_i fn hfn
      have hname : fn.name = f := by simpa using List.find?_some hfn
      obtain ⟨ty, hl, hf⟩ := hP fn (List.mem_of_find?_eq_some hfn)
      rw [← hname]
      refine evalFnS_sound hT hl hf ?_ h hv hm hd
      intro g as u k1 k2 t rs m1 h1 h2 h3 h4 h5 h6
      obtain ⟨m2, rv, g1, g2, g3, g4⟩ := evalCallS_sound hT hM hN hK hP h1 h4 h5 h6
      refine ⟨m2, rv, RcLink.mask_ok g1 fun t' ht' x hx => ?_, g2, g3, g4⟩
      obtain rfl := h3 t' ht'
      obtain rfl : x = rv := by simpa using hx
      exact g2.conforms hT h2
    · exact evalExtS_sound hT hM hN hK h hm hv

/-! ## The start -/

theorem dig_ofDigits {x y : Nat} (hx : x < 2 ^ 65) (hy : y < 2 ^ 65) : ∀ c i, dig (startS.ofDigits x y c) i =
    if i = 0 then x else if i = 1 then y else if i < c + 2 then 1 else 0
  | 0, i => by
    simp only [startS.ofDigits]
    rw [dig_setDig _ _ _ _ hy, dig_setDig _ _ _ _ hx, dig_zero]
    by_cases h0 : i = 0
    · subst h0; simp
    · by_cases h1 : i = 1
      · subst h1; simp
      · rw [ite_eq_right h1, ite_eq_right h0, ite_eq_right h0, ite_eq_right h1, ite_eq_right (by omega)]
  | c + 1, i => by
    simp only [startS.ofDigits]
    rw [force_eq, dig_setDig _ _ _ _ (by decide), dig_ofDigits hx hy c i]
    by_cases h0 : i = c + 2
    · subst h0
      rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right h0]
      by_cases h1 : i < c + 2
      · rw [ite_eq_left h1, ite_eq_left (show i < c + 1 + 2 by omega)]
      · rw [ite_eq_right h1, ite_eq_right (show ¬ i < c + 1 + 2 by omega)]

theorem word_bytes {a w : Nat} (h : WordAt m a w) : w < 2 ^ 64 ∧ ∀ j, j < 8 → bytesOf m (a + j) = byteOf w j := by
  refine ⟨h.1, fun j hj => ?_⟩
  have := h.2.2 j (by simpa using hj)
  rw [leBytes_getElem] at this
  exact this

theorem reg_of_heapHolds {a n base len : Nat} (h : HeapHolds m a n) (h1 : a ≤ base) (h2 : base + len ≤ a + n)
    (h0 : base ≠ 0) {M nx lm : Nat} (hb : BR base M (win base len (bytesOf m))) :
    Reg m.objects.size base len ⟨base, nx, lm, M, [(base, len)]⟩ m := by
  obtain ⟨o, ho, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ho
  exact ⟨rfl, rfl, ⟨i, hi, _, Array.getElem?_eq_getElem hi, h3, h4, by omega, by omega, h7⟩, h0, hb⟩

/-- **The relation at the start.** -/
theorem rr_start {lo len hi c base lim : Nat} (hst : ArStart lo hi m) (hlen : lo + len ≤ hi)
    (hhi : hi ≤ allocState) (hc : c ≤ allocClasses) (hb : m.nextBase = base) (h1 : lim ≤ 2 ^ 64)
    (h2 : lim ≤ m.heapLimit) :
    RR ⟨m.objects.size, m.depth, lim, lo, len, 16 + 8 * c, base, m⟩ (startS lo len hi c base lim) m := by
  have hA : allocState = 2 ^ 45 := by decide
  have hL : stLen = 65552 := by decide
  have hcl : allocClasses = 8192 := rfl
  have hnb := hst.nb
  have hst2 : allocState + stLen < m.nextBase := by
    obtain ⟨o, ho, -, -, h5, h6, -⟩ := hst.state
    have := nextBase_gt ho
    omega
  refine ⟨mr_start hst.inv hb h1 h2 (RcMain.Live.Bor.ArStart.nla hst), rfl,
    reg_of_heapHolds hst.arena (Nat.le_refl _) (by dsimp only; omega) (by have := hst.lo0; omega) (br_zero _ _),
    reg_of_heapHolds hst.state (Nat.le_refl _) (by dsimp only; omega) (by omega) ?_, ⟨by dsimp only; omega,
      by dsimp only; omega,
      by dsimp only; omega⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  intro i v hv
  have key : ∀ {w : Nat}, i < c + 2 → WordAt m (allocState + 8 * i) w → v = w → v < 2 ^ 64 ∧
      allocState + 8 * i + 8 ≤ 2 ^ 64 ∧ ∀ j, j < 8 →
        win allocState (16 + 8 * c) (bytesOf m) (allocState + 8 * i + j) = byteOf v j := by
    rintro w hi hw rfl
    obtain ⟨h3, h4⟩ := word_bytes hw
    exact ⟨h3, by omega, fun j hj => by rw [win_in (by omega) (by omega)]; exact h4 j hj⟩
  have hlo := hst.ptr.1
  have hh := hst.lim.1
  rw [dig_ofDigits (by omega) (by omega)] at hv
  split at hv
  · rename_i h0; subst h0
    exact key (by omega) hst.ptr (by omega)
  · split at hv
    · rename_i h0; subst h0
      exact key (by omega) hst.lim (by omega)
    · split at hv
      · rename_i h0 h3 h4
        have := hst.slots (i - 2) (by omega)
        rw [show freeSlot (i - 2) = allocState + 8 * i by unfold freeSlot; omega] at this
        exact key h4 this (by omega)
      · cases hv

/-! ## The end -/

theorem linkedS_sound (h : RR p k m) : ∀ {l : List (Nat × Nat)} {a : Nat}, linkedS k a l = true → Arena.Linked m a l
  | [], a, h' => Nat.eq_of_beq_eq_true h'
  | (x, _) :: l, a, h' => by
    simp only [linkedS, Bool.and_eq_true] at h'
    obtain ⟨h1, h2⟩ := h'
    refine ⟨Nat.eq_of_beq_eq_true h1, ?_⟩
    split at h2
    · rename_i y hy
      exact ⟨y, (h.ar.load hy).1, linkedS_sound h h2⟩
    · cases h2

theorem tilesS_sound : ∀ {B : List (Nat × Nat)} {a q : Nat}, tilesS a B q = true → Tiles a B q
  | [], _, _, h => Nat.eq_of_beq_eq_true h
  | (b, e) :: B, a, q, h => by
    simp only [tilesS, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain rfl := Nat.eq_of_beq_eq_true h1
    exact ⟨rfl, h2, Nat.eq_of_beq_eq_true h3, tilesS_sound h4⟩

/-- **The check of the end gives the conclusion of the program theorem.** -/
theorem endS_sound {c lo hi q r : Nat} {A : List (Nat × Nat)} {N : List (Nat × Nat × Nat)} (h : RR p k m)
    (hst : ArStart lo hi p.m₀) (hn : p.n₀ = p.m₀.objects.size) (hw : p.w = 16 + 8 * c)
    (hhi : p.lo + p.len ≤ allocState) (hlast : allocState + stLen ≤ p.nb) {v : KV} {rv : RuntimeValue} (hv : VR v rv)
    (hc : c ≤ allocClasses) (he : endS c lo hi q A N r (some (v, k)) = true) : RunArena lo hi r (m, #[rv]) ∧ NumFreed p.m₀ m := by
  have hA : allocState = 2 ^ 45 := by decide
  unfold endS at he
  split at he
  · rename_i a k1 hx
    cases hx
    obtain ⟨-, rfl⟩ := hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, List.all_eq_true] at he
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, e9⟩ := he
    obtain rfl := Nat.eq_of_beq_eq_true e2
    refine ⟨⟨e1, rfl, q, A, N, e5, (h.st.load e4).1, tilesS_sound e6, List.isPerm_iff.mp e7, fun x hx => ?_,
      fun i hi => ?_⟩, fun j o hj hjn => ⟨fun o₀ ho₀ => ?_, fun hf => ?_⟩⟩
    · obtain ⟨⟨h1, h2⟩, h3⟩ := e8 x hx
      exact ⟨h1, h2, by omega⟩
    · by_cases hic : i < c
      · have := e9 i (List.mem_range.mpr hic)
        split at this
        · rename_i y hy
          exact ⟨y, (h.st.load hy).1, linkedS_sound h this⟩
        · cases this
      · have hfil : (N.filter fun x => decide (x.1 = i)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          have := (e8 x hx).2
          simp only [decide_eq_true_eq]; omega
        refine ⟨0, ?_, by rw [hfil]; rfl⟩
        have h0 := hst.slots i hi
        have hsz : stLen = 65552 := by decide
        have hcl : allocClasses = 8192 := rfl
        have hfs : freeSlot i = allocState + 16 + 8 * i := rfl
        refine ⟨h0.1, ?_, fun j hj => ?_⟩
        · obtain ⟨o, ho, h1, h2, h3, h4, h5⟩ := h0.2.1
          obtain ⟨u, hu, rfl⟩ := Array.getElem_of_mem ho
          exact ⟨_, Array.mem_of_getElem? ((h.objs u (by rw [hn]; exact hu)).trans (Array.getElem?_eq_getElem hu)),
            h1, h2, h3, h4, h5⟩
        · have hj' : j < 8 := by simpa using hj
          rw [← h0.2.2 j hj]
          exact h.rest (freeSlot i + j) (by omega) (.inr (by omega)) (.inr (by omega))
    · obtain ⟨u, hu, rfl⟩ := Array.getElem_of_mem ho₀
      exact h.num.sep u j _ o (by omega) (by omega)
        ((h.objs u (by rw [hn]; exact hu)).trans (Array.getElem?_eq_getElem hu)) hj
    · cases hl : o.live with
      | false => rfl
      | true =>
        have := h.num.mem_live (by omega) hj hl
        rw [List.isEmpty_iff.mp e3] at this; cases this
  · cases he

/-! ## The run theorem -/

/-- **The run theorem of a module with both allocators, by the evaluator.** `P`: the functions of the program;
    their shapes and those of the number runtime are checked in the parsed module. If the evaluator, started with
    `len` bytes of the arena, the first `c` classes and the second allocator from `base` to `lim`, ends as `endS`
    asks, then VeIR's run from every start memory with the arena `[lo, hi)` and `nextBase = base` returns the box
    of `r`, every block of the used region of the arena is on a free list, and every block of the second allocator
    is freed. There is no second alternative, and the products are not bounded. -/
theorem num_returns (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    {P : List MFunc} (hP : P.all (shapedB M T (tabS P)) = true) (hty : tyS P = true) {f : String}
    {F l c lo len hi base lim q r : Nat} {A : List (Nat × Nat)} {N : List (Nat × Nat × Nat)} (hK : EvalKernels M lim)
    (he : endS c lo hi q A N r (evalCallS (P ++ ownFns) F l f [] (startS lo len hi c base lim)) = true)
    (hst : ArStart lo hi m) (hlen : lo + len ≤ hi) (hhi : hi ≤ allocState) (hc : c ≤ allocClasses)
    (hb : m.nextBase = base) (h1 : lim ≤ 2 ^ 64) (h2 : lim ≤ m.heapLimit) :
    ∃ r', interpretSym M (sym f) #[] m = .ok r' ∧ RunArena lo hi r r' ∧ NumFreed m r'.1 := by
  simp only [tyS, Bool.and_eq_true, List.all_eq_true] at hty
  have hL : RcEval.Linked M T (P ++ ownFns) := by
    intro fn hfn
    rcases List.mem_append.mp hfn with h | h
    · exact ⟨_, funcLinkMask_of_shaped (shapedB_sound (List.all_eq_true.mp hP fn h)), hty.1 fn h⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
      exact ⟨ownTy, funcLinkMask_of_shaped (funcShapedA_sound' (ownFns_noInd g hg) (List.all_eq_true.mp hR _ h)),
        hty.2 _ h⟩
  cases hx : evalCallS (P ++ ownFns) F l f [] (startS lo len hi c base lim) with
  | none => rw [hx] at he; cases he
  | some x =>
    obtain ⟨v, k⟩ := x
    rw [hx] at he
    have hlast : allocState + stLen ≤ base := by
      obtain ⟨o, ho, -, -, h5, h6, -⟩ := hst.state
      have := nextBase_gt ho
      omega
    obtain ⟨m', rv, h3, h4, h5, -⟩ := evalCallS_sound (rvs := []) hT hM hN hK hL hx trivial
      (rr_start hst hlen hhi hc hb h1 h2) (Nat.le_refl _)
    exact ⟨_, h3, endS_sound (c := c) h5 hst rfl rfl (by dsimp only; omega) hlast h4 hc he⟩

end PureVeir.Proof.NumAlloc
