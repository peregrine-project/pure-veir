module

public import PureVeir.Proof.RcEval.Ops
import all Veir.Interpreter.Memory

/-!
# A run of the evaluator is a run of the interpreter

`Linked M T P`: every function of the table `P` is linked to the module `M` (`FuncLinkMask`, which the computed shapes
give), at result types that agree with those of its calls. `evalCall_sound`: **if the evaluator returns, VeIR's
interpreter returns the same value and the memory that the evaluator describes.** The induction is on the level of
calls; the model with a knot of oracles is not used.
-/

@[expose] public section

namespace PureVeir.Proof.RcEval

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.Mpn PureVeir.Proof.RcLink

/-- The registers `regs` have the values of `e`. -/
def ER (e : Env) (regs : Regs) : Prop := ∀ s v, e.get s = some v → ∃ rv, regs s = some rv ∧ VR v rv

theorem ER.nil (regs : Regs) : ER [] regs := fun _ _ h => by cases h

theorem ER.set {e : Env} {regs : Regs} (h : ER e regs) (r : String) {v : KV} {rv : RuntimeValue} (hv : VR v rv) :
    ER ((r, v) :: e) (regs.set r rv) := by
  intro s u hs
  simp only [Env.get] at hs
  split at hs
  · rename_i hc; subst hc; cases hs; exact ⟨rv, Regs.set_same _ _ _, hv⟩
  · rename_i hc
    obtain ⟨ru, h1, h2⟩ := h s u hs
    exact ⟨ru, by rw [Regs.set_other _ _ hc]; exact h1, h2⟩

theorem put_eq {α : Type} (e : Env) (r : String) (v : KV) (c : Env → α) : e.put r v c = c ((r, v) :: e) := by
  cases v <;> simp only [Env.put, force_eq]

theorem ER.int {e : Env} {regs : Regs} (h : ER e regs) {a : String} {w n : Nat} (ha : e.get a = some (.i w n)) :
    n < 2 ^ w ∧ regs a = some (.int w (iv w n)) := by
  obtain ⟨rv, h1, h2, rfl⟩ := h a _ ha; exact ⟨h2, h1⟩

theorem ER.ptr {e : Env} {regs : Regs} (h : ER e regs) {a : String} {n : Nat} (ha : e.get a = some (.p n)) :
    n < 2 ^ 64 ∧ regs a = some (.addr (.val (ptrAt n))) := by
  obtain ⟨rv, h1, h2, rfl⟩ := h a _ ha; exact ⟨h2, h1⟩

theorem getAll_sound {e : Env} {regs : Regs} (h : ER e regs) : ∀ {as : List MArg} {vs : List KV},
    getAll e as = some vs → ∃ rvs, as.mapM (fun a => regs a.1) = some rvs ∧ VRs vs rvs
  | [], vs, hg => by cases hg; exact ⟨[], rfl, trivial⟩
  | a :: as, vs, hg => by
    simp only [getAll] at hg
    split at hg
    · rename_i v hv
      split at hg
      · rename_i vs' hvs
        cases hg
        obtain ⟨rv, h1, h2⟩ := h _ _ hv
        obtain ⟨rvs, h3, h4⟩ := getAll_sound h hvs
        exact ⟨rv :: rvs, by rw [List.mapM_cons, h1, h3]; rfl, h2, h4⟩
      · cases hg
    · cases hg

theorem bindK_sound {e : Env} {regs : Regs} (h : ER e regs) : ∀ {ps : List MArg} {vs : List KV}
    {rvs : List RuntimeValue} {e' : Env}, bindK e ps vs = some e' → VRs vs rvs →
    ∃ regs', bindInto regs ps rvs = some regs' ∧ ER e' regs'
  | [], [], rvs, e', hb, hv => by
    cases hb; obtain rfl := hv.nil; exact ⟨regs, rfl, h⟩
  | p :: ps, v :: vs, rvs, e', hb, hv => by
    obtain ⟨rv, rs, rfl, h1, h2⟩ := hv.cons
    simp only [bindK] at hb
    split at hb
    · rename_i e1 he1
      cases hb
      obtain ⟨regs1, h3, h4⟩ := bindK_sound h he1 h2
      exact ⟨_, by simp only [bindInto, h3, Option.map_some], h4.set p.1 h1⟩
    · cases hb
  | [], _ :: _, _, _, hb, _ => by cases hb
  | _ :: _, [], _, _, hb, _ => by cases hb

/-! ## One operation -/

/-- The calls of the evaluator are calls of the oracle `c`, for the callees with result types that `ty` allows. -/
def CallOk (n₀ d₀ B : Nat) (ty : ByteArray → Option MTy) (call : KCall) (c : CallOracle) : Prop :=
  ∀ {f : String} {args : List KV} {v : KV} {k k' : KM} {t : MTy} {rvs : List RuntimeValue} {m : MemoryState},
    call f args k = some (v, k') → v.hasTy t = true → (∀ u, ty (sym f) = some u → u = t) → VRs args rvs →
    MR n₀ d₀ B k m → d₀ ≤ m.depth →
    ∃ m' rv, c (sym f) rvs.toArray m = .ok (m', #[rv]) ∧ VR v rv ∧ MR n₀ d₀ B k' m' ∧ m'.depth = m.depth

/-- The result type of a call is that of `ty`. -/
def opTy (ty : ByteArray → Option MTy) : MOp → Bool
  | .call _ t f _ => match ty (sym f) with
    | some u => decide (u = t)
    | none => true
  | _ => true

variable {n₀ d₀ B : Nat} {k k' : KM} {m m' : MemoryState} {T : MTy → TypeAttr} {ty : ByteArray → Option MTy}
  {call : KCall} {oc : CallOracle}

theorem evalOp_sound (hT : TOK T) (hc : CallOk n₀ d₀ B ty call oc) {α : Type} {o : MOp} {e : Env}
    {c : Env → KM → Option α} {x : α} (ho : opTy ty o = true) (h : evalOp call o e k c = some x) {regs : Regs}
    (hr : ER e regs) (hm : MR n₀ d₀ B k m) (hd : d₀ ≤ m.depth) :
    ∃ e' k' regs' m', c e' k' = some x ∧ execOp T oc o (regs, m) = .ok (regs', m') ∧ ER e' regs' ∧
      MR n₀ d₀ B k' m' ∧ m'.depth = m.depth := by
  unfold evalOp at h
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
    rename_i r w p
    split at h
    · rename_i a s ha hs
      split at h
      · rename_i n hn
        rw [put_eq] at h
        obtain ⟨h1, h2⟩ := hr.ptr ha
        obtain ⟨h3, h4⟩ := load_int hT hm hs hn
        exact ⟨_, _, _, _, h, by simp only [execOp, h2, h4]; rfl, hr.set r ⟨h3, rfl⟩, hm, rfl⟩
      · cases h
    · cases h
  · -- load of a pointer
    rename_i r p
    split at h
    · rename_i a ha
      split at h
      · rename_i n hn
        rw [put_eq] at h
        obtain ⟨h1, h2⟩ := hr.ptr ha
        obtain ⟨h3, h4⟩ := load_ptr hT hm hn
        exact ⟨_, _, _, _, h, by simp only [execOp, h2, h4]; rfl, hr.set r ⟨h3, rfl⟩, hm, rfl⟩
      · cases h
    · cases h
  · -- store
    rename_i v _ p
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

theorem evalOps_sound (hT : TOK T) (hc : CallOk n₀ d₀ B ty call oc) {α : Type} {c : Env → KM → Option α} {x : α} :
    ∀ {os : List MOp} {e : Env} {k : KM} {regs : Regs} {m : MemoryState}, os.all (opTy ty) = true →
      evalOps call os e k c = some x → ER e regs → MR n₀ d₀ B k m → d₀ ≤ m.depth →
      ∃ e' k' regs' m', c e' k' = some x ∧ execOps T oc os (regs, m) = .ok (regs', m') ∧ ER e' regs' ∧
        MR n₀ d₀ B k' m' ∧ m'.depth = m.depth
  | [], e, k, regs, m, _, h, hr, hm, _ => ⟨e, k, regs, m, h, rfl, hr, hm, rfl⟩
  | o :: os, e, k, regs, m, ho, h, hr, hm, hd => by
    simp only [List.all_cons, Bool.and_eq_true] at ho
    simp only [evalOps] at h
    obtain ⟨e1, k1, r1, m1, h1, h2, h3, h4, h5⟩ := evalOp_sound hT hc ho.1 h hr hm hd
    obtain ⟨e2, k2, r2, m2, g1, g2, g3, g4, g5⟩ := evalOps_sound hT hc ho.2 h1 h3 h4 (by rw [h5]; exact hd)
    exact ⟨e2, k2, r2, m2, g1, by rw [execOps_cons, h2]; exact g2, g3, g4, g5.trans h5⟩

/-! ## Blocks -/

/-- The result types of the calls of `fn` are those of `ty`. -/
def fnTy (ty : ByteArray → Option MTy) (fn : MFunc) : Bool := fn.blocks.all fun b => b.ops.toList.all (opTy ty)

theorem evalFrom_sound (hT : TOK T) (hc : CallOk n₀ d₀ B ty call oc) {bs : List MBlock}
    (hbs : (bs.all fun b => b.ops.toList.all (opTy ty)) = true) :
    ∀ {n : Nat} {ops : List MOp} {t : MTerm} {e : Env} {k k' : KM} {v : KV} {regs : Regs} {m : MemoryState},
      ops.all (opTy ty) = true → evalFrom call bs n ops t e k = some (v, k') → ER e regs → MR n₀ d₀ B k m →
      d₀ ≤ m.depth → ∃ rv m', runFrom T oc bs n ops t regs m = .ok (rv, m') ∧ VR v rv ∧ MR n₀ d₀ B k' m' ∧
        m'.depth = m.depth
  | 0, _, _, _, _, _, _, _, _, _, h, _, _, _ => by cases h
  | n + 1, ops, t, e, k, k', v, regs, m, ho, h, hr, hm, hd => by
    simp only [evalFrom] at h
    obtain ⟨e1, k1, r1, m1, h1, h2, h3, h4, h5⟩ := evalOps_sound hT hc ho h hr hm hd
    -- a jump
    have jump : ∀ {l : String} {args : List MArg},
        (match jumpTo bs e1 l args with
          | some (b, e) => evalFrom call bs n b.ops.toList b.term e k1
          | none => none) = some (v, k') →
        ∃ rv m', (match blockOf bs l, args.mapM (fun a => r1 a.1) with
          | some b, some vs =>
            match bindInto r1 b.args vs with
            | some regs' => runFrom T oc bs n b.ops.toList b.term regs' m1
            | none => .fail none
          | _, _ => .fail none) = .ok (rv, m') ∧ VR v rv ∧ MR n₀ d₀ B k' m' ∧ m'.depth = m.depth := by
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
            obtain ⟨rv, m2, g5, g6, g7, g8⟩ := evalFrom_sound hT hc hbs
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

/-! ## Functions and calls -/

theorem argsTy_fit (hT : TOK T) : ∀ {vs : List KV} {ts : List MTy} {rvs : List RuntimeValue}, argsTy vs ts = true →
    VRs vs rvs → rvs.length = ts.length ∧ ∀ j (h1 : j < rvs.length) (h2 : j < ts.length), rvs[j].Conforms (T ts[j])
  | [], [], rvs, _, hv => by obtain rfl := hv.nil; exact ⟨rfl, fun j h => absurd h (by simp)⟩
  | v :: vs, t :: ts, rvs, h, hv => by
    obtain ⟨rv, rs, rfl, h1, h2⟩ := hv.cons
    simp only [argsTy, Bool.and_eq_true] at h
    obtain ⟨h3, h4⟩ := argsTy_fit hT h.2 h2
    refine ⟨by simp [h3], fun j hj1 hj2 => ?_⟩
    cases j with
    | zero => exact h1.conforms hT h.1
    | succ j => exact h4 j (by simpa using hj1) (by simpa using hj2)
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h

/-- **Every function of `P` is linked to `M`**, at result types that agree with those of its calls. -/
def Linked {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr) (P : List MFunc) : Prop :=
  ∀ fn ∈ P, ∃ ty, FuncLinkMask M T ty fn ∧ fnTy ty fn = true

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}

theorem evalFn_sound (hT : TOK T) {fn : MFunc} (hl : FuncLinkMask M T ty fn) (hf : fnTy ty fn = true)
    (hc : CallOk n₀ d₀ B ty call (maskOracle M T ty)) {F : Nat} {args : List KV} {v : KV} {rvs : List RuntimeValue}
    (h : evalFn call F fn args k = some (v, k')) (hv : VRs args rvs) (hm : MR n₀ d₀ B k m) (hd : d₀ ≤ m.depth) :
    ∃ m' rv, interpretSym M (sym fn.name) rvs.toArray m = .ok (m', #[rv]) ∧ VR v rv ∧ MR n₀ d₀ B k' m' ∧
      m'.depth = m.depth := by
  unfold evalFn at h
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
            obtain ⟨rv, m1, h3, h4, h5, h6⟩ := evalFrom_sound hT hc hf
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
theorem evalCall_sound (hT : TOK T) (hM : RcHandlers M) (hK : EvalKernels M B) {P : List MFunc} (hP : Linked M T P)
    {F : Nat} : ∀ {n : Nat} {f : String} {args : List KV} {k k' : KM} {v : KV} {rvs : List RuntimeValue}
      {m : MemoryState}, evalCall P F n f args k = some (v, k') → VRs args rvs → MR n₀ d₀ B k m → d₀ ≤ m.depth →
      ∃ m' rv, interpretSym M (sym f) rvs.toArray m = .ok (m', #[rv]) ∧ VR v rv ∧ MR n₀ d₀ B k' m' ∧
        m'.depth = m.depth
  | 0, _, _, _, _, _, _, _, h, _, _, _ => by cases h
  | n + 1, f, args, k, k', v, rvs, m, h, hv, hm, hd => by
    simp only [evalCall] at h
    split at h
    · rename_i fn hfn
      have hname : fn.name = f := by simpa using List.find?_some hfn
      obtain ⟨ty, hl, hf⟩ := hP fn (List.mem_of_find?_eq_some hfn)
      rw [← hname]
      refine evalFn_sound hT hl hf ?_ h hv hm hd
      intro g as u k1 k2 t rs m1 h1 h2 h3 h4 h5 h6
      obtain ⟨m2, rv, g1, g2, g3, g4⟩ := evalCall_sound hT hM hK hP h1 h4 h5 h6
      refine ⟨m2, rv, RcLink.mask_ok g1 fun t' ht' x hx => ?_, g2, g3, g4⟩
      obtain rfl := h3 t' ht'
      obtain rfl : x = rv := by simpa using hx
      exact g2.conforms hT h2
    · exact evalExt_sound hM hK h hm hv

end PureVeir.Proof.RcEval
