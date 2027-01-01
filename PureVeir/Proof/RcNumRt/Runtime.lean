module

public import PureVeir.Proof.RcNumRt.Fns
public import PureVeir.Proof.Prim.NumStubProof
public import PureVeir.Proof.RcNumRt.FreeBig
public import PureVeir.Proof.RcNumRt.Shift
public import PureVeir.Proof.RcNumRt.Kara
public import PureVeir.Proof.RcNumRt.Bits
public import PureVeir.Proof.RcNumRt.Pow
public import PureVeir.Proof.RcNumRt.Gcd
public import PureVeir.Proof.RcNumRt.Log2
public import PureVeir.Proof.RcFree.RunRt
public import PureVeir.Proof.InlineDec.Knot
import all Veir.Interpreter.Memory

/-!
# The runtime with counts meets its contract

`cntRuntime_freeOK`: the code of `pg_free_big` meets `FreeBigOK`. `rtCnt_cntRuntime`: the VeIR functions
`cntRuntime W T F K` meet `RtCnt cntRep`, at every fuel, for kernels with `KernelRuns` and kernels on arrays with
`ArrRuns` (`KernelSpec` at the signature of each entry of `arrCalls`). `rcMain_num_freed_cnt` is `rcMain_num_freed` for this runtime: a program of `compileProgRCN` gives
the right number and leaves only the result allocated. There is no hypothesis on the runtime but `KernelRuns K` and `ArrRuns K`.
`KernelNLA K` is not needed.

The functions of `limbFnsC` other than `pg_limbs_nat` and `pg_free_big`, and the kernels, are those of
`limbRuntime` (`shared_eq`), so the theorems on the parts of the division are used unchanged.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Cnt

open PureVeir.Proof.RcBig (Grow)
open PureVeir.Proof.RcMain.Free (CntObj cntRep cntMode RtCnt BigArg)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

attribute [local instance] cntStart cntMode

variable {T : MTy → TypeAttr} {call : CallOracle} {W : Wrapper}

/-! ## Through a wrapper -/

section Wrap
variable (hW : W.Ok) {fn : MFunc} {f : Ext}
include hW

theorem LenSpecC.wrap (h : LenSpecC f) : LenSpecC (W fn f) :=
  fun m a ls h1 h2 h3 h4 => hW.ok _ _ _ _ _ (h m a ls h1 h2 h3 h4)
theorem LimbsSpecC.wrap (h : LimbsSpecC f) : LimbsSpecC (W fn f) :=
  fun m a buf ls h1 h2 h3 h4 h5 => hW.ok _ _ _ _ _ (h m a buf ls h1 h2 h3 h4 h5)
theorem LowSpecC.wrap (h : LowSpecC f) : LowSpecC (W fn f) :=
  fun m a ls h1 h2 h3 h4 => hW.ok _ _ _ _ _ (h m a ls h1 h2 h3 h4)
theorem NatCmpSpecC.wrap (h : NatCmpSpecC f) : NatCmpSpecC (W fn f) :=
  fun m x y a b h1 h2 h3 h4 h5 h6 h7 => hW.ok _ _ _ _ _ (h m x y a b h1 h2 h3 h4 h5 h6 h7)
theorem NatSpecC.wrap (h : NatSpecC f) : NatSpecC (W fn f) :=
  fun m₀ m L d j s ls h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    hW.ok _ _ _ _ _ (h m₀ m L d j s ls h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)
theorem FreeBigSpec.wrap (h : FreeBigSpec f) : FreeBigSpec (W fn f) :=
  fun m₀ m L L' i j p n h1 h2 h3 h4 h5 h6 h7 =>
    hW.ok _ _ _ _ _ (h m₀ m L L' i j p n h1 h2 h3 h4 h5 h6 h7)
theorem DropSpec.wrap (h : DropSpec f) : DropSpec (W fn f) :=
  fun m₀ m L L' Lp p x n h1 h2 h3 h4 h5 h6 h7 h8 =>
    hW.ok _ _ _ _ _ (h m₀ m L L' Lp p x n h1 h2 h3 h4 h5 h6 h7 h8)
theorem DropSame.wrap (h : DropSame f) : DropSame (W fn f) :=
  fun m x h1 h2 => hW.ok _ _ _ _ _ (h m x h1 h2)
theorem WordSpecC.wrap (h : WordSpecC f) : WordSpecC (W fn f) :=
  fun m x h1 h2 => hW.ok _ _ _ _ _ (h m x h1 h2)
theorem OvfSpecC.wrap (h : OvfSpecC f) : OvfSpecC (W fn f) :=
  fun m x y h1 h2 => hW.ok _ _ _ _ _ (h m x y h1 h2)
theorem LimbsMulSpecC.wrap (h : LimbsMulSpecC f) : LimbsMulSpecC (W fn f) :=
  fun m up vp us vs h1 h2 h3 h4 => hW.ok _ _ _ _ _ (h m up vp us vs h1 h2 h3 h4)
theorem FoldSpec.wrap (h : FoldSpec f) : FoldSpec (W fn f) :=
  fun m sp up a b u h1 h2 h3 h4 h5 h6 h7 => hW.ok _ _ _ _ _ (h m sp up a b u h1 h2 h3 h4 h5 h6 h7)
theorem KaraAt.wrap {n : Nat} (h : KaraAt n f) : KaraAt n (W fn f) :=
  fun m rp up vp tp u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    hW.ok _ _ _ _ _ (h m rp up vp tp u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)
theorem MulLongSpec.wrap {cut : Nat} (h : MulLongSpec cut f) : MulLongSpec cut (W fn f) :=
  fun m rp up vp tp un vn u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
    hW.ok _ _ _ _ _ (h m rp up vp tp un vn u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15)
theorem FnC2.wrap {P : Nat → Nat → Prop} {op : Nat → Nat → Nat} (h : FnC2 f P op) : FnC2 (W fn f) P op :=
  fun m x y a b h1 h2 h3 h4 h5 h6 h7 => hW.ok _ _ _ _ _ (h m x y a b h1 h2 h3 h4 h5 h6 h7)
theorem FnA2.wrap {op : Nat → Nat → Nat} (h : FnA2 f op) : FnA2 (W fn f) op :=
  fun m x y a b h1 h2 h3 h4 h5 h6 h7 => hW.ok _ _ _ _ _ (h m x y a b h1 h2 h3 h4 h5 h6 h7)
theorem CheckSpec.wrap (h : Prim.Arr.CheckSpec f) : Prim.Arr.CheckSpec (W fn f) :=
  fun m a v n acc mask h1 h2 h3 h4 h5 h6 h7 => hW.ok _ _ _ _ _ (h m a v n acc mask h1 h2 h3 h4 h5 h6 h7)

end Wrap

/-! ## The functions shared with `limbRuntime` -/

/-- The check that `bs` calls only functions named in `ns`. -/
def callsInB (ns : List String) (bs : List MBlock) : Bool :=
  bs.all fun b => b.ops.toList.all fun o => match o with
    | .call _ _ f _ => ns.contains f
    | .callInd .. => false
    | _ => true

theorem callsIn_of_check {ns : List String} {bs : List MBlock} (h : callsInB ns bs = true) :
    CallsIn (fun s => ∃ n ∈ ns, s = sym n) bs := by
  intro b hb o ho
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h b hb) o ho
  refine ⟨fun r t f args e => ?_, fun r t fp args e => ?_⟩
  · subst e; exact ⟨f, by simpa using h1, rfl⟩
  · subst e; simp at h1

/-- Two oracles that agree on the names `ns` run a function that calls only these in the same way. -/
theorem run_congr {c c' : CallOracle} {ns : List String} (h : ∀ n ∈ ns, c (sym n) = c' (sym n)) {fn : MFunc}
    (hb : callsInB ns fn.blocks = true) (F : Nat) : runFuncCFG T c F fn = runFuncCFG T c' F fn := by
  funext a m
  exact runFuncCFG_congr (fun s ⟨n, hn, e⟩ => by rw [e]; exact h n hn) (callsIn_of_check hb) F a m

def sharedFns : List MFunc := [incrFn, zeroFn, div2Fn]
def sharedKernels : List String := [addName, subName, mulName, shiftName]
def sharedNames : List String := sharedFns.map (·.name) ++ sharedKernels

theorem not_arr {n : String} (h : n ∉ arrKernels) : sym n ∉ arrKernels.map sym := fun hm => by
  obtain ⟨k, hk, e⟩ := List.mem_map.1 hm
  exact h (sym_inj e ▸ hk)

theorem baseOracleC_alloc (K : CallOracle) : baseOracleC K (sym "pg_alloc") = pgAlloc := by
  unfold baseOracleC; rw [ite_eq_right (sym_ne (by decide)), ite_eq_right (not_arr (by decide)), baseOracle_alloc]
theorem baseOracleC_free (K : CallOracle) : baseOracleC K (sym "pg_free") = pgFreeModel := by
  unfold baseOracleC; rw [ite_eq_left rfl]
theorem baseOracleC_kernel (K : CallOracle) {n : String} (h : n ∈ kernelNames) (h1 : n ≠ "pg_alloc")
    (h2 : n ≠ "pg_free") : baseOracleC K (sym n) = K (sym n) := by
  unfold baseOracleC
  rw [ite_eq_right (sym_ne h2), ite_eq_right (not_arr ((show ∀ n ∈ kernelNames, n ∉ arrKernels by decide) n h)),
    baseOracle_kernel K h h1]

/-- A kernel on arrays is a kernel of `K`, up to the level that the stubs call. -/
theorem lowRuntimeC_arr (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) {A : ArrCall} (hA : A ∈ arrCalls) :
    lowRuntimeC W T F K (sym A.kernel) = K (sym A.kernel) := by
  obtain ⟨h1, h2, h3⟩ := (show ∀ A ∈ arrCalls, (∀ f ∈ mulFnsC ++ (midFnsC ++ (recFnsC ++ limbFnsC)), A.kernel ≠ f.name) ∧
    A.kernel ≠ "pg_free" ∧ A.kernel ∈ arrKernels by decide +kernel) A hA
  unfold lowRuntimeC midRuntimeC
  rw [layer_none _ _ _ _ fun f hf => h1 f (by simp [hf]), layer_none _ _ _ _ fun f hf => h1 f (by simp [hf]),
    recRuntimeC_none _ _ _ _ fun f hf => h1 f (by simp [hf])]
  unfold limbRuntimeC
  rw [layer_none _ _ _ _ fun f hf => h1 f (by simp [hf])]
  unfold baseOracleC
  rw [ite_eq_right (sym_ne h2), ite_eq_left (List.mem_map.2 ⟨_, h3, rfl⟩)]

theorem shared_eq (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) :
    ∀ n ∈ sharedNames, limbRuntimeC W T F K (sym n) = limbRuntime W T F K (sym n) := by
  intro n hn
  rcases List.mem_append.mp hn with h | h
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
    have h1 : f ∈ limbFnsC := by
      simp only [sharedFns, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp [limbFnsC]
    have h2 : f ∈ limbFns := by
      simp only [sharedFns, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp [limbFns]
    unfold limbRuntimeC limbRuntime
    rw [layer_mem W T F _ limbFnsC_names h1, layer_mem W T F _ limbFns_names h2,
      run_congr (T := T) (c := baseOracleC K) (c' := baseOracle K) (ns := []) (by simp)
        ((show ∀ f ∈ sharedFns, callsInB [] f.blocks = true by decide) f hf) F]
  · unfold limbRuntimeC limbRuntime
    rw [layer_none _ _ _ _ ((show ∀ n ∈ sharedKernels, ∀ f ∈ limbFnsC, n ≠ f.name by decide) n h),
      layer_none _ _ _ _ ((show ∀ n ∈ sharedKernels, ∀ f ∈ limbFns, n ≠ f.name by decide) n h),
      baseOracleC_kernel K ((show ∀ n ∈ sharedKernels, n ∈ kernelNames by decide) n h)
        ((show ∀ n ∈ sharedKernels, n ≠ "pg_alloc" by decide) n h)
        ((show ∀ n ∈ sharedKernels, n ≠ "pg_free" by decide) n h),
      baseOracle_kernel K ((show ∀ n ∈ sharedKernels, n ∈ kernelNames by decide) n h)
        ((show ∀ n ∈ sharedKernels, n ≠ "pg_alloc" by decide) n h)]

/-! ## The levels -/

/-- The symbols of `MulCallsC`. -/
def callNamesC : List String :=
  ["pg_alloc", "pg_free", addName, subName, "pg_nat_len", "pg_nat_limbs", "pg_limbs_nat", "pg_limbs_incr",
    "pg_limbs_decr", "pg_limbs_zero", "pg_nat_low", mulName, shiftName, andName, iorName, xorName]

theorem MulCallsC.up {c : CallOracle} (h : MulCallsC c) (W : Wrapper) (T : MTy → TypeAttr) (F : Nat)
    {fs : List MFunc} (hf : ∀ n ∈ callNamesC, ∀ f ∈ fs, n ≠ f.name) : MulCallsC (layer W T F c fs) := by
  have e : ∀ n ∈ callNamesC, layer W T F c fs (sym n) = c (sym n) := fun n hn => layer_none W T F c (hf n hn)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro a m; rw [e _ (by simp [callNamesC])]; exact h.limb.alloc a m
  · intro a m; rw [e _ (by simp [callNamesC])]; exact h.limb.free a m
  · rw [e _ (by simp [callNamesC])]; exact h.limb.add
  · rw [e _ (by simp [callNamesC])]; exact h.limb.sub
  · rw [e _ (by simp [callNamesC])]; exact h.limb.len
  · rw [e _ (by simp [callNamesC])]; exact h.limb.limbs
  · rw [e _ (by simp [callNamesC])]; exact h.limb.nat
  · rw [e _ (by simp [callNamesC])]; exact h.limb.incr
  · rw [e _ (by simp [callNamesC])]; exact h.limb.decr
  · rw [e _ (by simp [callNamesC])]; exact h.zero
  · rw [e _ (by simp [callNamesC])]; exact h.low
  · rw [e _ (by simp [callNamesC])]; exact h.mul
  · rw [e _ (by simp [callNamesC])]; exact h.shift
  · intro o; rw [e _ (by cases o <;> simp [callNamesC, BitOp.kern])]; exact h.bit o

/-- What `pg_limbs_mul` calls. -/
structure RecCallsC (call : CallOracle) : Prop where
  mul : MulCallsC call
  fold : FoldSpec (call (sym foldName))
  kara : KaraSpec (call (sym karaName))
  long : MulLongSpec karaCut (call (sym mulLongName))
  fft : Fft.FftFns false call

/-- One more call of the functions of `recFnsC`. -/
theorem RecCallsC.up {c : CallOracle} (h : RecCallsC c) (hW : W.Ok) {T : MTy → TypeAttr} {sg : IntegerType.Signedness}
    (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (F : Nat) : RecCallsC (layer W T F c recFnsC) := by
  have fn : ∀ f ∈ recFnsC, layer W T F c recFnsC (sym f.name) = W f (runFuncCFG T c F f) :=
    fun f hf => layer_mem W T F _ recFnsC_names hf
  refine ⟨h.mul.up W T F (by decide +kernel), ?_, fun n => ?_, ?_, Fft.fftFns_next (F := F) hT (.inl h.fft) h.mul.zero
    fun f hf a m Q _ _ hr => fn f (List.mem_append_right _ hf) ▸ hW.ok _ _ _ _ _ hr⟩
  · exact fn foldFn (by simp [recFnsC]) ▸ FoldSpec.wrap hW (foldFn_spec h.mul.kara F)
  · exact fn (karaFn karaCut) (by simp [recFnsC]) ▸ KaraAt.wrap hW
      (karaFn_at (cut := karaCut) (by decide) (by decide) h.mul.kara h.fold (fun k _ => h.kara k) F)
  · exact fn (mulLongFn karaCut) (by simp [recFnsC]) ▸ MulLongSpec.wrap hW
      (mulLongFn_spec (cut := karaCut) (by decide) (by decide) h.mul.kara h.kara F)

/-- The limb runtime does not answer the names of `recFnsC`. -/
theorem limbRuntimeC_rec (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) (s : String)
    (hs : s ∈ recFnsC.map (·.name)) (a : Array RuntimeValue) (m : MemoryState) :
    limbRuntimeC W T F K (sym s) a m = .fail none := by
  have hd : ∀ s ∈ recFnsC.map (·.name), (∀ f ∈ limbFnsC, s ≠ f.name) ∧ s ≠ "pg_free" ∧ s ≠ "pg_alloc" ∧
      s ∉ kernelNames ∧ s ∉ arrKernels := by decide +kernel
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd s hs
  unfold limbRuntimeC baseOracleC baseOracle
  rw [layer_none W T F _ h1, ite_eq_right (sym_ne h2), ite_eq_right (not_arr h5), ite_eq_right (sym_ne h3), ite_eq_right fun hk => by
    obtain ⟨n, hn, he⟩ := List.mem_map.1 hk
    exact h4 (sym_inj he ▸ hn)]

/-- **The product by pieces and that by three primes, at every depth.** A call below the last depth fails. -/
theorem recRuntimeC_calls (hW : W.Ok) {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) {F : Nat}
    {K : CallOracle} (h : MulCallsC (limbRuntimeC W T F K)) : ∀ n, RecCallsC (recRuntimeC W T F K n) := by
  have hn := limbRuntimeC_rec W T F K
  refine recRuntimeC_ind ⟨h, ?_, ?_, ?_, Fft.fftFns_fail fun f hf a m =>
    hn f.name (List.mem_map_of_mem (List.mem_append_right _ hf)) a m⟩ fun c hc => hc.up hW hT F
  · intro m sp up a b u _ _ _ _ _ _ _; exact .inl ⟨_, hn foldName (by decide) _ _⟩
  · intro n m rp up vp tp u v _ _ _ _ _ _ _ _ _ _ _ _ _; exact .inl ⟨_, hn karaName (by decide) _ _⟩
  · intro m rp up vp tp un vn u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact .inl ⟨_, hn mulLongName (by decide) _ _⟩

/-- What the entry points of `bigFnsC` call. -/
structure LowCallsC (call : CallOracle) : Prop where
  div : DivCallsC call
  cmp : NatCmpSpecC (call (sym "pg_nat_cmp"))
  limbsMul : LimbsMulSpecC (call (sym "pg_limbs_mul"))
  bigMul : FnC2 (call (sym "lean_nat_big_mul")) (fun _ _ => True) (· * ·)
  drop : DropSpec (call (sym "pg_num_drop"))
  dropSame : DropSame (call (sym "pg_num_drop"))
  check : Prim.Arr.CheckSpec (call (sym "pg_arr_check"))

theorem lowRuntimeC_calls (hW : W.Ok) {sg : IntegerType.Signedness} {pa : LLVM.PointerType}
    (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (hP : (T .ptr).val = .llvmPointerType pa) (F : Nat)
    {K : CallOracle} (hK : KernelRuns K) : LowCallsC (lowRuntimeC W T F K) := by
  have low : ∀ {n : String}, (∀ f ∈ limbFnsC, n ≠ f.name) →
      limbRuntimeC W T F K (sym n) = baseOracleC K (sym n) := layer_none W T F _
  have ker : ∀ {n : String}, (∀ f ∈ limbFnsC, n ≠ f.name) → n ∈ kernelNames → n ≠ "pg_alloc" →
      n ≠ "pg_free" → limbRuntimeC W T F K (sym n) = K (sym n) := fun h1 h2 h3 h4 => by
    rw [low h1, baseOracleC_kernel K h2 h3 h4]
  have fn : ∀ f ∈ limbFnsC, limbRuntimeC W T F K (sym f.name) =
      W f (runFuncCFG T (baseOracleC K) F f) := fun f hf => layer_mem W T F _ limbFnsC_names hf
  have hal : ∀ a m, baseOracleC K (sym "pg_alloc") a m = pgAlloc a m := fun a m => by rw [baseOracleC_alloc]
  have hfr : ∀ a m, baseOracleC K (sym "pg_free") a m = pgFreeModel a m := fun a m => by rw [baseOracleC_free]
  have hC1 : MulCallsC (limbRuntimeC W T F K) := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro a m; rw [low (by decide), hal]
    · intro a m; rw [low (by decide), hfr]
    · rw [ker (by decide) (by decide) (by decide) (by decide)]; exact hK.add
    · rw [ker (by decide) (by decide) (by decide) (by decide)]; exact hK.sub
    · exact fn lenFn (by simp [limbFnsC]) ▸ (lenFn_specC hT F).wrap hW
    · exact fn limbsFn (by simp [limbFnsC]) ▸ (limbsFn_specC hP F).wrap hW
    · exact fn natFnC (by simp [limbFnsC]) ▸ (natFnC_spec hT hal hfr F).wrap hW
    · exact fn incrFn (by simp [limbFnsC]) ▸ (incrFn_spec hT F).wrap hW
    · exact fn decrFn (by simp [limbFnsC]) ▸ (decrFn_spec hT F).wrap hW
    · exact fn zeroFn (by simp [limbFnsC]) ▸ (zeroFn_spec F).wrap hW
    · exact fn lowFn (by simp [limbFnsC]) ▸ (lowFn_specC hT hP F).wrap hW
    · rw [ker (by decide) (by decide) (by decide) (by decide)]; exact hK.mul
    · rw [ker (by decide) (by decide) (by decide) (by decide)]; exact hK.shift
    · intro o
      cases o
      · exact ker (n := andName) (by decide) (by decide) (by decide) (by decide) ▸ hK.and
      · exact ker (n := iorName) (by decide) (by decide) (by decide) (by decide) ▸ hK.ior
      · exact ker (n := xorName) (by decide) (by decide) (by decide) (by decide) ▸ hK.xor
  have hc : CmpWordsSpec (limbRuntimeC W T F K (sym "pg_limbs_cmp")) :=
    fn cmpWordsFn (by simp [limbFnsC]) ▸ (cmpWordsFn_spec hT F).wrap hW
  have h2 : Div2Spec (limbRuntimeC W T F K (sym "pg_div2")) :=
    fn div2Fn (by simp [limbFnsC]) ▸ (div2Fn_spec F).wrap hW
  have hZ : ClzSpec (limbRuntimeC W T F K (sym "pg_limb_clz")) :=
    fn clzFn (by simp [limbFnsC]) ▸ (clzFn_spec F).wrap hW
  have hB : FreeBigSpec (limbRuntimeC W T F K (sym "pg_free_big")) :=
    fn freeBigFn (by simp [limbFnsC]) ▸ (freeBigFn_spec hP hfr F).wrap hW
  -- the callees of the parts of the division, in the runtime without counts
  have hO : Mpn.MulCalls (limbRuntime W T F K) :=
    PureVeir.Proof.RcBig.MpnG.mulCalls_congr (PureVeir.Proof.RcBig.MpnG.mulCalls_congr
      (lowRuntime_calls hW hT hP F hK).1 fun n hn =>
        (layer_none W T F _ ((show ∀ n ∈ callNames, ∀ f ∈ mulFns, n ≠ f.name by decide) n hn)).symm)
      fun n hn => (layer_none W T F _ ((show ∀ n ∈ callNames, ∀ f ∈ midFns, n ≠ f.name by decide) n hn)).symm
  have h2' : Div2Spec (limbRuntime W T F K (sym "pg_div2")) := by
    rw [← shared_eq W T F K _ (by decide)]; exact h2
  have hR := recRuntimeC_calls hW hT hC1 F
  have lo : ∀ {n : String}, (∀ f ∈ recFnsC, n ≠ f.name) →
      recRuntimeC W T F K F (sym n) = limbRuntimeC W T F K (sym n) := fun h => recRuntimeC_none W T F K h F
  have same : ∀ {f : MFunc}, callsInB sharedNames f.blocks = true →
      runFuncCFG T (recRuntimeC W T F K F) F f = runFuncCFG T (limbRuntime W T F K) F f :=
    fun hb => run_congr (fun n hn => (lo ((show ∀ n ∈ sharedNames, ∀ f ∈ recFnsC, n ≠ f.name by decide +kernel) n hn)).trans
      (shared_eq W T F K n hn)) hb F
  have mid : ∀ f ∈ midFnsC, midRuntimeC W T F K (sym f.name) =
      W f (runFuncCFG T (recRuntimeC W T F K F) F f) := fun f hf => layer_mem W T F _ midFnsC_names hf
  have hC2 : MulCallsC (midRuntimeC W T F K) := hR.mul.up W T F (by decide)
  have hN : NatCmpSpecC (midRuntimeC W T F K (sym "pg_nat_cmp")) :=
    mid natCmpFn (by simp [midFnsC]) ▸ (natCmpFn_specC hT hP (by rw [lo (by decide)]; exact hc) F).wrap hW
  have hL : LimbsMulSpecC (midRuntimeC W T F K (sym "pg_limbs_mul")) :=
    mid (limbsMulFnK karaCut fftCut) (by simp [midFnsC]) ▸
      (limbsMulFnK_specC (cut := karaCut) (fcut := fftCut) (by decide) (by decide) (by decide) hR.mul hR.long
        ⟨hR.fft.top, hR.fft.whole⟩ F).wrap hW
  have hS : Shl1Spec (midRuntimeC W T F K (sym "pg_limbs_shl1")) :=
    mid shl1Fn (by simp [midFnsC]) ▸
      (show Shl1Spec _ by rw [same (by decide)]; exact shl1Fn_spec hO F).wrap hW
  have hD : DivWordSpec (midRuntimeC W T F K (sym "pg_div_word")) :=
    mid divWordFn (by simp [midFnsC]) ▸ (divWordFn_spec hT (by rw [lo (by decide)]; exact h2) F).wrap hW
  have hG : DigitSpec (midRuntimeC W T F K (sym "pg_div_digit")) :=
    mid digitFn (by simp [midFnsC]) ▸
      (show DigitSpec _ by rw [same (by decide)]; exact digitFn_spec hT ⟨hO, h2'⟩ F).wrap hW
  have hE : DropSpec (midRuntimeC W T F K (sym "pg_num_drop")) :=
    mid numDropFn (by simp [midFnsC]) ▸ (numDropFn_spec (by rw [lo (by decide)]; exact hB) F).wrap hW
  have hE' : DropSame (midRuntimeC W T F K (sym "pg_num_drop")) :=
    mid numDropFn (by simp [midFnsC]) ▸ (numDropFn_same F).wrap hW
  have top : ∀ f ∈ mulFnsC, lowRuntimeC W T F K (sym f.name) =
      W f (runFuncCFG T (midRuntimeC W T F K) F f) := fun f hf => layer_mem W T F _ mulFnsC_names hf
  have up : ∀ {n : String}, (∀ f ∈ mulFnsC, n ≠ f.name) →
      lowRuntimeC W T F K (sym n) = midRuntimeC W T F K (sym n) := layer_none W T F _
  have up' : ∀ {n : String}, (∀ f ∈ midFnsC, n ≠ f.name) →
      midRuntimeC W T F K (sym n) = recRuntimeC W T F K F (sym n) := layer_none W T F _
  refine ⟨⟨hC2.up W T F (by decide), ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [up (by decide)]; exact hD
  · rw [up (by decide), up' (by decide), lo (by decide)]; exact hZ
  · rw [up (by decide)]; exact hS
  · exact top divLoopFn (by simp [mulFnsC]) ▸ (divLoopFn_spec hG F).wrap hW
  · rw [up (by decide)]; exact hN
  · rw [up (by decide)]; exact hL
  · exact top mulFnC (by simp [mulFnsC]) ▸ (mulFnC_all hC2 hL F).wrap hW
  · rw [up (by decide)]; exact hE
  · rw [up (by decide)]; exact hE'
  · rw [up (by decide), up' (by decide), lo (by decide)]
    exact fn Prim.Arr.checkFn (by simp [limbFnsC]) ▸ CheckSpec.wrap hW (Prim.Arr.checkFn_spec hT hP F)

/-! ## The contract -/

/-- An entry of `natKernels` is a primitive on arrays, or its symbol is none of theirs. -/
theorem natKernels_arr : ∀ e ∈ natKernels, e.sym ∉ arrCalls.map (·.sym) ∨ ∃ A ∈ arrCalls, e = A.entry := by
  simp only [natKernels, natCalls, List.drop_succ_cons, List.drop_zero, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  exact ⟨.inl (by decide), .inl (by decide), .inr ⟨shaCall, List.mem_singleton.2 rfl, rfl⟩⟩

/-- The runtime has no function for a kernel of `natKernels` that is not a primitive on arrays: a call of it fails. -/
theorem cntRuntime_kernels (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) :
    ∀ e ∈ natKernels, e.sym ∉ arrCalls.map (·.sym) → cntRuntime W T F K (sym e.sym) = fun _ _ => .fail none := by
  intro e he hne
  obtain ⟨h1, h2, h3, h4, h5⟩ := (show ∀ e ∈ natKernels, e.sym ∉ arrCalls.map (·.sym) →
    (∀ f ∈ glFnsC ++ (bigFnsC ++ (mulFnsC ++ (midFnsC ++ (recFnsC ++ limbFnsC)))), e.sym ≠ f.name) ∧
      e.sym ∉ kernelNames ∧ e.sym ≠ "pg_alloc" ∧ e.sym ≠ "pg_free" ∧ e.sym ∉ arrKernels by decide +kernel) e he hne
  unfold cntRuntime bigRuntimeC lowRuntimeC midRuntimeC
  rw [layer_none _ _ _ _ fun f hf => h1 f (by simp [hf]), layer_none _ _ _ _ fun f hf => h1 f (by simp [hf]),
    layer_none _ _ _ _ fun f hf => h1 f (by simp [hf]), layer_none _ _ _ _ fun f hf => h1 f (by simp [hf]),
    recRuntimeC_none _ _ _ _ fun f hf => h1 f (by simp [hf])]
  unfold limbRuntimeC
  rw [layer_none _ _ _ _ fun f hf => h1 f (by simp [hf])]
  unfold baseOracleC
  rw [ite_eq_right (sym_ne h4), ite_eq_right (not_arr h5), baseOracle_other K h2 h3]

theorem FnCN.wrap (hW : W.Ok) {fn : MFunc} {f : Ext} {ar : Nat} {op : List Nat → Nat} (h : FnCN f ar op) :
    FnCN (W fn f) ar op := fun m xs h1 h2 h3 h4 => hW.ok _ _ _ _ _ (h m xs h1 h2 h3 h4)

/-- **The linked primitives of the runtime meet their contracts**, whatever their arity: `pow`, `shiftl`, `gcd` and
    `log2` by their code, the primitives on arrays by their stubs, from the contracts `ArrRuns` of their kernels, and the
    other kernels because their symbols fail here. -/
theorem cntRuntime_calls (hW : W.Ok)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (F : Nat)
    {K : CallOracle} (hK : KernelRuns K) (hA : ArrRuns K) : ∀ e ∈ natCalls, FnCN (cntRuntime W T F K (sym e.sym)) e.ar e.f := by
  obtain ⟨sg, hT⟩ := hTi 64
  obtain ⟨sg32, hT32⟩ := hTi 32
  obtain ⟨pa, hP⟩ := id hTp
  have hC := lowRuntimeC_calls hW hT hP F hK
  have hM := hC.div.mul
  have big : ∀ f ∈ bigFnsC, bigRuntimeC W T F K (sym f.name) =
      W f (runFuncCFG T (lowRuntimeC W T F K) F f) := fun f hf => layer_mem W T F _ bigFnsC_names hf
  have fn : ∀ f ∈ bigFnsC, cntRuntime W T F K (sym f.name) =
      W f (runFuncCFG T (lowRuntimeC W T F K) F f) := fun f hf => by
    unfold cntRuntime
    rw [layer_none _ _ _ _ ((show ∀ f ∈ bigFnsC, ∀ g ∈ glFnsC, f.name ≠ g.name by decide) f hf), big f hf]
  refine natCalls_cases (fnCN_two ?_) (fnCN_two ?_) (fnCN_two ?_) (fnCN_box ?_)
    fun e he => (natKernels_arr e he).elim
      (fun hne => fnCN_fail fun _ _ => ⟨none, by rw [cntRuntime_kernels W T F K e he hne]⟩) ?_
  rotate_right
  · rintro ⟨A, hm, rfl⟩
    have hs : guardOracle (lowRuntimeC W T F K) (sym A.kernel) = guardOracle K (sym A.kernel) := by
      unfold guardOracle; rw [lowRuntimeC_arr W T F K hm]
    have h := Prim.Arr.stubFn_spec hT hP hM.limb hC.check (arrCalls_ok A hm)
      (fun m hi dst x vs hd hp => by rw [hs]; exact hA A hm m hi dst x vs hd hp) F
    exact fn (Prim.Arr.stubFn A) (List.mem_append_right _ (List.mem_map_of_mem hm)) ▸ h.wrap hW
  · exact fn powFnC (by simp [bigFnsC]) ▸ (powFnC_spec hM hC.bigMul hC.drop hC.dropSame F).wrap hW
  · exact fn shiftlFn (by simp [bigFnsC]) ▸ (shiftlFn_specC hM F).wrap hW
  · -- what `lean_nat_gcd` calls
    rw [show cntRuntime W T F K (sym "lean_nat_gcd") = W gcdFnC (runFuncCFG T (bigRuntimeC W T F K) F gcdFnC) from
      layer_mem W T F _ glFnsC_names (f := gcdFnC) (by simp [glFnsC])]
    refine (gcdFnC_spec ?_ ?_ ?_ ?_ F).wrap hW
    · exact big Mpn.addFn (by simp [bigFnsC]) ▸ (addFn_specC hM.limb F).wrap hW
    · exact big shiftlFn (by simp [bigFnsC]) ▸ (shiftlFn_specC hM F).wrap hW
    · exact big bigModFnC (by simp [bigFnsC]) ▸ (divModFnC_all hT hT32 hC.div _ false F).wrap hW
    · unfold bigRuntimeC; rw [layer_none _ _ _ _ (by decide)]; exact hC.drop
  · exact fn log2Fn (by simp [bigFnsC]) ▸ (log2Fn_specC hT hP hM hC.div.clz F).wrap hW

/-- **The runtime with counts meets the contract of counted numbers**, at every fuel. -/
theorem rtCnt_cntRuntime (hW : W.Ok)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (F : Nat)
    {K : CallOracle} (hK : KernelRuns K) (hA : ArrRuns K) : RtCnt cntRep (guardOracle (cntRuntime W T F K)) := by
  obtain ⟨sg, hT⟩ := hTi 64
  obtain ⟨sg32, hT32⟩ := hTi 32
  obtain ⟨pa, hP⟩ := id hTp
  have hC := lowRuntimeC_calls hW hT hP F hK
  have hM := hC.div.mul
  have big : ∀ f ∈ bigFnsC, bigRuntimeC W T F K (sym f.name) =
      W f (runFuncCFG T (lowRuntimeC W T F K) F f) := fun f hf => layer_mem W T F _ bigFnsC_names hf
  have fn : ∀ f ∈ bigFnsC, cntRuntime W T F K (sym f.name) =
      W f (runFuncCFG T (lowRuntimeC W T F K) F f) := fun f hf => by
    unfold cntRuntime
    rw [layer_none _ _ _ _ ((show ∀ f ∈ bigFnsC, ∀ g ∈ glFnsC, f.name ≠ g.name by decide) f hf), big f hf]
  have ew : WordSpecC (cntRuntime W T F K (sym "lean_big_usize_to_nat")) :=
    fn ofWordFnC (by simp [bigFnsC]) ▸ (ofWordFnC_spec hM.limb.alloc hM.limb.nat F).wrap hW
  have eo : OvfSpecC (cntRuntime W T F K (sym "lean_nat_overflow_mul")) :=
    fn ovfMulFnC (by simp [bigFnsC]) ▸ (ovfMulFnC_spec hM hC.limbsMul F).wrap hW
  have em : FnC2 (cntRuntime W T F K (sym "lean_nat_big_mul")) (fun _ _ => True) (· * ·) := by
    unfold cntRuntime bigRuntimeC
    rw [layer_none _ _ _ _ (by decide), layer_none _ _ _ _ (by decide)]; exact hC.bigMul
  have es : FnC2 (cntRuntime W T F K (sym "lean_nat_big_shiftr")) (fun _ _ => True) (· >>> ·) :=
    fn shiftrFnC (by simp [bigFnsC]) ▸ (shiftrFnC_spec hM F).wrap hW
  refine ⟨cfn2_of_fn ?_, cfn2_of_fn ?_, cfn2_of_fn fun m x y a b h1 h2 h3 h4 h5 h6 _ =>
      em m x y a b h1 h2 h3 h4 h5 h6 trivial, cfn2_of_fnA ?_, cfn2_of_fnA ?_, ccmp2_of_cmp ?_, ccmp2_of_cmp ?_,
    ccmp2_of_cmp ?_, fun m x hinv _ => okOrFail_guard.mpr fun hn => (ew m x hinv hn).mono fun _ h => h.cnt,
    fun m x y hinv => okOrFail_guard.mpr fun hn => (eo m x y hinv hn).mono fun _ h => h.cnt,
    cfn2_of_fn fun m x y a b h1 h2 h3 h4 h5 h6 _ => es m x y a b h1 h2 h3 h4 h5 h6 trivial,
    fun o => cfn2_of_fn ?_, fun e he => cfnN_of_fn (cntRuntime_calls hW hTi hTp F hK hA e he)⟩
  · exact fn Mpn.addFn (by simp [bigFnsC]) ▸ (addFn_specC hM.limb F).wrap hW
  · exact fn subFnC (by simp [bigFnsC]) ▸ (subFnC_spec hM.limb F).wrap hW
  · exact fn bigDivFnC (by simp [bigFnsC]) ▸ (divModFnC_all hT hT32 hC.div _ true F).wrap hW
  · exact fn bigModFnC (by simp [bigFnsC]) ▸ (divModFnC_all hT hT32 hC.div _ false F).wrap hW
  · exact fn eqFn (by simp [bigFnsC]) ▸ (eqFn_specC hC.cmp F).wrap hW
  · exact fn ltFn (by simp [bigFnsC]) ▸ (ltFn_specC hC.cmp F).wrap hW
  · exact fn leFn (by simp [bigFnsC]) ▸ (leFn_specC hC.cmp F).wrap hW
  · have h := fn o.fn (by cases o <;> simp [bigFnsC, BitOp.fn])
    rw [o.fn_name] at h
    rw [h]
    exact (bitFn_specC hM o F).wrap hW

theorem cntRuntime_freeBig (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) :
    cntRuntime W T F K (sym "pg_free_big") = W freeBigFn (runFuncCFG T (baseOracleC K) F freeBigFn) := by
  unfold cntRuntime bigRuntimeC lowRuntimeC midRuntimeC
  rw [layer_none _ _ _ _ (by decide), layer_none _ _ _ _ (by decide), layer_none _ _ _ _ (by decide),
    layer_none _ _ _ _ (by decide), recRuntimeC_none _ _ _ _ (by decide)]
  exact layer_mem W T F _ limbFnsC_names (f := freeBigFn) (by simp [limbFnsC])

/-- **`pg_free_big` of the runtime meets its specification on counted numbers**, at every fuel. -/
theorem cntRuntime_freeOK (hW : W.Ok) (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (F : Nat) (K : CallOracle) : PureVeir.Proof.RcMain.Free.FreeBigOK (cntRuntime W T F K (sym "pg_free_big")) := by
  obtain ⟨pa, hP⟩ := hTp
  rw [cntRuntime_freeBig]
  exact fun m e n hc => hW.ok _ _ _ _ _ (freeBigOK_code hP (fun a m => by rw [baseOracleC_free]) F m e n hc)

open PureVeir.Proof.RcBig (tagsNB) in
open PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Free Lean Lean.Compiler.LCNF in
/-- **The run theorem of `compileProgRCN` with the runtime of VeIR functions**: `rcMain_num_freed` where the
    entry points are the functions of `cntRuntime`. A run fails or returns the number `k`, and then only the
    result is allocated. -/
theorem rcMain_num_freed_cnt (hW : W.Ok)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (F : Nat) {K : CallOracle}
    (hK : KernelRuns K) (hA : ArrRuns K) (fi fuel : Nat)
    {ds : List (Decl .impure)} {Cs Bs : List Name} (h : rcFragB ds Cs Bs = true)
    (hcomp : compB ds = true) (htag : tagsNB ds = true) (hbig : "pg_free_big" ∉ namesC ds Cs Bs)
    {root : Name} (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (n : Nat) :
    OkOrFail (@PureVeir.Proof.RcMain.Free.knotRC cntMode ⟨guardOracle (cntRuntime W T F K),
        cntRuntime W T F K (sym "pg_free_big"), fun _ => cntRuntime_freeOK hW hTp F K⟩ T fi
      (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr root))) #[] m) (RunFreed m.objects.size k) := by
  letI : NumRt := ⟨guardOracle (cntRuntime W T F K), cntRuntime W T F K (sym "pg_free_big"),
    fun _ => cntRuntime_freeOK hW hTp F K⟩
  have hC : RtCnt cntRep NumRt.rt := rtCnt_cntRuntime hW hTi hTp F hK hA
  obtain ⟨_, h8⟩ := hTi 8
  obtain ⟨_, h16⟩ := hTi 16
  obtain ⟨_, h32⟩ := hTi 32
  obtain ⟨_, h64⟩ := hTi 64
  obtain ⟨_, hp⟩ := id hTp
  exact rcMain_num_freed h8 h32 h16 h64 hp fi fuel h hcomp htag hbig hC hroot har hrun hcost hinv hgl n

end PureVeir.Proof.Mpn.Cnt
