module

public import PureVeir.Proof.Mpn.GuardMain
public import PureVeir.Proof.Mpn.Oracle
public import PureVeir.Proof.Mpn.AddSub
public import PureVeir.Proof.Mpn.Cmp
public import PureVeir.Proof.Mpn.Mul
public import PureVeir.Proof.Mpn.Bits
public import PureVeir.Proof.Mpn.Shift
public import PureVeir.Proof.Mpn.Pow
public import PureVeir.Proof.Mpn.DivMod
public import PureVeir.Proof.Mpn.Log2
public import PureVeir.Proof.Mpn.Gcd
import all Veir.Interpreter.Memory

/-!
# A runtime of VeIR functions

`layer W T F c fs`: the oracle `c` with the functions `fs` added, each run by `runFuncCFG` with calls
to `c`. The wrapper `W` is `plainRun` (the runs as they are) or `checkedRun` of `Link.lean` (runs
whose arguments and results have the declared types); each statement is proved once, for every `W`
that only turns results into failures. `bigRuntime W T F K` has five levels: `pg_alloc` and the
kernels of `K` (every other symbol fails); the limb functions `limbFns`; `midFns` (`pg_nat_cmp`,
`pg_limbs_mul`, the parts of the division that call limb functions); `mulFns` (`lean_nat_big_mul`,
which `lean_nat_pow` calls, and the digit loop of the division); the other entry points, `bigFns`.
These are 22 of the 24 fields; `lean_nat_gcd` and `lean_nat_log2` fail in `bigRuntime`.

* `KernelRuns`: what the functions need of the kernels. It follows from `KernelModels`.
* `bigRuntime_models`: when `K` has `KernelRuns`, `bigRuntime` meets `RtModelsNLA limbRep`, at every
  fuel; with `W := plainRun`, for the plain `runFuncCFG`.
* `bigRuntime_nla`: it keeps `NLA`, from `KernelNLA K`.
* `bigRuntime_spec`: `RuntimeSpecNLA`, the premise of the main theorems of `GuardMain.lean`.
* `bigRuntime_exists`: the instance with `K := kernelOracle`; there is no
  premise left.
* `fullRuntime`: `bigRuntime` with one more level, `glFns`: `lean_nat_log2` and
  `lean_nat_gcd`, which calls `lean_nat_big_mod`. It meets `RtModelsNLA` with a VeIR function for each
  of the 24 fields (`fullRuntime_models`), which are all symbols of `rtNames`.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof

/-! ## The conversions on the memories with `NLA`, without `guardRun` -/

section Conversions
variable {T : MTy → TypeAttr} {call : CallOracle}

/-- `OkOrFail` of a specification that a run at positive fuel has, at every fuel. -/
theorem okOrFail_fuel {fn : MFunc} {args : Array RuntimeValue} {m : MemoryState}
    {Q : MemoryState × Array RuntimeValue → Prop}
    (h : ∀ k, OkOrFail (runFuncCFG T call (k + 1) fn args m) Q) :
    ∀ F, OkOrFail (runFuncCFG T call F fn args m) Q
  | k + 1 => h k
  | 0 => by
    unfold runFuncCFG
    split
    · split
      · exact .inl ⟨none, by simp [runFrom]⟩
      · exact .inl ⟨none, rfl⟩
    · exact .inl ⟨none, rfl⟩

/-- The fields `usizeToNat` and `uint64ToNat` for the plain run of `ofWordFn`. -/
theorem ofWord_modelN (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (F : Nat)
    (name : String) : NatOfWordN limbRep (runFuncCFG T call F (ofWordFn name)) :=
  fun _ _ hinv hn hx => okOrFail_fuel (fun k => ofWord_run_spec hal k name hinv hn hx) F

/-- The fields `uint8OfNat`, `uint16OfNat`, `uint32OfNat` for the plain run of `toWordFn`. -/
theorem toWord_modelN
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (F : Nat) (name : String)
    {w : Nat} (hw : w < 64) : UOfBigNatN limbRep w (runFuncCFG T call F (toWordFn name w)) :=
  fun _ _ _ hinv hn _ h => okOrFail_fuel
    (fun k => .inr ⟨_, toWord_run_spec hTi hTp k name hw hinv hn h, rfl, rfl⟩) F

/-- The fields `uint64OfNat`, `usizeOfNat` for the plain run of `toWord64Fn`. -/
theorem toWord64_modelN
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (F : Nat) (name : String) :
    UOfBigNatN limbRep 64 (runFuncCFG T call F (toWord64Fn name)) :=
  fun _ _ _ hinv hn _ h => okOrFail_fuel
    (fun k => .inr ⟨_, toWord64_run_spec hTi hTp k name hinv hn h, rfl, rfl⟩) F

end Conversions

/-! ## Levels -/

/-- A treatment of the runs of the functions. -/
abbrev Wrapper := MFunc → Ext → Ext

/-- The plain runs. -/
def plainRun : Wrapper := fun _ f => f

/-- `W` may turn a result into a failure and changes nothing else that a specification sees. -/
structure Wrapper.Ok (W : Wrapper) : Prop where
  ok : ∀ fn f a m (Q : MemoryState × Array RuntimeValue → Prop),
    OkOrFail (f a m) Q → OkOrFail (W fn f a m) Q
  le : ∀ fn f a m r, W fn f a m = .ok r → f a m = .ok r

theorem plainRun_ok : plainRun.Ok := ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩

/-! Every specification passes through a wrapper. -/

section Wrap
variable {W : Wrapper} (hW : W.Ok) {fn : MFunc} {f : Ext}
include hW

theorem NatFn2N.wrap {N : NatRep} {op : Nat → Nat → Nat} (h : NatFn2N N f op) :
    NatFn2N N (W fn f) op :=
  fun m p q a b h1 h2 h3 h4 h5 => hW.ok _ _ _ _ _ (h m p q a b h1 h2 h3 h4 h5)

theorem NatCmp2N.wrap {N : NatRep} {rel : Nat → Nat → Bool} (h : NatCmp2N N f rel) :
    NatCmp2N N (W fn f) rel :=
  fun m p q a b h1 h2 h3 h4 h5 => hW.ok _ _ _ _ _ (h m p q a b h1 h2 h3 h4 h5)

theorem NatOfWordN.wrap {N : NatRep} (h : NatOfWordN N f) : NatOfWordN N (W fn f) :=
  fun m x h1 h2 h3 => hW.ok _ _ _ _ _ (h m x h1 h2 h3)

theorem UOfBigNatN.wrap {N : NatRep} {w : Nat} (h : UOfBigNatN N w f) : UOfBigNatN N w (W fn f) :=
  fun m p n h1 h2 h3 h4 => hW.ok _ _ _ _ _ (h m p n h1 h2 h3 h4)

theorem LenSpec.wrap (h : LenSpec f) : LenSpec (W fn f) :=
  fun m a ls h1 h2 h3 h4 => hW.ok _ _ _ _ _ (h m a ls h1 h2 h3 h4)

theorem LimbsSpec.wrap (h : LimbsSpec f) : LimbsSpec (W fn f) :=
  fun m a buf ls h1 h2 h3 h4 h5 => hW.ok _ _ _ _ _ (h m a buf ls h1 h2 h3 h4 h5)

theorem NatSpec.wrap (h : NatSpec f) : NatSpec (W fn f) :=
  fun m d ls h1 h2 h3 h4 => hW.ok _ _ _ _ _ (h m d ls h1 h2 h3 h4)

theorem ScanSpec.wrap {g : Nat → Nat → Nat × Nat} {P : Nat → Prop} (h : ScanSpec g P f) :
    ScanSpec g P (W fn f) :=
  fun m rp sp n c xs h1 h2 h3 h4 h5 h6 h7 =>
    hW.ok _ _ _ _ _ (h m rp sp n c xs h1 h2 h3 h4 h5 h6 h7)

theorem CmpWordsSpec.wrap (h : CmpWordsSpec f) : CmpWordsSpec (W fn f) :=
  fun m ap bp n as bs h1 h2 h3 h4 h5 h6 =>
    hW.ok _ _ _ _ _ (h m ap bp n as bs h1 h2 h3 h4 h5 h6)

theorem NatCmpSpec.wrap (h : NatCmpSpec f) : NatCmpSpec (W fn f) :=
  fun m x y a b h1 h2 h3 h4 h5 h6 h7 =>
    hW.ok _ _ _ _ _ (h m x y a b h1 h2 h3 h4 h5 h6 h7)

theorem NatFnAllN.wrap {N : NatRep} {op : Nat → Nat → Nat} (h : NatFnAllN N f op) :
    NatFnAllN N (W fn f) op :=
  fun m p q a b h1 h2 h3 h4 => hW.ok _ _ _ _ _ (h m p q a b h1 h2 h3 h4)

theorem NatFnAll1N.wrap {N : NatRep} {op : Nat → Nat} (h : NatFnAll1N N f op) :
    NatFnAll1N N (W fn f) op :=
  fun m p a h1 h2 h3 => hW.ok _ _ _ _ _ (h m p a h1 h2 h3)

theorem NatOvfMulN.wrap {N : NatRep} (h : NatOvfMulN N f) : NatOvfMulN N (W fn f) :=
  fun m x y h1 h2 => hW.ok _ _ _ _ _ (h m x y h1 h2)

theorem ZeroSpec.wrap (h : ZeroSpec f) : ZeroSpec (W fn f) :=
  fun m rp n h1 h2 h3 => hW.ok _ _ _ _ _ (h m rp n h1 h2 h3)

theorem LowSpec.wrap (h : LowSpec f) : LowSpec (W fn f) :=
  fun m a ls h1 h2 h3 h4 => hW.ok _ _ _ _ _ (h m a ls h1 h2 h3 h4)

theorem LimbsMulSpec.wrap (h : LimbsMulSpec f) : LimbsMulSpec (W fn f) :=
  fun m up vp us vs h1 h2 h3 h4 => hW.ok _ _ _ _ _ (h m up vp us vs h1 h2 h3 h4)

theorem Div2Spec.wrap (h : Div2Spec f) : Div2Spec (W fn f) :=
  fun m hi lo d h1 h2 h3 h4 => hW.ok _ _ _ _ _ (h m hi lo d h1 h2 h3 h4)

theorem ClzSpec.wrap (h : ClzSpec f) : ClzSpec (W fn f) :=
  fun m v h1 h2 h3 => hW.ok _ _ _ _ _ (h m v h1 h2 h3)

theorem DivWordSpec.wrap (h : DivWordSpec f) : DivWordSpec (W fn f) :=
  fun m qp ap v as h1 h2 h3 h4 h5 h6 h7 =>
    hW.ok _ _ _ _ _ (h m qp ap v as h1 h2 h3 h4 h5 h6 h7)

theorem Shl1Spec.wrap (h : Shl1Spec f) : Shl1Spec (W fn f) :=
  fun m rp sp sh as h1 h2 h3 h4 h5 h6 => hW.ok _ _ _ _ _ (h m rp sp sh as h1 h2 h3 h4 h5 h6)

theorem DigitSpec.wrap (h : DigitSpec f) : DigitSpec (W fn f) :=
  fun m up vp tp u v hp => hW.ok _ _ _ _ _ (h m up vp tp u v hp)

theorem DivLoopSpec.wrap (h : DivLoopSpec f) : DivLoopSpec (W fn f) :=
  fun m up vp qp tp v r xs hp => hW.ok _ _ _ _ _ (h m up vp qp tp v r xs hp)

end Wrap

variable {W : Wrapper}

/-- The oracle `c` with the functions `fs` added; their calls go to `c`. -/
def layer (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (c : CallOracle) : List MFunc → CallOracle
  | [] => c
  | f :: fs => fun s => if s = sym f.name then W f (runFuncCFG T c F f) else layer W T F c fs s

theorem layer_self (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (c : CallOracle) {f : MFunc}
    {fs : List MFunc} {s : String} (h : s = f.name) :
    layer W T F c (f :: fs) (sym s) = W f (runFuncCFG T c F f) := by
  subst h; simp only [layer, ite_true]

theorem layer_other (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (c : CallOracle) {f : MFunc}
    {fs : List MFunc} {s : String} (h : s ≠ f.name) :
    layer W T F c (f :: fs) (sym s) = layer W T F c fs (sym s) := by
  simp only [layer, eq_false (sym_ne h), ite_false]

theorem layer_nil (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (c : CallOracle) (s : ByteArray) :
    layer W T F c [] s = c s := rfl

/-- A symbol without a function in `fs`. -/
theorem layer_none (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (c : CallOracle) {n : String} :
    ∀ {fs : List MFunc}, (∀ f ∈ fs, n ≠ f.name) → layer W T F c fs (sym n) = c (sym n)
  | [], _ => rfl
  | f :: fs, h => by
    rw [layer_other _ _ _ _ (h f (List.mem_cons_self ..)),
      layer_none W T F c fun g hg => h g (List.mem_cons_of_mem _ hg)]

/-- The function `f` of `fs`, when the names are distinct. -/
theorem layer_mem (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (c : CallOracle) {f : MFunc} :
    ∀ {fs : List MFunc}, fs.Pairwise (fun f g => f.name ≠ g.name) → f ∈ fs →
      layer W T F c fs (sym f.name) = W f (runFuncCFG T c F f)
  | [], _, h => by cases h
  | g :: fs, hp, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp h with rfl | h
    · exact layer_self _ _ _ _ rfl
    · rw [layer_other _ _ _ _ (h1 f h).symm, layer_mem W T F c h2 h]

theorem layer_nla (hW : W.Ok) {T : MTy → TypeAttr} {F : Nat} {c : CallOracle} (hc : OracleNLA c) :
    ∀ fs, OracleNLA (layer W T F c fs)
  | [] => hc
  | f :: fs => fun s a m r h hm => by
    simp only [layer] at h
    split at h
    · exact runFuncCFG_nla hc (hW.le _ _ _ _ _ h) hm
    · exact layer_nla hW hc fs s a m r h hm

/-- `pg_alloc` and the kernels of `K`; a failure elsewhere. -/
def baseOracle (K : CallOracle) : CallOracle := fun s =>
  if s = sym "pg_alloc" then pgAlloc else
  if s ∈ kernelNames.map sym then K s else fun _ _ => .fail none

theorem baseOracle_nla {K : CallOracle} (hK : KernelNLA K) :
    OracleNLA (baseOracle K) := by
  intro s a m r h hm
  unfold baseOracle at h
  split at h
  · exact pgAlloc_nla h hm
  · split at h
    · rename_i hs
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hs
      exact hK n hn a m r h hm
    · cases h

theorem baseOracle_alloc (K : CallOracle) : baseOracle K (sym "pg_alloc") = pgAlloc := by
  simp only [baseOracle, ite_true]

theorem baseOracle_kernel (K : CallOracle) {n : String} (h : n ∈ kernelNames)
    (h' : n ≠ "pg_alloc") : baseOracle K (sym n) = K (sym n) := by
  simp only [baseOracle, eq_false (sym_ne h'), ite_false]
  rw [ite_eq_left (List.mem_map.mpr ⟨n, h, rfl⟩)]

theorem baseOracle_other (K : CallOracle) {n : String} (h : n ∉ kernelNames)
    (h' : n ≠ "pg_alloc") : baseOracle K (sym n) = fun _ _ => .fail none := by
  simp only [baseOracle, eq_false (sym_ne h'), ite_false]
  rw [ite_eq_right]
  intro hm
  obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
  exact h (sym_inj he ▸ hk)

/-- The functions on limb arrays. -/
def limbFns : List MFunc :=
  [lenFn, limbsFn, natFn, incrFn, decrFn, cmpWordsFn, zeroFn, lowFn, div2Fn, clzFn]

/-- The functions that call `limbFns` and that entry points or `divLoopFn` call. -/
def midFns : List MFunc := [natCmpFn, limbsMulFn, shl1Fn, divWordFn, digitFn]

/-- The entry point that another entry point calls, and the digit loop of the division. -/
def mulFns : List MFunc := [mulFn, divLoopFn]

/-- The other entry points of the limb-arithmetic development to the division development. -/
def bigFns : List MFunc :=
  [addFn, subFn, eqFn, ltFn, leFn, ofWordFn "lean_big_usize_to_nat", ofWordFn "lean_big_uint64_to_nat",
    toWordFn "lean_uint8_of_big_nat" 8, toWordFn "lean_uint16_of_big_nat" 16,
    toWordFn "lean_uint32_of_big_nat" 32, toWord64Fn "lean_uint64_of_big_nat",
    toWord64Fn "lean_usize_of_big_nat", landFn, lorFn, xorFn, shiftrFn, ovfMulFn, powFn, shiftlFn,
    bigDivFn, bigModFn]

/-- The kernels and the functions on limb arrays. -/
def limbRuntime (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) : CallOracle :=
  layer W T F (baseOracle K) limbFns

/-- The levels below multiplication. -/
def midRuntime (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) : CallOracle :=
  layer W T F (limbRuntime W T F K) midFns

/-- The levels below the entry points of `bigFns`. -/
def lowRuntime (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) : CallOracle :=
  layer W T F (midRuntime W T F K) mulFns

/-- **The runtime**: the entry points, all in `mulFns` and `bigFns`, as VeIR functions; a symbol that is
    not of the runtime fails. -/
def bigRuntime (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) : CallOracle :=
  layer W T F (lowRuntime W T F K) bigFns

/-- **What the functions need of the kernels.** `mpn_cmp_ct` is not used. Every kernel may fail here:
    a check of the value it returns can be added (`Link.lean`), and a memory may leave no room for
    the stack frame of the linked code (`Bridge.lean`). -/
structure KernelRuns (E : CallOracle) : Prop where
  add : LinRun kAdd (E (sym addName))
  sub : LinRun kSub (E (sym subName))
  mul : MulRun (E (sym mulName))
  and : BitRun (· &&& ·) (E (sym andName))
  ior : BitRun (· ||| ·) (E (sym iorName))
  xor : BitRun (· ^^^ ·) (E (sym xorName))
  shift : ShiftRun (E (sym shiftName))

theorem KernelModels.runs {E : CallOracle} (h : KernelModels E) : KernelRuns E :=
  ⟨h.add.lin, h.sub.lin, h.mul.run, h.and.run, h.ior.run, h.xor.run, h.shift.run⟩

theorem lowRuntime_nla (hW : W.Ok) (T : MTy → TypeAttr) (F : Nat) {K : CallOracle}
    (hK : KernelNLA K) : OracleNLA (lowRuntime W T F K) :=
  layer_nla hW (layer_nla hW (layer_nla hW (baseOracle_nla hK) _) _) _

theorem bigRuntime_nla (hW : W.Ok) (T : MTy → TypeAttr) (F : Nat) {K : CallOracle}
    (hK : KernelNLA K) : OracleNLA (bigRuntime W T F K) :=
  layer_nla hW (lowRuntime_nla hW T F hK) _

/-- The symbols of `MulCalls`. -/
def callNames : List String :=
  ["pg_alloc", addName, subName, "pg_nat_len", "pg_nat_limbs", "pg_limbs_nat", "pg_limbs_incr",
    "pg_limbs_decr", "pg_limbs_zero", "pg_nat_low", mulName, andName, iorName, xorName, shiftName]

/-- `MulCalls` in a level above, whose functions have other names. -/
theorem MulCalls.up {c : CallOracle} (h : MulCalls c) (W : Wrapper) (T : MTy → TypeAttr) (F : Nat)
    {fs : List MFunc} (hf : ∀ n ∈ callNames, ∀ f ∈ fs, n ≠ f.name) :
    MulCalls (layer W T F c fs) := by
  have e : ∀ n ∈ callNames, layer W T F c fs (sym n) = c (sym n) := fun n hn =>
    layer_none W T F c (hf n hn)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a m; rw [e _ (by simp [callNames])]; exact h.limb.alloc a m
  · rw [e _ (by simp [callNames])]; exact h.limb.add
  · rw [e _ (by simp [callNames])]; exact h.limb.sub
  · rw [e _ (by simp [callNames])]; exact h.limb.len
  · rw [e _ (by simp [callNames])]; exact h.limb.limbs
  · rw [e _ (by simp [callNames])]; exact h.limb.nat
  · rw [e _ (by simp [callNames])]; exact h.limb.incr
  · rw [e _ (by simp [callNames])]; exact h.limb.decr
  · rw [e _ (by simp [callNames])]; exact h.zero
  · rw [e _ (by simp [callNames])]; exact h.low
  · rw [e _ (by simp [callNames])]; exact h.mul
  · rw [e _ (by simp [callNames])]; exact h.and
  · rw [e _ (by simp [callNames])]; exact h.ior
  · rw [e _ (by simp [callNames])]; exact h.xor
  · rw [e _ (by simp [callNames])]; exact h.shift

theorem limbFns_names : limbFns.Pairwise (fun f g => f.name ≠ g.name) := by decide
theorem midFns_names : midFns.Pairwise (fun f g => f.name ≠ g.name) := by decide
theorem mulFns_names : mulFns.Pairwise (fun f g => f.name ≠ g.name) := by decide
theorem bigFns_names : bigFns.Pairwise (fun f g => f.name ≠ g.name) := by decide

/-- The calls of the entry points meet the specifications of the functions below. -/
theorem lowRuntime_calls (hW : W.Ok) {T : MTy → TypeAttr} {sg : IntegerType.Signedness}
    {pa : LLVM.PointerType} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (hP : (T .ptr).val = .llvmPointerType pa) (F : Nat) {K : CallOracle}
    (hK : KernelRuns K) :
    MulCalls (lowRuntime W T F K) ∧ NatCmpSpec (lowRuntime W T F K (sym "pg_nat_cmp")) ∧
      LimbsMulSpec (lowRuntime W T F K (sym "pg_limbs_mul")) ∧
      NatFnAllN limbRep (lowRuntime W T F K (sym "lean_nat_big_mul")) (· * ·) ∧
      DivCalls (lowRuntime W T F K) := by
  have hb := baseOracle_alloc K
  -- a kernel or `pg_alloc` in the level of the limb functions
  have low : ∀ {n : String}, (∀ f ∈ limbFns, n ≠ f.name) →
      limbRuntime W T F K (sym n) = baseOracle K (sym n) := layer_none W T F _
  have ker : ∀ {n : String}, (∀ f ∈ limbFns, n ≠ f.name) → n ∈ kernelNames → n ≠ "pg_alloc" →
      limbRuntime W T F K (sym n) = K (sym n) := fun h1 h2 h3 => by
    rw [low h1, baseOracle_kernel K h2 h3]
  have fn : ∀ f ∈ limbFns, limbRuntime W T F K (sym f.name) =
      W f (runFuncCFG T (baseOracle K) F f) := fun f hf => layer_mem W T F _ limbFns_names hf
  have hC1 : MulCalls (limbRuntime W T F K) := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a m; rw [low (by decide), hb]
    · rw [ker (by decide) (by decide) (by decide)]; exact hK.add
    · rw [ker (by decide) (by decide) (by decide)]; exact hK.sub
    · exact fn lenFn (by simp [limbFns]) ▸ (lenFn_spec hT F).wrap hW
    · exact fn limbsFn (by simp [limbFns]) ▸ (limbsFn_spec hP F).wrap hW
    · exact fn natFn (by simp [limbFns]) ▸ (natFn_spec hT (fun a m => by rw [hb]) F).wrap hW
    · exact fn incrFn (by simp [limbFns]) ▸ (incrFn_spec hT F).wrap hW
    · exact fn decrFn (by simp [limbFns]) ▸ (decrFn_spec hT F).wrap hW
    · exact fn zeroFn (by simp [limbFns]) ▸ (zeroFn_spec F).wrap hW
    · exact fn lowFn (by simp [limbFns]) ▸ (lowFn_spec hT hP F).wrap hW
    · rw [ker (by decide) (by decide) (by decide)]; exact hK.mul
    · rw [ker (by decide) (by decide) (by decide)]; exact hK.and
    · rw [ker (by decide) (by decide) (by decide)]; exact hK.ior
    · rw [ker (by decide) (by decide) (by decide)]; exact hK.xor
    · rw [ker (by decide) (by decide) (by decide)]; exact hK.shift
  have hc : CmpWordsSpec (limbRuntime W T F K (sym "pg_limbs_cmp")) :=
    fn cmpWordsFn (by simp [limbFns]) ▸ (cmpWordsFn_spec hT F).wrap hW
  have hC2 : MulCalls (midRuntime W T F K) := hC1.up W T F (by decide)
  have h2 : Div2Spec (limbRuntime W T F K (sym "pg_div2")) :=
    fn div2Fn (by simp [limbFns]) ▸ (div2Fn_spec F).wrap hW
  have hZ : ClzSpec (limbRuntime W T F K (sym "pg_limb_clz")) :=
    fn clzFn (by simp [limbFns]) ▸ (clzFn_spec F).wrap hW
  have mid : ∀ f ∈ midFns, midRuntime W T F K (sym f.name) =
      W f (runFuncCFG T (limbRuntime W T F K) F f) := fun f hf => layer_mem W T F _ midFns_names hf
  have hN : NatCmpSpec (midRuntime W T F K (sym "pg_nat_cmp")) :=
    mid natCmpFn (by simp [midFns]) ▸ (natCmpFn_spec hT hP hc F).wrap hW
  have hL : LimbsMulSpec (midRuntime W T F K (sym "pg_limbs_mul")) :=
    mid limbsMulFn (by simp [midFns]) ▸ (limbsMulFn_spec hC1 F).wrap hW
  have hS : Shl1Spec (midRuntime W T F K (sym "pg_limbs_shl1")) :=
    mid shl1Fn (by simp [midFns]) ▸ (shl1Fn_spec hC1 F).wrap hW
  have hD : DivWordSpec (midRuntime W T F K (sym "pg_div_word")) :=
    mid divWordFn (by simp [midFns]) ▸ (divWordFn_spec hT h2 F).wrap hW
  have hG : DigitSpec (midRuntime W T F K (sym "pg_div_digit")) :=
    mid digitFn (by simp [midFns]) ▸ (digitFn_spec hT ⟨hC1, h2⟩ F).wrap hW
  have top : ∀ f ∈ mulFns, lowRuntime W T F K (sym f.name) =
      W f (runFuncCFG T (midRuntime W T F K) F f) := fun f hf => layer_mem W T F _ mulFns_names hf
  -- a function of a lower level
  have up : ∀ {n : String}, (∀ f ∈ mulFns, n ≠ f.name) →
      lowRuntime W T F K (sym n) = midRuntime W T F K (sym n) := layer_none W T F _
  have up' : ∀ {n : String}, (∀ f ∈ midFns, n ≠ f.name) →
      midRuntime W T F K (sym n) = limbRuntime W T F K (sym n) := layer_none W T F _
  have hC3 : MulCalls (lowRuntime W T F K) := hC2.up W T F (by decide)
  refine ⟨hC3, by rw [up (by decide)]; exact hN, by rw [up (by decide)]; exact hL,
    top mulFn (by simp [mulFns]) ▸ (mulFn_all hC2 hL F).wrap hW, ⟨hC3, ?_, ?_, ?_, ?_⟩⟩
  · rw [up (by decide)]; exact hD
  · rw [up (by decide), up' (by decide)]; exact hZ
  · rw [up (by decide)]; exact hS
  · exact top divLoopFn (by simp [mulFns]) ▸ (divLoopFn_spec hG F).wrap hW

/-- A symbol without a function in the runtime fails. -/
theorem bigRuntime_other (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) {n : String}
    (h : ∀ f ∈ bigFns ++ (mulFns ++ (midFns ++ limbFns)), n ≠ f.name) (hk : n ∉ kernelNames)
    (ha : n ≠ "pg_alloc") : bigRuntime W T F K (sym n) = fun _ _ => .fail none := by
  unfold bigRuntime lowRuntime midRuntime limbRuntime
  rw [layer_none _ _ _ _ fun f hf => h f (by simp [hf]),
    layer_none _ _ _ _ fun f hf => h f (by simp [hf]),
    layer_none _ _ _ _ fun f hf => h f (by simp [hf]),
    layer_none _ _ _ _ fun f hf => h f (by simp [hf]), baseOracle_other K hk ha]

/-- The runtime has no function for a kernel of `natKernels`. -/
theorem bigRuntime_kernels : ∀ e ∈ natKernels, (∀ f ∈ bigFns ++ (mulFns ++ (midFns ++ limbFns)), e.sym ≠ f.name) ∧
    e.sym ∉ kernelNames ∧ e.sym ≠ "pg_alloc" := by decide +kernel

/-- **The runtime meets `RtModelsNLA limbRep`**, over `KernelModels` (`KernelModels.runs`): 22
    entry points by VeIR functions, run by the plain `runFuncCFG` at every fuel. The entries `Nat.gcd`,
    `Nat.log2` and the kernels of `calls` hold because their symbols fail here; `fullRuntime` has functions
    for the first two. -/
theorem bigRuntime_models (hW : W.Ok) {T : MTy → TypeAttr}
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (F : Nat)
    {K : CallOracle} (hK : KernelRuns K) (hKn : KernelNLA K) :
    RtModelsNLA limbRep (bigRuntime W T F K) := by
  obtain ⟨sg, hT⟩ := hTi 64
  obtain ⟨pa, hP⟩ := id hTp
  obtain ⟨hC, hN, hL, hM, hV⟩ := lowRuntime_calls hW hT hP F hK
  have hMn := lowRuntime_nla hW T F hKn
  have fn : ∀ f ∈ bigFns, bigRuntime W T F K (sym f.name) =
      W f (runFuncCFG T (lowRuntime W T F K) F f) := fun f hf => layer_mem W T F _ bigFns_names hf
  refine rtModelsNLA_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, natCalls_cases (natFnNN_two.mpr ?_) (natFnNN_two.mpr ?_) (natFnNN_fail ?_) (natFnNN_fail ?_)
      fun e he => natFnNN_fail fun a m => ⟨none, by
        obtain ⟨h1, h2, h3⟩ := bigRuntime_kernels e he
        rw [bigRuntime_other W T F K h1 h2 h3]⟩⟩
  · exact fn addFn (by simp [bigFns]) ▸ (addFn_spec hC.limb F).wrap hW
  · exact fn subFn (by simp [bigFns]) ▸ (subFn_spec hC.limb F).wrap hW
  · unfold bigRuntime
    rw [layer_none _ _ _ _ (by decide)]; exact hM.fn2
  · exact fn bigDivFn (by simp [bigFns]) ▸ (bigDivFn_spec hT hV F).wrap hW
  · exact fn bigModFn (by simp [bigFns]) ▸ (bigModFn_spec hT hV F).wrap hW
  · exact fn landFn (by simp [bigFns]) ▸ (landFn_spec hC F).wrap hW
  · exact fn lorFn (by simp [bigFns]) ▸ (lorFn_spec hC F).wrap hW
  · exact fn xorFn (by simp [bigFns]) ▸ (xorFn_spec hC F).wrap hW
  · exact fn shiftrFn (by simp [bigFns]) ▸ (shiftrFn_spec hC F).wrap hW
  · exact fn eqFn (by simp [bigFns]) ▸ (eqFn_spec hN F).wrap hW
  · exact fn ltFn (by simp [bigFns]) ▸ (ltFn_spec hN F).wrap hW
  · exact fn leFn (by simp [bigFns]) ▸ (leFn_spec hN F).wrap hW
  · exact fn ovfMulFn (by simp [bigFns]) ▸ (ovfMulFn_spec hC hL F).wrap hW
  · exact fn (ofWordFn "lean_big_usize_to_nat") (by simp [bigFns]) ▸
      (ofWord_modelN hC.limb.alloc F _).wrap hW
  · exact fn (ofWordFn "lean_big_uint64_to_nat") (by simp [bigFns]) ▸
      (ofWord_modelN hC.limb.alloc F _).wrap hW
  · exact fn (toWordFn "lean_uint8_of_big_nat" 8) (by simp [bigFns]) ▸
      (toWord_modelN hTi hTp F _ (by decide)).wrap hW
  · exact fn (toWordFn "lean_uint16_of_big_nat" 16) (by simp [bigFns]) ▸
      (toWord_modelN hTi hTp F _ (by decide)).wrap hW
  · exact fn (toWordFn "lean_uint32_of_big_nat" 32) (by simp [bigFns]) ▸
      (toWord_modelN hTi hTp F _ (by decide)).wrap hW
  · exact fn (toWord64Fn "lean_uint64_of_big_nat") (by simp [bigFns]) ▸
      (toWord64_modelN hTi hTp F _).wrap hW
  · exact fn (toWord64Fn "lean_usize_of_big_nat") (by simp [bigFns]) ▸
      (toWord64_modelN hTi hTp F _).wrap hW
  · exact fn powFn (by simp [bigFns]) ▸
      (powFn_spec hC hM (fun a m r h hn => (hMn _ a m r h hn).1) F).wrap hW
  · exact fn shiftlFn (by simp [bigFns]) ▸ (shiftlFn_spec hC F).wrap hW
  · rw [bigRuntime_other W T F K (by decide) (by decide) (by decide)]
    exact fun _ _ => ⟨none, rfl⟩
  · rw [bigRuntime_other W T F K (by decide) (by decide) (by decide)]
    exact fun _ _ => ⟨none, rfl⟩

/-- **`RuntimeSpecNLA` for the runtime of VeIR functions**: the premise of the main theorems. -/
theorem bigRuntime_spec (hW : W.Ok) {T : MTy → TypeAttr}
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (F : Nat)
    {K : CallOracle} (hK : KernelRuns K) (hKn : KernelNLA K) {ps : List Lean.Name}
    (h64 : (∃ g ∈ ps, g ∈ usizePrims) → System.Platform.numBits = 64) :
    RuntimeSpecNLA limbRep (bigRuntime W T F K) ps :=
  ⟨h64, bigRuntime_models hW hTi hTp F hK hKn, (bigRuntime_nla hW T F hKn).rt⟩

/-! ## `lean_nat_gcd` and `lean_nat_log2` -/

/-- The two entry points above `bigFns`. `gcdFn` calls an entry point of `bigFns`. -/
def glFns : List MFunc := [log2Fn, gcdFn]

/-- **The runtime with all 24 entry points of `rtNames`.** -/
def fullRuntime (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) : CallOracle :=
  layer W T F (bigRuntime W T F K) glFns

theorem glFns_names : glFns.Pairwise (fun f g => f.name ≠ g.name) := by decide

theorem fullRuntime_nla (hW : W.Ok) (T : MTy → TypeAttr) (F : Nat) {K : CallOracle}
    (hK : KernelNLA K) : OracleNLA (fullRuntime W T F K) :=
  layer_nla hW (bigRuntime_nla hW T F hK) _

/-- **The models of `gcd` and `log2`**, over the kernels, at every fuel. -/
theorem fullRuntime_gl (hW : W.Ok) {T : MTy → TypeAttr}
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (F : Nat)
    {K : CallOracle} (hK : KernelRuns K) (hKn : KernelNLA K) :
    NatFnAllN limbRep (fullRuntime W T F K (sym "lean_nat_gcd")) Nat.gcd ∧
      NatFnAll1N limbRep (fullRuntime W T F K (sym "lean_nat_log2")) Nat.log2 := by
  obtain ⟨sg, hT⟩ := hTi 64
  obtain ⟨pa, hP⟩ := hTp
  obtain ⟨hC, -, -, -, hV⟩ := lowRuntime_calls hW hT hP F hK
  have hC' : MulCalls (bigRuntime W T F K) := hC.up W T F (by decide)
  have hZ : ClzSpec (bigRuntime W T F K (sym "pg_limb_clz")) := by
    unfold bigRuntime; rw [layer_none _ _ _ _ (by decide)]; exact hV.clz
  have hm : bigRuntime W T F K (sym "lean_nat_big_mod") =
      W bigModFn (runFuncCFG T (lowRuntime W T F K) F bigModFn) :=
    layer_mem W T F (lowRuntime W T F K) bigFns_names (f := bigModFn) (by simp [bigFns])
  have hM : NatFnAllN limbRep (bigRuntime W T F K (sym "lean_nat_big_mod")) (· % ·) := by
    rw [hm]; exact (divModFn_all hT hV _ false F).wrap hW
  have fn : ∀ f ∈ glFns, fullRuntime W T F K (sym f.name) =
      W f (runFuncCFG T (bigRuntime W T F K) F f) := fun f hf => layer_mem W T F _ glFns_names hf
  refine ⟨?_, ?_⟩
  · exact fn gcdFn (by simp [glFns]) ▸
      (gcdFn_spec hM (fun a m r h hn => (bigRuntime_nla hW T F hKn _ a m r h hn).1) F).wrap hW
  · exact fn log2Fn (by simp [glFns]) ▸ (log2Fn_spec hT hP hC' hZ F).wrap hW

/-- **The runtime with all entry points meets `RtModelsNLA limbRep`**: each of the 24 functions of Lean's
    runtime by a VeIR function; at the symbols of `natKernels` it fails. -/
theorem fullRuntime_models (hW : W.Ok) {T : MTy → TypeAttr}
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (F : Nat)
    {K : CallOracle} (hK : KernelRuns K) (hKn : KernelNLA K) :
    RtModelsNLA limbRep (fullRuntime W T F K) := by
  have h := rtModelsNLA_iff.mp (bigRuntime_models hW hTi hTp F hK hKn)
  obtain ⟨hg, hl⟩ := fullRuntime_gl hW hTi hTp F hK hKn
  have e : ∀ {n : String}, (∀ f ∈ glFns, n ≠ f.name) →
      fullRuntime W T F K (sym n) = bigRuntime W T F K (sym n) := layer_none W T F _
  refine rtModelsNLA_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, natCalls_cases (natFnNN_two.mpr ?_) (natFnNN_two.mpr ?_) (natFnNN_two.mpr hg) (natFnNN_one.mpr hl)
      fun k hk => by
        rw [e ((show ∀ k ∈ natKernels, ∀ f ∈ glFns, k.sym ≠ f.name by decide +kernel) k hk)]
        exact h.calls k (List.mem_of_mem_drop hk)⟩
  all_goals rw [e (by decide)]
  all_goals first
    | exact h.add | exact h.sub | exact h.mul | exact h.div | exact h.mod | exact h.land
    | exact h.lor | exact h.xor | exact h.shiftr | exact h.eq | exact h.lt | exact h.le
    | exact h.overflowMul | exact h.usizeToNat | exact h.uint64ToNat | exact h.uint8OfNat
    | exact h.uint16OfNat | exact h.uint32OfNat | exact h.uint64OfNat | exact h.usizeOfNat
    | exact h.pow | exact h.shiftl

/-- `RuntimeSpecNLA` for the runtime with all entry points. -/
theorem fullRuntime_spec (hW : W.Ok) {T : MTy → TypeAttr}
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (F : Nat)
    {K : CallOracle} (hK : KernelRuns K) (hKn : KernelNLA K) {ps : List Lean.Name}
    (h64 : (∃ g ∈ ps, g ∈ usizePrims) → System.Platform.numBits = 64) :
    RuntimeSpecNLA limbRep (fullRuntime W T F K) ps :=
  ⟨h64, fullRuntime_models hW hTi hTp F hK hKn, (fullRuntime_nla hW T F hKn).rt⟩

/-! ## The premises are met -/

theorem mkObj_nla {m : MemoryState} {ls : List Nat} {r : MemoryState × Pointer}
    (h : mkObj m ls = .ok r) (hm : NLA m) : NLA r.1 ∧ r.1.depth = m.depth := by
  unfold mkObj at h
  obtain ⟨⟨m1, p⟩, h1, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m2, h2, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m3, h3, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m4, h4, h⟩ := Interp.bind_eq_ok h
  obtain ⟨⟨m5, d⟩, h5, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m6, h6, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m7, h7, h⟩ := Interp.bind_eq_ok h
  cases h
  obtain ⟨n1, d1⟩ := allocNone_nla hm h1
  obtain ⟨n2, d2⟩ := llvmStore_nla n1 h2
  obtain ⟨n3, d3⟩ := llvmStore_nla n2 h3
  obtain ⟨n4, d4⟩ := llvmStore_nla n3 h4
  obtain ⟨n5, d5⟩ := allocNone_nla n4 h5
  obtain ⟨o6, d6⟩ := storeLimbs_keeps h6
  obtain ⟨n7, d7⟩ := llvmStore_nla (n5.of_objects o6 d6) h7
  exact ⟨n7, d7.trans (d6.trans (d5.trans (d4.trans (d3.trans (d2.trans d1)))))⟩

theorem retNat_nla {m : MemoryState} {ls : List Nat} {r : MemoryState × Array RuntimeValue}
    (h : retNat m ls = .ok r) (hm : NLA m) : NLA r.1 ∧ r.1.depth = m.depth := by
  unfold retNat at h
  split at h
  · cases h; exact ⟨hm, rfl⟩
  · split at h
    · obtain ⟨⟨m1, p⟩, h1, h2⟩ := Interp.bind_eq_ok h
      cases h2; exact mkObj_nla h1 hm
    · cases h

/-- The oracle of the limb-arithmetic development keeps `NLA` and the depth. -/
theorem glueOracle_nla : OracleNLA glueOracle := by
  intro s a m r h hm
  have key : ∀ e ∈ glueTable, ∀ r, e.2 a m = .ok r → NLA r.1 ∧ r.1.depth = m.depth := by
    intro e he r h
    have n1 : ∀ g, natExt g a m = .ok r → NLA r.1 ∧ r.1.depth = m.depth := fun g h => by
      unfold natExt at h; split at h
      · exact retNat_nla h hm
      · cases h
    have n1' : ∀ g, natExt1 g a m = .ok r → NLA r.1 ∧ r.1.depth = m.depth := fun g h => by
      unfold natExt1 at h; split at h
      · exact retNat_nla h hm
      · cases h
    have n2 : ∀ g, cmpExt g a m = .ok r → NLA r.1 ∧ r.1.depth = m.depth := fun g h => by
      unfold cmpExt at h; split at h
      · cases h; exact ⟨hm, rfl⟩
      · cases h
    have n3 : ∀ g, ofWordExt g a m = .ok r → NLA r.1 ∧ r.1.depth = m.depth := fun g h => by
      unfold ofWordExt at h; split at h
      · exact retNat_nla h hm
      · cases h
    have n4 : ∀ g, ovfMulExt g a m = .ok r → NLA r.1 ∧ r.1.depth = m.depth := fun g h => by
      unfold ovfMulExt at h; split at h
      · exact retNat_nla h hm
      · cases h
    have n5 : ∀ w g, toWordExt w g a m = .ok r → NLA r.1 ∧ r.1.depth = m.depth := fun w g h => by
      unfold toWordExt at h; split at h
      · cases h; exact ⟨hm, rfl⟩
      · cases h
    have n6 : ∀ g, natExtN g a m = .ok r → NLA r.1 ∧ r.1.depth = m.depth := fun g h => by
      unfold natExtN at h; split at h
      · exact retNat_nla h hm
      · cases h
    rcases List.mem_append.mp he with he | he
    · obtain ⟨A, -, rfl⟩ := List.mem_map.mp he
      exact n6 _ h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only at h
    all_goals first
      | exact n1 _ h | exact n1' _ h | exact n2 _ h | exact n3 _ h | exact n4 _ h | exact n5 _ _ h
  unfold glueOracle at h
  generalize hf : glueTable.find? (fun e => sym e.1 == s) = o at h
  cases o with
  | some e => exact key e (List.mem_of_find?_eq_some hf) r h
  | none => cases h

/-- **The new specification is satisfiable with VeIR functions**: the 22 entry points of `bigRuntime` run by
    `runFuncCFG`, the kernels by `kernelOracle` (`gcd` and `log2` fail there; `fullRuntime_exists`
    has all 24). -/
theorem bigRuntime_exists {T : MTy → TypeAttr}
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (F : Nat)
    {ps : List Lean.Name} (h64 : (∃ g ∈ ps, g ∈ usizePrims) → System.Platform.numBits = 64) :
    RuntimeSpecNLA limbRep (bigRuntime plainRun T F kernelOracle) ps :=
  bigRuntime_spec plainRun_ok hTi hTp F kernelOracle_models.runs kernelOracle_nla h64

/-- As `bigRuntime_exists`, for all 24 entry points. -/
theorem fullRuntime_exists {T : MTy → TypeAttr}
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (F : Nat)
    {ps : List Lean.Name} (h64 : (∃ g ∈ ps, g ∈ usizePrims) → System.Platform.numBits = 64) :
    RuntimeSpecNLA limbRep (fullRuntime plainRun T F kernelOracle) ps :=
  fullRuntime_spec plainRun_ok hTi hTp F kernelOracle_models.runs kernelOracle_nla h64

end PureVeir.Proof.Mpn
