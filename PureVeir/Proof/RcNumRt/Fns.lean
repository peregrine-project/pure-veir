module

public import PureVeir.Proof.RcNumRt.Code
public import PureVeir.Proof.Prim.NumStub

/-!
# The function lists of the number runtime with counts

`cntRuntime W T F K` is the runtime: the functions of `RcNumRt/Code.lean`, and for every primitive on arrays of words
(`arrCalls`) its stub (`Prim/NumStub.lean`), over the kernels of `K`, `pg_alloc` and `pg_free`.

A module that contains this runtime refers to the symbols `arrKernels`, whether or not its program calls them.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Cnt

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof

/-- The symbols of the kernels on arrays. -/
def arrKernels : List String := arrCalls.map (·.kernel)

/-- `pg_free`, `pg_alloc` and the kernels of `K`; a failure elsewhere. -/
def baseOracleC (K : CallOracle) : CallOracle := fun s =>
  if s = sym "pg_free" then pgFreeModel else if s ∈ arrKernels.map sym then K s else baseOracle K s

def limbFnsC : List MFunc :=
  [lenFn, limbsFn, natFnC, incrFn, decrFn, cmpWordsFn, zeroFn, lowFn, div2Fn, clzFn, freeBigFn, Prim.Arr.checkFn]
/-- The size in words from which `pg_limbs_mul` and `pg_kara` cut the operands. No theorem depends on the value, but for
    `16 ≤ karaCut ≤ 2^56`. Measured on AArch64: 24 and 32 are the best, 24 by 0.7 %. -/
def karaCut : Nat := 24
/-- The size in words of the shorter operand from which `pg_limbs_mul` takes the product by three primes. No theorem depends on the
    value, but for `fftCut ≤ 2^56`. Not yet measured with these functions. -/
def fftCut : Nat := 256
/-- The product by pieces, and the product by three primes. `pg_kara` calls itself. -/
def recFnsC : List MFunc := [foldFn, karaFn karaCut, mulLongFn karaCut] ++ Fft.fftFnsC
def midFnsC : List MFunc := [natCmpFn, limbsMulFnK karaCut fftCut, shl1Fn, divWordFn, digitFn, numDropFn]
def mulFnsC : List MFunc := [mulFnC, divLoopFn]
def bigFnsC : List MFunc :=
  [addFn, subFnC, eqFn, ltFn, leFn, ofWordFnC, ovfMulFnC, powFnC, shiftlFn, bigDivFnC, bigModFnC, shiftrFnC,
    landFn, lorFn, xorFn, log2Fn] ++ arrCalls.map Prim.Arr.stubFn

/-- The entry points that call entry points of `bigFnsC`. -/
def glFnsC : List MFunc := [gcdFnC]

/-- The functions of the runtime. -/
def cntFns : List MFunc := limbFnsC ++ (recFnsC ++ (midFnsC ++ (mulFnsC ++ (bigFnsC ++ glFnsC))))

def limbRuntimeC (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) : CallOracle :=
  layer W T F (baseOracleC K) limbFnsC
/-- `n` calls of `recFnsC` inside each other; a deeper call fails. -/
def recRuntimeC (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) : Nat → CallOracle
  | 0 => limbRuntimeC W T F K
  | n + 1 => layer W T F (recRuntimeC W T F K n) recFnsC
/-- The fuel `F` also bounds the depth of the recursion. -/
def midRuntimeC (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) : CallOracle :=
  layer W T F (recRuntimeC W T F K F) midFnsC
def lowRuntimeC (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) : CallOracle :=
  layer W T F (midRuntimeC W T F K) mulFnsC

/-- The levels below `lean_nat_gcd`. -/
def bigRuntimeC (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) : CallOracle :=
  layer W T F (lowRuntimeC W T F K) bigFnsC

/-- **The runtime with counted numbers**: the entry points of `RtCnt`, and `pg_free_big`. -/
def cntRuntime (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) : CallOracle :=
  layer W T F (bigRuntimeC W T F K) glFnsC

/-- What holds of the limb runtime and passes through a layer of `recFnsC` holds at every depth. -/
theorem recRuntimeC_ind {W : Wrapper} {T : MTy → TypeAttr} {F : Nat} {K : CallOracle} {P : CallOracle → Prop}
    (h0 : P (limbRuntimeC W T F K)) (hs : ∀ c, P c → P (layer W T F c recFnsC)) : ∀ n, P (recRuntimeC W T F K n)
  | 0 => h0
  | n + 1 => hs _ (recRuntimeC_ind h0 hs n)

/-- A name that is not in `recFnsC` goes to the limb runtime. -/
theorem recRuntimeC_none (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (K : CallOracle) {s : String}
    (h : ∀ f ∈ recFnsC, s ≠ f.name) (n : Nat) : recRuntimeC W T F K n (sym s) = limbRuntimeC W T F K (sym s) :=
  recRuntimeC_ind (P := fun c => c (sym s) = limbRuntimeC W T F K (sym s)) rfl
    (fun c hc => (layer_none W T F c h).trans hc) n

theorem limbFnsC_names : limbFnsC.Pairwise (fun f g => f.name ≠ g.name) := by decide
theorem recFnsC_names : recFnsC.Pairwise (fun f g => f.name ≠ g.name) := by decide +kernel
theorem midFnsC_names : midFnsC.Pairwise (fun f g => f.name ≠ g.name) := by decide
theorem mulFnsC_names : mulFnsC.Pairwise (fun f g => f.name ≠ g.name) := by decide
theorem bigFnsC_names : bigFnsC.Pairwise (fun f g => f.name ≠ g.name) := by decide
theorem glFnsC_names : glFnsC.Pairwise (fun f g => f.name ≠ g.name) := by decide

/-- Every entry has a signature for which `stubFn_spec` holds. -/
theorem arrCalls_ok : ∀ A ∈ arrCalls, Prim.Arr.okB A = true := by decide

/-- **The contracts of the kernels on arrays**: `KernelSpec` at the signature of each entry, on the memories of a run. -/
def ArrRuns (K : CallOracle) : Prop :=
  ∀ A ∈ arrCalls, (Prim.Arr.sigOf A).KernelSpec A.kernel (Prim.Arr.domOf A) (Prim.Arr.funOf A) (guardOracle K)

end PureVeir.Proof.Mpn.Cnt
