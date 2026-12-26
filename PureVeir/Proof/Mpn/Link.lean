module

public import PureVeir.Proof.Mpn.Runtime
public import PureVeir.Proof.ShapesA
import all Veir.Interpreter.Memory

/-!
# The runtime of VeIR functions inside a module

`pure_veir_correctNSR_ofModule` (`GuardMain.lean`) takes a runtime `E` with `RuntimeSpecNLA limbRep E`
and `RtLe E (interpretSym M)`: its results are results of the module `M`. Here both are proved for
the functions of `runFns` when `M` contains them.

* `funcShapedA_sound'`: the shape check `funcShapedA` is sound for a function without an indirect
  call, at every table of result types. (`funcShapedA_sound` asks that every callee returns a
  pointer, which only the indirect call needs.)
* `checkedRun T`: the runs whose arguments and results have the declared types; the link
  `FuncLinkMask` speaks of these.
* `moduleRuntime M T F`: `bigRuntime` with the kernels taken from `M`.
  `moduleRuntime_spec` and `moduleRuntime_le` are the two premises.
* `pure_veir_correctNSR_runtime`: the main theorem. What it assumes of the runtime is a statement on
  `M` alone: the shapes of the functions (decidable, evaluated in `LinkCheck.lean`), `pg_alloc` and
  the kernels (`KernelRuns`, `KernelNLA`). It assumes nothing of an entry point.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof Lean Lean.Compiler.LCNF

variable {vctx : WfIRContext OpCode}

/-! ## Shapes of functions without an indirect call -/

def noInd : MOp → Bool
  | .callInd .. => false
  | _ => true

theorem opShapedA_sound' {T : MTy → TypeAttr} {ty : ByteArray → Option MTy} {vm : VMap}
    {o : OperationPtr} {c : CallOracle} (hc : OracleConforms T ty c) :
    ∀ {mop : MOp}, noInd mop = true → opShapedA (vctx := vctx) T ty vm o mop = true →
      OpShaped (vctx := vctx) T c vm o mop
  | .gepDyn r b i, _, h => by
    simp only [opShapedA, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    exact .gepDyn h1 (resultIsB_sound h2) (operandsB_sound h3) h4 (isPtrTyB_sound h5) h6 h7
  | .alloca r n, _, h => by
    simp only [opShapedA, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact .alloca h1 (resultIsB_sound h2) (operandsB_sound h3) h4 (isPtrTyB_sound h5) h6
  | .memcpy d s n, _, h => by
    simp only [opShapedA, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .memcpy h.1.1 h.1.2 (operandsB_sound h.2)
  | .callInd .., hn, _ => by cases hn
  | .const .., _, h => opShapedB_sound hc h
  | .binop .., _, h => opShapedB_sound hc h
  | .icmp .., _, h => opShapedB_sound hc h
  | .cast .., _, h => opShapedB_sound hc h
  | .gep .., _, h => opShapedB_sound hc h
  | .load .., _, h => opShapedB_sound hc h
  | .store .., _, h => opShapedB_sound hc h
  | .call .., _, h => opShapedB_sound hc h
  | .addressof .., _, h => opShapedB_sound hc h

theorem opsShapedA_sound' {T : MTy → TypeAttr} {ty : ByteArray → Option MTy} {vm : VMap}
    {ptr : String → Option BlockPtr} {c : CallOracle} (hc : OracleConforms T ty c) :
    ∀ (ops : List MOp) (o : OperationPtr) (term : MTerm), ops.all noInd = true →
      opsShapedA (vctx := vctx) T ty vm ptr o ops term = true →
      OpsShaped (vctx := vctx) T c vm ptr o ops term
  | [], o, term, _, h => by
    simp only [opsShapedA, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, termShapedB_sound h.2⟩
  | mop :: ops, o, term, hn, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hn
    simp only [opsShapedA] at h
    split at h
    · rename_i ho
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      split at h2
      · rename_i o' hn'
        exact ⟨ho, opShapedA_sound' hc hn.1 h1, o', hn', opsShapedA_sound' hc ops o' term hn.2 h2⟩
      · cases h2
    · cases h

/-- The function has no indirect call. -/
def noIndFn (fn : MFunc) : Bool := fn.blocks.all fun b => b.ops.toList.all noInd

theorem blocksShapedA_sound {T : MTy → TypeAttr} {ty : ByteArray → Option MTy} {vm : VMap}
    {ptr : String → Option BlockPtr} {bs : List MBlock}
    (hn : (bs.all fun b => b.ops.toList.all noInd) = true)
    (h : bs.all (blockShapedA (vctx := vctx) T ty vm ptr) = true) {c : CallOracle}
    (hc : OracleConforms T ty c) : BlocksShapedA (vctx := vctx) T c vm bs ptr := by
  intro l b hb
  have hmem : b ∈ bs := List.mem_of_find?_eq_some hb
  have hl : b.label = l := by
    have := List.find?_some hb; simpa using this
  have hn' := List.all_eq_true.mp hn b hmem
  have hb' := List.all_eq_true.mp h b hmem
  unfold blockShapedA at hb'
  rw [hl] at hb'
  split at hb'
  · rename_i β hβp
    split at hb'
    · rename_i hβ
      simp only [argsAreB, Bool.and_eq_true, decide_eq_true_eq] at hb'
      obtain ⟨⟨⟨ha1, ha2⟩, hnd⟩, hops⟩ := hb'
      refine ⟨β, hβp, hβ, ⟨ha1, ha2⟩, hnd, ?_⟩
      split at hops
      · rename_i o0 ho0; exact ⟨o0, ho0, opsShapedA_sound' hc _ _ _ hn' hops⟩
      · cases hops
    · cases hb'
  · cases hb'

/-- **Soundness of `funcShapedA`** for a function without an indirect call. -/
theorem funcShapedA_sound' {M : ModuleEnv vctx} {T : MTy → TypeAttr} {ty : ByteArray → Option MTy}
    {fn : MFunc} {L : List (String × ValuePtr)} {P : List (String × BlockPtr)}
    (hn : noIndFn fn = true) (h : funcShapedA M T ty fn L P = true) : FuncShapedC M T ty fn := by
  simp only [funcShapedA, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hnd, hbs⟩, hf⟩ := h
  split at hf
  · rename_i f hfs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨hreg, hb⟩ := hf
    split at hb
    · rename_i b0 more hbl
      split at hb
      · rename_i β0 hp0
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨⟨h0, hfirst⟩, hty⟩ := hb
        have hrel : ∀ m : MemoryState, RegsRel (vmL L) (fun _ => none)
            (⟨VariableState.empty vctx, { m with depth := m.depth + 1 }⟩ : InterpreterState vctx) :=
          fun _ _ _ hv => absurd hv (by simp)
        exact ⟨vmL L, ptrL P, f, b0, more, β0, vmL_inj hnd,
          fun c hc => blocksShapedA_sound hn hbs hc, hfs, hreg, hbl, hp0, h0, hfirst, hrel, hty⟩
      · cases hb
    · cases hb
  · cases hf

/-! ## Runs with checked types -/

open Classical in
/-- `f` with a failure for a result that does not have the type `t`. -/
noncomputable def checkRes (T : MTy → TypeAttr) (t : MTy) (f : Ext) : Ext := fun a m =>
  match f a m with
  | .ok (m', rs) => if RsConform T t rs then .ok (m', rs) else .fail none
  | x => x

theorem checkRes_ok {T : MTy → TypeAttr} {t : MTy} {f : Ext} {a : Array RuntimeValue}
    {m : MemoryState} {Q : MemoryState × Array RuntimeValue → Prop} (h : OkOrFail (f a m) Q) :
    OkOrFail (checkRes T t f a m) Q := by
  unfold checkRes
  rcases h with ⟨e, he⟩ | ⟨⟨m', rs⟩, he, hq⟩
  · exact .inl ⟨e, by rw [he]⟩
  · rw [he]; simp only
    split
    · exact .inr ⟨_, rfl, hq⟩
    · exact .inl ⟨none, rfl⟩

theorem checkRes_iff {T : MTy → TypeAttr} {t : MTy} {f : Ext} {a : Array RuntimeValue}
    {m : MemoryState} {r : MemoryState × Array RuntimeValue} :
    checkRes T t f a m = .ok r ↔ f a m = .ok r ∧ RsConform T t r.2 := by
  unfold checkRes
  constructor
  · intro h
    split at h
    · rename_i m' rs he
      split at h
      · rename_i hc; cases h; exact ⟨he, hc⟩
      · cases h
    · rename_i hne; exact absurd h (by intro h; exact hne r.1 r.2 h)
  · rintro ⟨h, hc⟩
    rw [h]; simp only
    rw [ite_eq_left hc]

open Classical in
/-- The run of `fn` on arguments of its parameter types, with a result of its result type. -/
noncomputable def checkedRun (T : MTy → TypeAttr) : Wrapper := fun fn f a m =>
  if ArgsFitM T fn a then checkRes T fn.ret f a m else .fail none

theorem checkedRun_iff {T : MTy → TypeAttr} {fn : MFunc} {f : Ext} {a : Array RuntimeValue}
    {m : MemoryState} {r : MemoryState × Array RuntimeValue} :
    checkedRun T fn f a m = .ok r ↔ ArgsFitM T fn a ∧ f a m = .ok r ∧ RsConform T fn.ret r.2 := by
  unfold checkedRun
  split
  · rename_i h; rw [checkRes_iff]; exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · rename_i h; exact ⟨(fun h' => by cases h'), fun h' => absurd h'.1 h⟩

theorem checkedRun_ok (T : MTy → TypeAttr) : (checkedRun T).Ok := by
  refine ⟨fun fn f a m Q h => ?_, fun fn f a m r h => (checkedRun_iff.mp h).2.1⟩
  unfold checkedRun
  split
  · exact checkRes_ok h
  · exact .inl ⟨none, rfl⟩

theorem rsConform_word {T : MTy → TypeAttr} {sg : IntegerType.Signedness}
    (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (n : Nat) :
    RsConform T (.i 64) #[argWord n] := by
  intro rv hrv
  simp only [List.mem_singleton] at hrv; subst hrv
  exact conforms_intT hT _

theorem AddModel.check {T : MTy → TypeAttr} {sg : IntegerType.Signedness}
    (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) {f : Ext} (h : AddModel f) :
    AddModel (checkRes T (.i 64) f) := by
  intro m rp ap bp as bs n hp
  obtain ⟨m', rs, cy, h1, h2⟩ := h m rp ap bp as bs n hp
  exact ⟨m', rs, cy, checkRes_iff.mpr ⟨h1, rsConform_word hT cy⟩, h2⟩

theorem SubModel.check {T : MTy → TypeAttr} {sg : IntegerType.Signedness}
    (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) {f : Ext} (h : SubModel f) :
    SubModel (checkRes T (.i 64) f) := by
  intro m rp ap bp as bs n hp
  obtain ⟨m', rs, bw, h1, h2⟩ := h m rp ap bp as bs n hp
  exact ⟨m', rs, bw, checkRes_iff.mpr ⟨h1, rsConform_word hT bw⟩, h2⟩

/-- The kernels with a check of the value they return. -/
theorem KernelRuns.check {T : MTy → TypeAttr} {E E' : CallOracle}
    (h : KernelRuns E) (hE : ∀ s, E' s = checkRes T (.i 64) (E s)) : KernelRuns E' where
  add := by rw [hE]; exact fun m rp ap bp as bs n hp => checkRes_ok (h.add m rp ap bp as bs n hp)
  sub := by rw [hE]; exact fun m rp ap bp as bs n hp => checkRes_ok (h.sub m rp ap bp as bs n hp)
  mul := by rw [hE]; exact fun m rp up vp us vs hp => checkRes_ok (h.mul m rp up vp us vs hp)
  and := by rw [hE]; exact fun m rp ap bp as bs n hp => checkRes_ok (h.and m rp ap bp as bs n hp)
  ior := by rw [hE]; exact fun m rp ap bp as bs n hp => checkRes_ok (h.ior m rp ap bp as bs n hp)
  xor := by rw [hE]; exact fun m rp ap bp as bs n hp => checkRes_ok (h.xor m rp ap bp as bs n hp)
  shift := by rw [hE]; exact fun m rp up us sh lo hp => checkRes_ok (h.shift m rp up us sh lo hp)

/-! ## The runtime of a module -/

/-- The functions of the runtime. -/
def runFns : List MFunc := limbFns ++ (midFns ++ (mulFns ++ bigFns))

/-- The result types of the callees of the runtime. -/
def bigTy (s : ByteArray) : Option MTy :=
  if s = sym "pg_alloc" then some .ptr else
  if s ∈ kernelNames.map sym then some (.i 64) else
  match runFns.find? (fun fn => sym fn.name == s) with
  | some fn => some fn.ret
  | none => rtTy s

/-- The kernels of `M`, with their result type. -/
noncomputable def moduleKernels (M : ModuleEnv vctx) (T : MTy → TypeAttr) : CallOracle :=
  fun s => checkRes T (.i 64) (interpretSym M s)

/-- **The runtime of the module `M`**: the functions of `runFns` by their model runs, the kernels
    by `M`. -/
noncomputable def moduleRuntime (M : ModuleEnv vctx) (T : MTy → TypeAttr) (F : Nat) : CallOracle :=
  bigRuntime (checkedRun T) T F (moduleKernels M T)

/-- **The runtime of `M` meets `RuntimeSpecNLA limbRep`.** -/
theorem moduleRuntime_spec {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hK : KernelRuns (interpretSym M))
    (hKn : KernelNLA (interpretSym M))
    {ps : List Name} (h64 : (∃ g ∈ ps, g ∈ usizePrims) → System.Platform.numBits = 64) (F : Nat) :
    RuntimeSpecNLA limbRep (moduleRuntime M T F) ps := by
  exact bigRuntime_spec (checkedRun_ok T) hint hptr F (hK.check fun _ => rfl)
    (fun n hn a m r h hm => hKn n hn a m r (checkRes_iff.mp h).1 hm) h64

/-! ## Its results are results of the module -/

theorem mask_of {M : ModuleEnv vctx} {T : MTy → TypeAttr} {ty : ByteArray → Option MTy} {s : ByteArray}
    {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : interpretSym M s a m = .ok r) (hc : ∀ t, ty s = some t → RsConform T t r.2) :
    maskOracle M T ty s a m = .ok r := by
  unfold maskOracle
  rw [h]; simp only
  rw [ite_eq_left hc]

theorem runFns_ret : ∀ f ∈ runFns, ∀ g ∈ runFns, f.name = g.name → f.ret = g.ret := by decide

theorem runFns_names : ∀ f ∈ runFns, f.name ≠ "pg_alloc" ∧ f.name ∉ kernelNames := by decide

theorem sym_mem {n : String} {l : List String} (h : sym n ∈ l.map sym) : n ∈ l := by
  obtain ⟨k, hk, he⟩ := List.mem_map.mp h
  exact sym_inj he ▸ hk

theorem bigTy_fn {fn : MFunc} (h : fn ∈ runFns) : bigTy (sym fn.name) = some fn.ret := by
  obtain ⟨h1, h2⟩ := runFns_names fn h
  unfold bigTy
  rw [ite_eq_right (sym_ne h1), ite_eq_right fun h' => h2 (sym_mem h')]
  split
  · rename_i g hg
    obtain ⟨hm, he⟩ := find?_some_mem hg
    simp only [beq_iff_eq] at he
    rw [runFns_ret g hm fn h (sym_inj he)]
  · rename_i hg
    exact absurd (List.find?_eq_none.mp hg fn h) (by simp)

/-- A level of functions of `M`, each with its result type in `bigTy`. -/
theorem layer_le_mask' {M : ModuleEnv vctx} {T : MTy → TypeAttr} {F : Nat} {c : CallOracle}
    (hc : OracleLe c (maskOracle M T bigTy)) :
    ∀ fs, (∀ fn ∈ fs, bigTy (sym fn.name) = some fn.ret ∧ FuncLinkMask M T bigTy fn) →
      OracleLe (layer (checkedRun T) T F c fs) (maskOracle M T bigTy)
  | [], _ => hc
  | f :: fs, hf => fun s a m r h => by
    simp only [layer] at h
    split at h
    · rename_i hs; subst hs
      obtain ⟨hty, hl⟩ := hf f (List.mem_cons_self ..)
      obtain ⟨hfit, hrun, hres⟩ := checkedRun_iff.mp h
      refine mask_of (hl a m F r hfit (runFuncCFG_le hc F f a m r hrun)) fun t ht => ?_
      rw [hty] at ht; cases ht; exact hres
    · exact layer_le_mask' hc fs (fun fn h => hf fn (List.mem_cons_of_mem _ h)) s a m r h

theorem layer_le_mask {M : ModuleEnv vctx} {T : MTy → TypeAttr} {F : Nat} {c : CallOracle}
    (hc : OracleLe c (maskOracle M T bigTy)) (fs : List MFunc)
    (hf : ∀ fn ∈ fs, fn ∈ runFns ∧ FuncLinkMask M T bigTy fn) :
    OracleLe (layer (checkedRun T) T F c fs) (maskOracle M T bigTy) :=
  layer_le_mask' hc fs fun fn h => ⟨bigTy_fn (hf fn h).1, (hf fn h).2⟩

/-- A result of the runtime is a result of the module, of the type in `bigTy`. -/
theorem moduleRuntime_le_mask {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hlink : ∀ fn ∈ runFns, FuncLinkMask M T bigTy fn) (F : Nat) :
    OracleLe (moduleRuntime M T F) (maskOracle M T bigTy) := by
  obtain ⟨pa, hP⟩ := hptr
  have hb : OracleLe (baseOracle (moduleKernels M T)) (maskOracle M T bigTy) := by
    intro s a m r h
    unfold baseOracle at h
    split at h
    · rename_i hs; subst hs
      refine mask_of ((halloc a m).trans h) fun t ht => ?_
      simp only [bigTy, ite_true, Option.some.injEq] at ht
      subst ht; exact pgAlloc_conforms hP h
    · rename_i hna
      split at h
      · rename_i hk
        obtain ⟨h1, h2⟩ := checkRes_iff.mp h
        refine mask_of h1 fun t ht => ?_
        rw [bigTy, ite_eq_right hna, ite_eq_left hk] at ht
        cases ht; exact h2
      · cases h
  have m1 : ∀ fn ∈ limbFns, fn ∈ runFns := fun fn h => by simp [runFns, h]
  have m2 : ∀ fn ∈ midFns, fn ∈ runFns := fun fn h => by simp [runFns, h]
  have m3 : ∀ fn ∈ mulFns, fn ∈ runFns := fun fn h => by simp [runFns, h]
  have m4 : ∀ fn ∈ bigFns, fn ∈ runFns := fun fn h => by simp [runFns, h]
  exact layer_le_mask (F := F) (layer_le_mask (F := F) (layer_le_mask (F := F)
    (layer_le_mask (F := F) hb limbFns fun fn h => ⟨m1 fn h, hlink fn (m1 fn h)⟩) midFns
    fun fn h => ⟨m2 fn h, hlink fn (m2 fn h)⟩) mulFns
    fun fn h => ⟨m3 fn h, hlink fn (m3 fn h)⟩) bigFns fun fn h => ⟨m4 fn h, hlink fn (m4 fn h)⟩

/-- **A result of the runtime is a result of the module.** -/
theorem moduleRuntime_le {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hlink : ∀ fn ∈ runFns, FuncLinkMask M T bigTy fn) (F : Nat) :
    OracleLe (moduleRuntime M T F) (interpretSym M) := fun s a m r h =>
  mask_oracleLe M T bigTy s a m r (moduleRuntime_le_mask hptr halloc hlink F s a m r h)

theorem runFns_noInd : ∀ fn ∈ runFns, noIndFn fn = true := by decide

/-- The shape check of the functions of the runtime in `M`. -/
def runtimeShapesB (M : ModuleEnv vctx) (T : MTy → TypeAttr) : Bool :=
  runFns.all fun fn => funcShapedA M T bigTy fn (vmList M fn) (ptrList M fn)

/-- The link of the functions of the runtime, from the shape check. -/
theorem runtime_link {M : ModuleEnv vctx} {T : MTy → TypeAttr} (h : runtimeShapesB M T = true) :
    ∀ fn ∈ runFns, FuncLinkMask M T bigTy fn := fun fn hf =>
  funcLinkMask_of_shaped (funcShapedA_sound' (runFns_noInd fn hf) (List.all_eq_true.mp h fn hf))

/-! ## The runtime with `lean_nat_gcd` and `lean_nat_log2` -/

/-- The runtime of `M` with all 24 entry points. -/
noncomputable def moduleFull (M : ModuleEnv vctx) (T : MTy → TypeAttr) (F : Nat) : CallOracle :=
  fullRuntime (checkedRun T) T F (moduleKernels M T)

/-- **It meets `RuntimeSpecNLA limbRep`.** -/
theorem moduleFull_spec {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hK : KernelRuns (interpretSym M))
    (hKn : KernelNLA (interpretSym M))
    {ps : List Name} (h64 : (∃ g ∈ ps, g ∈ usizePrims) → System.Platform.numBits = 64) (F : Nat) :
    RuntimeSpecNLA limbRep (moduleFull M T F) ps := by
  have h1 : KernelRuns (moduleKernels M T) := hK.check fun _ => rfl
  have h2 : KernelNLA (moduleKernels M T) := fun n hn a m r h hm =>
    hKn n hn a m r (checkRes_iff.mp h).1 hm
  exact fullRuntime_spec (checkedRun_ok T) hint hptr F h1 h2 h64

/-- The two functions have the result types of the emitter's declarations (`rtExterns`). -/
theorem glFns_ty : ∀ fn ∈ glFns, bigTy (sym fn.name) = some fn.ret := by decide +kernel

theorem glFns_noInd : ∀ fn ∈ glFns, noIndFn fn = true := by decide

/-- The shape check of the two functions in `M`. -/
def glShapesB (M : ModuleEnv vctx) (T : MTy → TypeAttr) : Bool :=
  glFns.all fun fn => funcShapedA M T bigTy fn (vmList M fn) (ptrList M fn)

/-- **Its results are results of the module.** -/
theorem moduleFull_le {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hrun : runtimeShapesB M T = true) (hgl : glShapesB M T = true) (F : Nat) :
    OracleLe (moduleFull M T F) (interpretSym M) := fun s a m r h =>
  mask_oracleLe M T bigTy s a m r
    (layer_le_mask' (moduleRuntime_le_mask hptr halloc (runtime_link hrun) F) glFns
      (fun fn hf => ⟨glFns_ty fn hf, funcLinkMask_of_shaped
        (funcShapedA_sound' (glFns_noInd fn hf) (List.all_eq_true.mp hgl fn hf))⟩) s a m r h)

/-! ## The main theorem -/

/-- **The main theorem for a module that contains the runtime's functions**: all 24 entry points are
    VeIR functions of `M`. Of the runtime it assumes the shapes `runtimeShapesB` and `glShapesB`,
    `pg_alloc`, and the kernels (`KernelModels.runs` gives `hK`); no entry point. -/
theorem pure_veir_correctNSR_runtime {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ds : List (Decl .impure)} {ns cs ps : List Name}
    {widths : List ((Name × Nat) × Nat)} (l F : Nat)
    (h64 : (∃ g ∈ ps, g ∈ usizePrims) → System.Platform.numBits = 64)
    (hrun : runtimeShapesB M T = true) (hgl : glShapesB M T = true)
    (hK : KernelRuns (interpretSym M))
    (hKn : KernelNLA (interpretSym M))
    (hfrag : InFragment (rtOfP ds widths) (IProg.ofDeclsP ds) ds = true)
    (hsrc : srcProgB ds = true)
    (hnames : namesP2 ds = true) (hnN : namesN ds = true) (hcs : closB ds cs = true)
    (har : arB ds = true) {ws : List Nat}
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hsh : shapesB M T (tyOfNP (fns2P (IProg.ofDeclsP ds) ds ns cs ps true) ws)
      (fns2P (IProg.ofDeclsP ds) ds ns cs ps true) = true)
    (hshN : funcShapedA M T tyPtrAll applyNFnLit (vmList M applyNFnLit) (ptrList M applyNFnLit) = true)
    (hshW : ws.all (fun j => funcShapedA M T tyPtrAll (applyWrapLit j) (vmList M (applyWrapLit j))
      (ptrList M (applyWrapLit j))) = true)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hb : (MemoryState.ofModule M l).nextBase < 2 ^ 64)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT (IProg.ofDeclsP ds) main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl (IProg.ofDeclsP ds) n main = .ok v) (k : Nat) :
    OkOrFail (knotCallNSE T (moduleFull M T F) (fns2P (IProg.ofDeclsP ds) ds ns cs ps true) ws k
        (sym (mangle (nameStr main))) #[] (MemoryState.ofModule M l))
      (fun r => Extends (MemoryState.ofModule M l) r.1 ∧ HeapInv r.1 ∧
        ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths limbRep) r.1 rt v rv) ∧
    ∀ r, knotCallNSE T (moduleFull M T F) (fns2P (IProg.ofDeclsP ds) ds ns cs ps true) ws k
        (sym (mangle (nameStr main))) #[] (MemoryState.ofModule M l) = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] (MemoryState.ofModule M l) = .ok r ∧
      Extends (MemoryState.ofModule M l) r.1 ∧ HeapInv r.1 ∧
        ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths limbRep) r.1 rt v rv :=
  pure_veir_correctNSR_ofModule l limbRep
    (moduleFull_spec hint hptr hK hKn h64 F)
    (fun n _ => moduleFull_le hptr halloc hrun hgl F (sym n))
    hfrag hsrc hnames hnN hcs har hptr hint hsh hshN hshW halloc hb hsig h k

end PureVeir.Proof.Mpn
