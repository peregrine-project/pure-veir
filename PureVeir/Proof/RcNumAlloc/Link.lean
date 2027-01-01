module

public import PureVeir.Proof.RcNumAlloc.Defs
import all Veir.Interpreter.Memory

/-!
# The runtime with its own allocator inside a module

`runFuncCFG_own`: a run of `ownFn f` is a run of `f` with the oracle at the new names. So the contracts of
`cntRuntime`, whose base answers `pg_alloc` by `pgAlloc`, hold for the functions of `ownFns` in a module whose
`pg_num_alloc` is `pgAlloc`, whatever its `pg_alloc` is.

* `moduleCnt_own_mask`, `moduleCnt_own`: a result of `moduleCnt M T F` is a result of the module `M`, at the new
  name of the symbol, from the shape check `ownShapesB`.
* `numMul_module`: the multiplication: at a product below `2^63` it fails, or it is VeIR's run of the module's
  function, the check `arMul` of the arena removes nothing, and only dead objects are new.
-/

@[expose] public section

namespace PureVeir.Proof.NumAlloc

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof.Arena
open PureVeir.Proof.RcLink PureVeir.Proof.Mpn.Cnt PureVeir.Proof.RcMain.Free.CntLink
open PureVeir.Proof.Mpn (Wrapper KernelRuns noInd noIndFn layer checkedRun checkedRun_iff checkRes_iff mask_of
  moduleKernels kernelNames baseOracle funcShapedA_sound')

/-! ## Runs with the new names -/

theorem ownSym_sym (f : String) : ownSym (sym f) = sym (ownName f) := by
  unfold ownSym ownName
  by_cases h1 : f = "pg_alloc"
  · subst h1; simp
  · rw [ite_eq_right (sym_ne h1), ite_eq_right h1]
    by_cases h2 : f = "pg_free"
    · subst h2; simp
    · rw [ite_eq_right (sym_ne h2), ite_eq_right h2]

variable {T : MTy → TypeAttr}

theorem execOp_own (c : CallOracle) (o : MOp) (ho : noInd o = true) (s : Regs × MemoryState) :
    execOp T c (ownOp o) s = execOp T (fun s => c (ownSym s)) o s := by
  obtain ⟨regs, m⟩ := s
  cases o with
  | call r t f args => simp only [ownOp, execOp, ownSym_sym]
  | callInd r t fp args => simp [noInd] at ho
  | const _ ty _ => cases ty <;> rfl
  | binop _ _ ty _ _ => cases ty <;> rfl
  | icmp _ _ ty _ _ => cases ty <;> rfl
  | cast _ _ _ _ _ => rfl
  | gep _ _ _ => rfl
  | gepDyn _ _ _ => rfl
  | load _ _ _ => rfl
  | store _ _ _ => rfl
  | addressof _ _ => rfl
  | alloca _ _ => rfl
  | memcpy _ _ _ => rfl

theorem execOps_own (c : CallOracle) : ∀ (os : List MOp), os.all noInd = true → ∀ s : Regs × MemoryState,
    execOps T c (os.map ownOp) s = execOps T (fun s => c (ownSym s)) os s
  | [], _, _ => rfl
  | o :: os, h, s => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, execOps_cons, execOps_cons, execOp_own c o h.1]
    congr 1; funext s'; exact execOps_own c os h.2 s'

theorem blockOf_own (bs : List MBlock) (l : String) :
    blockOf (bs.map ownBlock) l = (blockOf bs l).map ownBlock := by
  unfold blockOf; rw [List.find?_map]; rfl

theorem runFrom_own (c : CallOracle) {bs : List MBlock} (hb : ∀ b ∈ bs, b.ops.toList.all noInd = true) :
    ∀ (fuel : Nat) (ops : List MOp) (term : MTerm) (regs : Regs) (m : MemoryState), ops.all noInd = true →
      runFrom T c (bs.map ownBlock) fuel (ops.map ownOp) term regs m =
        runFrom T (fun s => c (ownSym s)) bs fuel ops term regs m
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, ops, term, regs, m, ho => by
    rw [runFrom_succ, runFrom_succ, execOps_own c ops ho]
    congr 1; funext s; congr 1; funext e
    cases e with
    | inl rv => rfl
    | inr la =>
      obtain ⟨l, as⟩ := la
      dsimp only
      rw [blockOf_own]
      cases hbl : blockOf bs l with
      | none => rfl
      | some b =>
        cases as.mapM (fun a => s.1 a.1) with
        | none => rfl
        | some vs =>
          simp only [Option.map_some]
          show (match bindInto s.1 b.args vs with | some regs' => _ | none => _) = _
          cases bindInto s.1 b.args vs with
          | none => rfl
          | some regs' =>
            have h := runFrom_own c hb fuel b.ops.toList b.term regs' s.2 (hb b (blockOf_mem hbl).1)
            simpa [ownBlock] using h

/-- **A run of the renamed function is a run of the function with the renamed oracle.** -/
theorem runFuncCFG_own (c : CallOracle) {fn : MFunc} (hn : noIndFn fn = true) (F : Nat)
    (a : Array RuntimeValue) (m : MemoryState) :
    runFuncCFG T c F (ownFn fn) a m = runFuncCFG T (fun s => c (ownSym s)) F fn a m := by
  have hb : ∀ b ∈ fn.blocks, b.ops.toList.all noInd = true := fun b h => List.all_eq_true.mp hn b h
  unfold runFuncCFG
  cases hbs : fn.blocks with
  | nil => simp only [ownFn, hbs, List.map_nil]
  | cons b rest =>
    have e : (ownFn fn).blocks = ownBlock b :: rest.map ownBlock := by simp only [ownFn, hbs, List.map_cons]
    rw [e]
    show (match bindArgs b.args a.toList with | some regs => _ | none => _) =
      (match bindArgs b.args a.toList with | some regs => _ | none => _)
    cases bindArgs b.args a.toList with
    | none => rfl
    | some regs =>
      have h := runFrom_own (T := T) c hb F b.ops.toList b.term regs { m with depth := m.depth + 1 }
        (hb b (by rw [hbs]; simp))
      rw [hbs] at h
      dsimp only
      rw [← h]
      simp [ownBlock]

/-! ## The runtime of the module -/

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}

/-- The results of `c` are typed results of the module at the new names. -/
def OwnLe (M : ModuleEnv vctx) (T : MTy → TypeAttr) (c : CallOracle) : Prop :=
  OracleLe c fun s => maskOracle M T ownTy (ownSym s)

theorem layer_own {F : Nat} {c : CallOracle} (hc : OwnLe M T c) :
    ∀ fs : List MFunc, (∀ fn ∈ fs, ownSym (sym fn.name) = sym fn.name ∧ ownTy (sym fn.name) = some fn.ret ∧
        noIndFn fn = true ∧ FuncLinkMask M T ownTy (ownFn fn)) →
      OwnLe M T (layer (checkedRun T) T F c fs)
  | [], _ => hc
  | f :: fs, hf => fun s a m r h => by
    simp only [layer] at h
    split at h
    · rename_i hs; subst hs
      obtain ⟨hnm, hty, hni, hl⟩ := hf f (List.mem_cons_self ..)
      obtain ⟨hfit, hrun, hres⟩ := checkedRun_iff.mp h
      show maskOracle M T ownTy (ownSym (sym f.name)) a m = .ok r
      rw [hnm]
      have h1 := runFuncCFG_le hc F f a m r hrun
      rw [← runFuncCFG_own _ hni] at h1
      refine mask_of (hl a m F r hfit h1) fun t ht => ?_
      rw [hty] at ht; cases ht; exact hres
    · exact layer_own hc fs (fun fn h => hf fn (List.mem_cons_of_mem _ h)) s a m r h

theorem ownFns_names : ∀ fn ∈ cntFns, ownName fn.name = fn.name := by decide
theorem ownFns_ty : ∀ fn ∈ cntFns, ownTy (sym fn.name) = some fn.ret := by decide +kernel
theorem ownFns_noInd : ∀ fn ∈ cntFns, noIndFn (ownFn fn) = true := by decide +kernel
theorem kernel_own : ∀ n ∈ kernelNames, ownName n = n ∧ n ≠ "pg_num_alloc" ∧ n ≠ "pg_num_free" ∧
    n ≠ "pg_alloc" ∧ n ≠ "pg_free" ∧ n ∉ arrKernels := by decide
theorem arr_own : ∀ n ∈ arrKernels, ownName n = n ∧ ownTy (sym n) = some (.i 64) := by decide +kernel

/-- **The results of the runtime are typed results of the module, at the new names.** -/
theorem moduleCnt_own_mask (hT : TOK T) (hN : NumHandlers M) (hR : ownShapesB M T = true) (F : Nat) :
    OwnLe M T (moduleCnt M T F) := by
  obtain ⟨pa, hP⟩ := hT.ptr
  have hb : OwnLe M T (baseOracleC (objK (cntKernels M T))) := by
    intro s a m r h
    unfold baseOracleC at h
    split at h
    · rename_i hs; subst hs
      show maskOracle M T ownTy (ownSym (sym "pg_free")) a m = .ok r
      rw [ownSym_sym]
      refine mask_of ((hN.free a m).trans h) fun t ht => ?_
      rw [show ownTy (sym (ownName "pg_free")) = some .ptr by decide +kernel] at ht
      cases ht; exact pgFree_conf hT h
    split at h
    · rename_i hk
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hk
      obtain ⟨k1, k2⟩ := arr_own n hn
      obtain ⟨h1, h2⟩ := checkRes_iff.mp (arrK_ok (objK_iff.mp h).1)
      show maskOracle M T ownTy (ownSym (sym n)) a m = .ok r
      rw [ownSym_sym, k1]
      refine mask_of h1 fun t ht => ?_
      rw [k2] at ht
      cases ht; exact h2
    · unfold baseOracle at h
      split at h
      · rename_i hs; subst hs
        show maskOracle M T ownTy (ownSym (sym "pg_alloc")) a m = .ok r
        rw [ownSym_sym]
        refine mask_of ((hN.alloc a m).trans h) fun t ht => ?_
        rw [show ownTy (sym (ownName "pg_alloc")) = some .ptr by decide +kernel] at ht
        cases ht; exact pgAlloc_conforms hP h
      · split at h
        · rename_i hk
          obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hk
          obtain ⟨k1, k2, k3, k4, k5, k6⟩ := kernel_own n hn
          obtain ⟨h1, h2⟩ := checkRes_iff.mp (arrK_ok (objK_iff.mp h).1)
          show maskOracle M T ownTy (ownSym (sym n)) a m = .ok r
          rw [ownSym_sym, k1]
          refine mask_of h1 fun t ht => ?_
          rw [ownTy, ite_eq_right (sym_ne k2), ite_eq_right (sym_ne k3), cntTy, ite_eq_right (sym_ne k4),
            ite_eq_right (sym_ne k5), ite_eq_right (not_arr k6), ite_eq_left hk] at ht
          cases ht; exact h2
        · cases h
  have hl : ∀ fn ∈ cntFns, ownSym (sym fn.name) = sym fn.name ∧ ownTy (sym fn.name) = some fn.ret ∧
      noIndFn fn = true ∧ FuncLinkMask M T ownTy (ownFn fn) := fun fn hf =>
    ⟨by rw [ownSym_sym, ownFns_names fn hf], ownFns_ty fn hf, cntFns_noInd fn hf, funcLinkMask_of_shaped
      (funcShapedA_sound' (ownFns_noInd fn hf)
        (List.all_eq_true.mp hR (ownFn fn) (List.mem_map_of_mem hf)))⟩
  exact layer_own (F := F) (layer_own (F := F) (layer_own (F := F) (layer_own (F := F)
    (recRuntimeC_ind (F := F) (P := fun c => OwnLe M T c)
      (layer_own (F := F) hb limbFnsC fun fn h => hl fn (by simp [cntFns, h]))
      (fun _ hc => layer_own (F := F) hc recFnsC fun fn h => hl fn (by simp [cntFns, h])) F) midFnsC
    fun fn h => hl fn (by simp [cntFns, h])) mulFnsC
    fun fn h => hl fn (by simp [cntFns, h])) bigFnsC fun fn h => hl fn (by simp [cntFns, h]))
    glFnsC fun fn h => hl fn (by simp [cntFns, h])

/-- **The results of the runtime are results of the module, at the new names.** -/
theorem moduleCnt_own (hT : TOK T) (hN : NumHandlers M) (hR : ownShapesB M T = true) (F : Nat)
    {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : moduleCnt M T F s a m = .ok r) : interpretSym M (ownSym s) a m = .ok r :=
  mask_oracleLe M T ownTy _ _ _ _ (moduleCnt_own_mask hT hN hR F _ _ _ _ h)

theorem ownSym_ovf : ownSym ovfSym = ovfSym := ownSym_sym _

/-- **The multiplication in a module with both allocators**: at a product below `2^63` the runtime fails at the
    fuel `F`, or its result is that of VeIR's run of the module's function, the arena's check `arMul` accepts it,
    and it is good: the box of the product, and only dead new objects. -/
theorem numMul_module (hT : TOK T) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (F : Nat) {m : MemoryState} {x y : BitVec 64} (hinv : HeapInv m)
    (hnla : NLA m) (hs : x.toNat * y.toNat < 2 ^ 63) :
    OkOrFail (numMul M T F #[.int 64 (.val x), .int 64 (.val y)] m) fun r =>
      interpretSym M (sym "lean_nat_overflow_mul") #[.int 64 (.val x), .int 64 (.val y)] m = .ok r ∧
      @arMul (ovfOf M) #[.int 64 (.val x), .int 64 (.val y)] m = .ok r ∧
      OvfRes #[.int 64 (.val x), .int 64 (.val y)] m r := by
  rcases ovfMulDead_of_new (moduleCnt_ovfNew hT hK F) m x y hinv hnla hs with h | ⟨r, h, h2, h3⟩
  · exact .inl h
  · have h1 := moduleCnt_own hT hN hR F h
    rw [ownSym_ovf] at h1
    have hg := ovfRes_of_dead hs h2 h3
    exact .inr ⟨r, h, h1, (@arMul_iff (ovfOf M) _ _ _).mpr ⟨h1, .of_ovfRes hg⟩, hg⟩

end PureVeir.Proof.NumAlloc
