module

public import PureVeir.Proof.Mpn.GuardKnot
public import PureVeir.Proof.StartMem
import all Veir.Interpreter.Memory

/-!
# The main theorems for a runtime of VeIR functions

`pure_veir_correctSR`, `pure_veir_correct2SR` (`KnotRt.lean`) and `pure_veir_correctNSR`
(`MainApplyN.lean`) take `RuntimeSpec N (interpretSym M) ps`, which no runtime of VeIR functions
meets. The theorems here take `RuntimeSpecNLA N E ps` instead: the platform part, the models on
memories with `NLA`, and that the entry points keep `NLA`.

The runtime `E` is any oracle whose results at the entry points are results of the module
(`RtLe E (interpretSym M)`). For `E := interpretSym M` this holds by `RtLe.refl`; for VeIR functions
of the module, `E` may be their model run `runFuncCFG`, whose results the shape checks link to
`interpretSym` (`FuncLinkMask`).

The `_ofModule` forms start from the memory of a module: `HeapInv` and `NLA` of the start memory are
derived, not assumed.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof Lean Lean.Compiler.LCNF

/-- **The runtime specification on the memories of a run**: `RuntimeSpec` with the models on
    memories with `NLA`, and that the entry points keep `NLA` and the depth. -/
structure RuntimeSpecNLA (N : NatRep) (E : CallOracle) (ps : List Name) : Prop where
  platform : (∃ g ∈ ps, g ∈ usizePrims) → System.Platform.numBits = 64
  models : RtModelsNLA N E
  keeps : RtNLA E

theorem RuntimeSpecNLA.toPlatform {N : NatRep} {E : CallOracle} {ps : List Name}
    (h : RuntimeSpecNLA N E ps) : PlatformSpec ps := ⟨h.platform⟩

/-- From a specification of the guarded knot and the transfer of results to the module, the two
    parts of a main theorem. -/
theorem main_of_guard {K Kg I : CallOracle} {s : ByteArray} {m₀ : MemoryState}
    {Q : MemoryState × Array RuntimeValue → Prop} (hn : NLA m₀) (he : EqNLA K Kg)
    (hspec : OkOrFail (Kg s #[] m₀) Q) (hle : OracleLe K I) :
    OkOrFail (K s #[] m₀) Q ∧ ∀ r, K s #[] m₀ = .ok r → I s #[] m₀ = .ok r ∧ Q r := by
  rw [← he _ _ _ hn] at hspec
  refine ⟨hspec, fun r hr => ⟨hle _ _ _ _ hr, ?_⟩⟩
  rcases hspec with ⟨op, hf⟩ | ⟨a, ha, hq⟩
  · rw [hr] at hf; cases hf
  · rw [hr] at ha; cases ha; exact hq

theorem main_call {Pg : IProg} {main : Name} {d : Decl .impure} {rt : RTy}
    (hsig : SigT Pg main d [] rt) {n : Nat} {v : IVal} (h : evalDecl Pg n main = .ok v) :
    callDecl Pg (n + 1) main [] = .ok v := by
  obtain ⟨hd, ⟨b, hb⟩, hps, -⟩ := hsig
  have hp : d.params.size = 0 := by
    have := mapM_rtyOf_length _ _ hps; simp at this; exact this.symm
  exact callDecl_of_evalDecl hd hb hp h

/-! ## Without closures -/

/-- `pure_veir_correctSR` for a runtime that meets its models on the memories of a run. -/
theorem pure_veir_correctSR_nla {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ds : List (Decl .impure)} {ns ps : List Name}
    {widths : List ((Name × Nat) × Nat)} {m₀ : MemoryState}
    (N : NatRep) {E : CallOracle} (hrt : RuntimeSpecNLA N E ps) (hE : RtLe E (interpretSym M))
    (hfrag : InFragment (rtOfP ds widths) (IProg.ofDeclsP ds) ds = true)
    (hsrc : srcProgB ds = true)
    (hnames : namesP ds = true) (har : arB ds = true)
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hsh : shapesB M T (tyOfP (fnsP (IProg.ofDeclsP ds) ds ns ps))
      (fnsP (IProg.ofDeclsP ds) ds ns ps) = true)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀) (hnla : NLA m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT (IProg.ofDeclsP ds) main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl (IProg.ofDeclsP ds) n main = .ok v) (k : Nat) :
    OkOrFail (knotCallSE T E (fnsP (IProg.ofDeclsP ds) ds ns ps) k (sym (mangle (nameStr main))) #[] m₀)
      (fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths N) r.1 rt v rv) ∧
    ∀ r, knotCallSE T E (fnsP (IProg.ofDeclsP ds) ds ns ps) k (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths N) r.1 rt v rv := by
  have hptr' := hptr
  obtain ⟨pa, hT⟩ := hptr
  have hL := knotLinkedP_ds (ns := ns) (R := rtOfP ds widths N) (R' := rtOfP ds widths)
    hrt.toPlatform rfl hfrag hnames
  have hrl : RvListT (rtOfP ds widths N) m₀ [] [] [] :=
    ⟨rfl, rfl, fun j h1 => absurd h1 (Nat.not_lt_zero _)⟩
  refine main_of_guard (Kg := knotCallSE T (guardOracle E) (fnsP (IProg.ofDeclsP ds) ds ns ps) k)
    hnla (knotCallSE_guard hrt.keeps _ k) ?_ fun s a m r hr => ?_
  · rw [← knotCallCE_eq_SE (widths := widths) (N := N) hsrc]
    exact knotCE hT hint (rtOfP_rar ds widths) (fun _ _ _ => rfl) (rtOfP_ar16 har) hL
      (rtNamesOK_ds hnames) hrt.models (n + 1) k main d [] rt hsig m₀ [] [] v hheap hrl
      (main_call hsig h)
  · have h1 := knotCallSE_mono hE _ k _ _ _ _ hr
    rw [← knotCallCE_eq_SE (widths := widths) (N := N) hsrc] at h1
    exact mask_oracleLe M T _ _ _ _ _ (knotCallCE_le_mask (R := rtOfP ds widths N) hT halloc
      hL.notUnsupported hL.notRt (fun fn h => funcLinkMask_of_shaped (shapesB_sound hsh fn h))
      k _ _ _ _ h1)

/-! ## With closures (`pg_apply_1`) -/

/-- `pure_veir_correct2SR` for a runtime that meets its models on the memories of a run. -/
theorem pure_veir_correct2SR_nla {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ds : List (Decl .impure)} {ns cs ps : List Name}
    {widths : List ((Name × Nat) × Nat)} {m₀ : MemoryState}
    (N : NatRep) {E : CallOracle} (hrt : RuntimeSpecNLA N E ps) (hE : RtLe E (interpretSym M))
    (hfrag : InFragment (rtOfP ds widths) (IProg.ofDeclsP ds) ds = true)
    (hsrc : srcProgB ds = true)
    (hnames : namesP2 ds = true) (hcs : closB ds cs = true) (har : arB ds = true)
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hsh : shapesB M T (tyOf2P (fns2P (IProg.ofDeclsP ds) ds ns cs ps))
      (fns2P (IProg.ofDeclsP ds) ds ns cs ps) = true)
    (hshA : funcShapedA M T tyPtrAll applyFnLit (vmList M applyFnLit) (ptrList M applyFnLit) = true)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀) (hnla : NLA m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT (IProg.ofDeclsP ds) main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl (IProg.ofDeclsP ds) n main = .ok v) (k : Nat) :
    OkOrFail (knotCall2SE T E (fns2P (IProg.ofDeclsP ds) ds ns cs ps) k
        (sym (mangle (nameStr main))) #[] m₀)
      (fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths N) r.1 rt v rv) ∧
    ∀ r, knotCall2SE T E (fns2P (IProg.ofDeclsP ds) ds ns cs ps) k
        (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths N) r.1 rt v rv := by
  obtain ⟨pa, hT⟩ := hptr
  have hL := knotLinked2P_ds (ns := ns) (widths := widths) (N := N) hrt.toPlatform hfrag hnames hcs
  have hrl : RvListT (rtOfP ds widths N) m₀ [] [] [] :=
    ⟨rfl, rfl, fun j h1 => absurd h1 (Nat.not_lt_zero _)⟩
  refine main_of_guard (Kg := knotCall2SE T (guardOracle E) (fns2P (IProg.ofDeclsP ds) ds ns cs ps) k)
    hnla (knotCall2SE_guard hrt.keeps _ k) ?_ fun s a m r hr => ?_
  · rw [← knotCall2CE_eq_SE (widths := widths) (N := N) hsrc]
    exact (knot2CE hT hint (rtOfP_rar ds widths) (fun _ _ _ => rfl) (rtOfP_arAll har) hL
      (rtNamesOK2_ds hnames).1 (rtNamesOK2_ds hnames).2 hrt.models (n + 1)).1 k main d [] rt hsig
      m₀ [] [] v hheap hrl (main_call hsig h)
  · have h1 := knotCall2SE_mono hE _ k _ _ _ _ hr
    rw [← knotCall2CE_eq_SE (widths := widths) (N := N) hsrc] at h1
    exact mask_oracleLe M T _ _ _ _ _ (knotCall2CE_le_mask (R := rtOfP ds widths N) hT halloc
      (RtHandlers.applyLinkCP_lit hT halloc hshA) hL.notUnsupported hL.notRt
      (fun fn h => funcLinkMask_of_shaped (shapesB_sound hsh fn h)) k _ _ _ _ h1)

/-! ## With `pg_apply_n` -/

/-- **`pure_veir_correctNSR` for a runtime that meets its models on the memories of a run**, from
    any start memory with `HeapInv` and `NLA`. -/
theorem pure_veir_correctNSR_nla {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ds : List (Decl .impure)} {ns cs ps : List Name}
    {widths : List ((Name × Nat) × Nat)} {m₀ : MemoryState}
    (N : NatRep) {E : CallOracle} (hrt : RuntimeSpecNLA N E ps) (hE : RtLe E (interpretSym M))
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
    (hheap : HeapInv m₀) (hnla : NLA m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT (IProg.ofDeclsP ds) main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl (IProg.ofDeclsP ds) n main = .ok v) (k : Nat) :
    OkOrFail (knotCallNSE T E (fns2P (IProg.ofDeclsP ds) ds ns cs ps true) ws k
        (sym (mangle (nameStr main))) #[] m₀)
      (fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths N) r.1 rt v rv) ∧
    ∀ r, knotCallNSE T E (fns2P (IProg.ofDeclsP ds) ds ns cs ps true) ws k
        (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths N) r.1 rt v rv := by
  obtain ⟨pa, hT⟩ := hptr
  obtain ⟨sg64, hT64⟩ := hint 64
  have hL := knotLinkedN_ds (ns := ns) (widths := widths) (N := N) hrt.toPlatform hfrag hnames hnN hcs
  have hrl : RvListT (rtOfP ds widths N) m₀ [] [] [] :=
    ⟨rfl, rfl, fun j h1 => absurd h1 (Nat.not_lt_zero _)⟩
  refine main_of_guard
    (Kg := knotCallNSE T (guardOracle E) (fns2P (IProg.ofDeclsP ds) ds ns cs ps true) ws k)
    hnla (knotCallNSE_guard hrt.keeps _ ws k) ?_ fun s a m r hr => ?_
  · rw [← knotCallNE_eq_NSE (widths := widths) (N := N) hsrc]
    exact (knotNE hT hint (rtOfP_rar ds widths) (fun _ _ _ => rfl) (rtOfP_arAll har) hL
      (rtNamesOK2_ds hnames).1 (rtNamesOK2_ds hnames).2 hrt.models (n + 1)).1 k main d [] rt hsig
      m₀ [] [] v hheap hrl (main_call hsig h)
  · have h1 := knotCallNSE_mono hE _ ws k _ _ _ _ hr
    rw [← knotCallNE_eq_NSE (widths := widths) (N := N) hsrc] at h1
    exact mask_oracleLe M T _ _ _ _ _ (knotCallNE_le_mask (R := rtOfP ds widths N) hT halloc
      (applyNLink_of_shapes hT hT64 halloc hshN hshW) hL.notUnsupported hL.notRt
      (fun fn h => funcLinkMask_of_shaped (shapesB_sound hsh fn h)) k _ _ _ _ h1)

/-- **The main theorem from the memory of a module**, for a runtime that meets its models on the
    memories of a run. The start memory is the one of VeIR's harness; its `HeapInv` and `NLA` are
    derived (`ofModule_ok`, `nla_ofModule`), from the condition that its objects lie below `2^64`. -/
theorem pure_veir_correctNSR_ofModule {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ds : List (Decl .impure)} {ns cs ps : List Name}
    {widths : List ((Name × Nat) × Nat)} (l : Nat)
    (N : NatRep) {E : CallOracle} (hrt : RuntimeSpecNLA N E ps) (hE : RtLe E (interpretSym M))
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
    OkOrFail (knotCallNSE T E (fns2P (IProg.ofDeclsP ds) ds ns cs ps true) ws k
        (sym (mangle (nameStr main))) #[] (MemoryState.ofModule M l))
      (fun r => Extends (MemoryState.ofModule M l) r.1 ∧ HeapInv r.1 ∧
        ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths N) r.1 rt v rv) ∧
    ∀ r, knotCallNSE T E (fns2P (IProg.ofDeclsP ds) ds ns cs ps true) ws k
        (sym (mangle (nameStr main))) #[] (MemoryState.ofModule M l) = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] (MemoryState.ofModule M l) = .ok r ∧
      Extends (MemoryState.ofModule M l) r.1 ∧ HeapInv r.1 ∧
        ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths N) r.1 rt v rv :=
  pure_veir_correctNSR_nla N hrt hE hfrag hsrc hnames hnN hcs har hptr hint hsh hshN hshW halloc
    (ofModule_ok M l hb).1 (nla_ofModule M l) hsig h k

end PureVeir.Proof.Mpn
