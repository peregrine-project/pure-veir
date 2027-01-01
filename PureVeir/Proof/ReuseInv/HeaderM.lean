module

public import PureVeir.Proof.ReuseInv.Header
public import PureVeir.Proof.ReuseInv.ResetTEq
import all PureVeir.Compiler.RCReuse
import all PureVeir.Compiler.Emit
import all Init.Data.Repr

/-!
# The emitted reset is the literal with the check of the header

`resetGen_eq`: for every name, number of fields and mask, the emitter returns `resetMLitH`; `resetMFn_eq` and `resetFn_eq`
are its two cases. `resetMFn_unique`, `resetMFn_shared`: the emitted function keeps the counting invariant on an object with
the stated number of fields; `resetMFn_uniqueK`, `resetMFn_sharedK`, `resetMFn_spec`: the same with tokens.
-/

@[expose] public section

namespace PureVeir.Proof

open PureVeir.Compiler

/-- **The emitted reset is the literal** for every name, number of fields and mask. -/
theorem resetGen_eq (P : PureVeir.Impure.IProg) (f : Lean.Name) (n M : Nat) :
    resetGen P f n M = .ok (resetMLitH (mangle (nameStr f)) n M) := by
  unfold resetGen runFn
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size]
  simp only [ReaderT.run_bind, StateT.run_bind, g_fresh_run, g_emit_run, g_constI_run, g_modifyOps_run,
    g_storeAt_run _ _ _ _ _ _ _ (show (6 == 0) = false by decide), g_terminate_run, g_startBlock_run,
    g_boxConst_run, loop_dec_run, loop_inc_run, except_ok_bind]
  simp only [Nat.reduceAdd, x0_str, v1_str, c2_str, v3_str, rmStep_fold, ← List.range_eq_range']
  have hb0 : ((boxWord 0 : Nat) : Int) = 1 := by decide
  have h6 : ((6 : Nat) : Int) = 6 := rfl
  simp only [Nat.add_assoc, Nat.reduceAdd, Array.empty_append, hb0, h6, pure,
    Except.pure, except_ok_bind, resetMLitH, resetMLitG, List.tail_cons, Except.ok.injEq, MFunc.mk.injEq, true_and, push3]
  rfl

/-- **The emitted masked reset is the literal** for every number of fields and every mask. -/
theorem resetMFn_eq (P : PureVeir.Impure.IProg) (n M : Nat) :
    resetMFn P n M = .ok (resetMLitH (mangle (nameStr (RCB.resetMName n M))) n M) := resetGen_eq P _ n M

/-- **The emitted reset without a mask is the literal with the mask `0`** for every number of fields. -/
theorem resetFn_eq (P : PureVeir.Impure.IProg) (n : Nat) :
    resetFn P n = .ok (resetMLitH (mangle (nameStr (RCB.resetName n))) n 0) := resetGen_eq P _ n 0

/-! ## The emitted functions keep the counting invariant -/

open Veir Veir.Data PureVeir.Impure

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- The run of the emitted function on an object with the stated number of fields. -/
theorem resetMFn_okOrFail {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {P : IProg} {n M : Nat} {fn : MFunc} (hfn : resetMFn P n M = .ok fn)
    {m : MemoryState} {g : CEnt} {c : Nat} (hc : CObj m g c) (hc0 : c ≠ 0) (hn : g.ws.length = n) (f : Nat)
    {Q : MemoryState × Array RuntimeValue → Prop}
    (h : OkOrFail (runFuncCFG T call (f + 2) (resetMLitG (mangle (nameStr (RCB.resetMName n M))) n M)
      #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m) Q) :
    OkOrFail (runFuncCFG T call (f + 3) fn #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m) Q := by
  rw [resetMFn_eq] at hfn
  cases hfn
  have hlt := hc.lt
  have hs := hc.sizeAt
  have hn256 : n < 256 := by have := hs.1; rw [hn] at this; simpa using this
  have hrun := resetMLitH_run (call := call) hT8 hT (mangle (nameStr (RCB.resetMName n M))) M hn256 (by omega) hc.ne0 hc.even m
    (hc.obj.scalarAt (Nat.le_refl _) (by have := hc.size; omega) hc.count) hs hc0 f
  rw [if_pos hn] at hrun
  exact hrun.okOrFail h

/-- **The function that `resetMFn` emits, on a unique object**, for every shape and mask. -/
theorem resetMFn_unique {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fd : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {P : IProg} {n M : Nat} {fn : MFunc} (hfn : resetMFn P n M = .ok fn)
    {U s t : List CEnt} {m : MemoryState} {Tk : List Nat} {g : CEnt}
    (h : CHeap U m (s ++ g :: t) (g.a :: Tk)) (h1 : refs (s ++ g :: t) (g.a :: Tk) g.a = 1)
    {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg ≠ 245)
    (hn : g.ws.length = n) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 3) fn #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m)
      fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat g.a⟩)] ∧ ∃ m₁ G', r.1 = m₁.popFrame m.depth ∧
        G'.Sublist (s ++ t) ∧ CHeap U m₁ G' (selK g M true (List.range n) ++ Tk) ∧ Token m₁ g :=
  resetMFn_okOrFail hT8 hT hfn ((h1 ▸ h.obj g (by simp) : CAny m g 1).cObj_of_tag htg h245) (by decide) hn f
    (resetMLitG_unique hT8 hT hT16 hTp fd hdec hfree _ n M h h1 htg h245 hn f)

/-- **The function that `resetMFn` emits, on a shared object**, for every shape and mask. -/
theorem resetMFn_shared {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fd : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {P : IProg} {n M : Nat} {fn : MFunc} (hfn : resetMFn P n M = .ok fn)
    {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {g : CEnt}
    (h : CHeap U m G (g.a :: Tk)) (hg : g ∈ G) (hcl : CClosed G (g.a :: Tk))
    {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg ≠ 245)
    (hb : total G (g.a :: Tk) + n < 2 ^ 32) (hn : g.ws.length = n)
    (h2 : refs G (g.a :: Tk) g.a ≠ 1) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 3) fn #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m)
      fun r => r.2 = #[.addr (.val (ptrAt 1))] ∧ ∃ m₁ G', r.1 = m₁.popFrame m.depth ∧
        G'.Sublist G ∧ CHeap U m₁ G' (selK g M true (List.range n) ++ Tk) :=
  resetMFn_okOrFail hT8 hT hfn ((h.obj g hg).cObj_of_tag htg h245) (by rw [refs_cons_self]; omega) hn f
    (resetMLitG_shared hT8 hT hT16 hTp fi fd hinc hdec hfree _ n M h hg hcl htg h245 hb hn h2 f)

/-- **The function that `resetMFn` emits, on a unique object, adds its token** to the invariant with tokens. -/
theorem resetMFn_uniqueK {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fd : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {P : IProg} {n M : Nat} {fn : MFunc} (hfn : resetMFn P n M = .ok fn)
    {U s t : List CEnt} {m : MemoryState} {Tk : List Nat} {g : CEnt} {K : List CEnt}
    (hK : CHeapK U m (s ++ g :: t) (g.a :: Tk) K) (h1 : refs (s ++ g :: t) (g.a :: Tk) g.a = 1)
    {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg ≠ 245)
    (hn : g.ws.length = n) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 3) fn #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m)
      fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat g.a⟩)] ∧ ∃ m₁ G', r.1 = m₁.popFrame m.depth ∧
        G'.Sublist (s ++ t) ∧ CHeapK U m₁ G' (selK g M true (List.range n) ++ Tk) (g :: K) :=
  resetMFn_okOrFail hT8 hT hfn ((h1 ▸ hK.heap.obj g (by simp) : CAny m g 1).cObj_of_tag htg h245) (by decide) hn f
    (resetMLitG_uniqueK hT8 hT hT16 hTp fd hdec hfree _ n M hK h1 htg h245 hn f)

/-- **The function that `resetMFn` emits, on a shared object, keeps the tokens.** -/
theorem resetMFn_sharedK {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fd : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {P : IProg} {n M : Nat} {fn : MFunc} (hfn : resetMFn P n M = .ok fn)
    {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {g : CEnt} {K : List CEnt}
    (hK : CHeapK U m G (g.a :: Tk) K) (hg : g ∈ G) (hcl : CClosed G (g.a :: Tk))
    {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg ≠ 245)
    (hb : total G (g.a :: Tk) + n < 2 ^ 32) (hn : g.ws.length = n)
    (h2 : refs G (g.a :: Tk) g.a ≠ 1) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 3) fn #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m)
      fun r => r.2 = #[.addr (.val (ptrAt 1))] ∧ ∃ m₁ G', r.1 = m₁.popFrame m.depth ∧
        G'.Sublist G ∧ CHeapK U m₁ G' (selK g M true (List.range n) ++ Tk) K :=
  resetMFn_okOrFail hT8 hT hfn ((hK.heap.obj g hg).cObj_of_tag htg h245) (by rw [refs_cons_self]; omega) hn f
    (resetMLitG_sharedK hT8 hT hT16 hTp fi fd hinc hdec hfree _ n M hK hg hcl htg h245 hb hn h2 f)

/-- **The call specification of the emitted reset**, for every shape and mask: on an object `g` of
    the heap the call returns either `g`'s address, a new token (count `1`), or the box `0`
    (otherwise); in both cases the fields in the mask are held outside and the tokens kept. -/
theorem resetMFn_spec {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fd : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {P : IProg} {n M : Nat} {fn : MFunc} (hfn : resetMFn P n M = .ok fn)
    {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {g : CEnt} {K : List CEnt}
    (hK : CHeapK U m G (g.a :: Tk) K) (hg : g ∈ G) (hcl : CClosed G (g.a :: Tk))
    {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg ≠ 245)
    (hb : total G (g.a :: Tk) + n < 2 ^ 32) (hn : g.ws.length = n) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 3) fn #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m)
      fun r => ∃ m₁ G', r.1 = m₁.popFrame m.depth ∧ G'.Sublist G ∧
        ((r.2 = #[.addr (.val ⟨UInt64.ofNat g.a⟩)] ∧
            CHeapK U m₁ G' (selK g M true (List.range n) ++ Tk) (g :: K)) ∨
          (r.2 = #[.addr (.val (ptrAt 1))] ∧
            CHeapK U m₁ G' (selK g M true (List.range n) ++ Tk) K)) := by
  by_cases h1 : refs G (g.a :: Tk) g.a = 1
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hg
    refine (resetMFn_uniqueK hT8 hT hT16 hTp fd hdec hfree hfn hK h1 htg h245 hn f).mono ?_
    rintro r ⟨hr, m₁, G', hpop, hsub, hch⟩
    exact ⟨m₁, G', hpop, hsub.trans ((List.sublist_cons_self g t).append_left s), .inl ⟨hr, hch⟩⟩
  · refine (resetMFn_sharedK hT8 hT hT16 hTp fi fd hinc hdec hfree hfn hK hg hcl htg h245 hb hn h1 f).mono ?_
    rintro r ⟨hr, m₁, G', hpop, hsub, hch⟩
    exact ⟨m₁, G', hpop, hsub, .inr ⟨hr, hch⟩⟩

end PureVeir.Proof
