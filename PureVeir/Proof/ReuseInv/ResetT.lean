module

public import PureVeir.Proof.ReuseInv.ReuseCEq
public import PureVeir.Proof.ReuseInv.Tokens
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import Std.Data.String.ToNat

/-!
# The reset to a token

The reset of the token design: the object `x`, held only by the running code, releases its fields
and becomes a token (tag `0`, `n` box fields, related to `tokVal n`); a shared `x` is released
(`pg_dec`) and a new token is allocated.

* `reset_dec_loopF`: the first decrement loop of the fields (`reset_dec_loopK`) with the memory
  frame `DFrame` and the registers kept.
* `ctor_shape`: a reference related to a constructor value with object fields is a counted
  object with that tag and as many field words, related on the view.
* `reset_token_step`: **the reset to a token in place as a step of the invariant**: after the
  decrements and the writes of the token's header and boxes, the counted heap holds the token, it
  is related to `tokVal n` on a view of the memory, and the view is related to the start view by
  `ExtendsV`.
* `resetTLit n`: the emitted reset `_rcb_resett.n(x0, x1, …, xn)`, called with boxes for
  `x1 … xn`: the checked reuse `reuseLitC 0 n` with the decrements of the fields at the start of
  its in-place block; `resetTLit_spec_inplace`, `resetTLit_spec_dec`: its two paths on an object
  as steps of the invariant.
* `resetDeclV n`: its λpure declaration (`reuseDeclV (tokCI n) n` under the reset's name);
  `callDecl_resetDeclV`: called with erased arguments it returns `tokVal n`.
* `resetTLit_callSpecV`: **the reset to a token is a callee of `CallSpecCV`**;
  `RCFragLV.reset`: **its fragment rule**, `let d := _rcb_resett.n x b₁ … bₙ; k` with `x`
  related to a constructor value with `n` object fields and `b₁ … bₙ` erased.

The pass does not emit `_rcb_resett`: `RCB.rrProg` inserts `_rcb_reset.n` (the first reset, which
returns the box `0` on a shared object and leaves the fields of a unique one).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- **The decrements of the fields of a detached object, with the memory frame**: the first
    `reset_dec_loopK` without tokens, with the frame `DFrame` of the memory and the registers
    other than the loop's `a`/`v` names kept. -/
theorem reset_dec_loopF {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fd : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {U : List CEnt} {g : CEnt} (hgU : g ∈ U) (M : Nat) :
    ∀ (ks : List Nat) (c : Nat) (regs : Regs) (m : MemoryState) (G : List CEnt) (L : List Nat),
      (∀ k ∈ ks, k < g.ws.length) → regs "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) →
      Token m g → FieldsAt m g → (∀ e ∈ G, e.a ≠ g.a) → CHeap U m G (selK g M false ks ++ L) →
      OkOrFail (execOps T call (rmOps "pg_dec" false M ks c) (regs, m)) fun r =>
        (∀ s, (∀ i : Nat, s ≠ s!"a{i}") → (∀ i : Nat, s ≠ s!"v{i}") → r.1 s = regs s) ∧
          Token r.2 g ∧ FieldsAt r.2 g ∧
          ∃ G', G'.Sublist G ∧ CHeap U r.2 G' L ∧ DFrame G m r.2
  | [], c, regs, m, G, L, _, _, ht, hfa, _, h => by
    simp only [rmOps, execOps_nil]
    exact .ok ⟨fun _ _ _ => rfl, ht, hfa, G, List.Sublist.refl _, by simpa [selK] using h,
      DFrame.refl G m⟩
  | k :: ks, c, regs, m, G, L, hks, hx, ht, hfa, hne, h => by
    have hk := hks k (by simp)
    have hks' : ∀ k ∈ ks, k < g.ws.length := fun k' hk' => hks k' (by simp [hk'])
    by_cases hb : M.testBit k = false
    · have hsel : selK g M false (k :: ks) = g.ws[k] :: selK g M false ks := by
        simp [selK, hb, List.getElem?_eq_getElem hk]
      rw [hsel] at h
      simp only [rmOps, hb, ite_true]
      rw [execOps_append]
      have hlt := ht.lt
      have hsz := ht.size
      have hw : WordAt m (g.a + 8 + 8 * k) g.ws[k] := ht.obj.scalarAt (by omega) (by omega) (hfa k hk)
      have hwl : g.ws[k] < 2 ^ 64 := hw.1
      have hL := llvmLoad_ptr_of_wordAt hw (by omega) hTp
      have hg' := gep_field g.a k (by omega)
      have hD := decCall_spec hT8 hT hT16 hTp fd hdec hfree h hwl
      refine OkOrFail.bind (Q := fun r : Regs × MemoryState =>
          (∀ s, (∀ i : Nat, s ≠ s!"a{i}") → (∀ i : Nat, s ≠ s!"v{i}") → r.1 s = regs s) ∧
          ∃ G'', G''.Sublist G ∧ CHeap U r.2 G'' (selK g M false ks ++ L) ∧ DFrame G m r.2) ?_ ?_
      · simp only [execOps_cons, execOp, hx, hg', Interp.bind_ok, Regs.set_same, hL,
          Interp.pure_eq, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some]
        have hnil : ∀ x : Interp (Regs × MemoryState), (x >>= execOps T call []) = x := fun x => by
          cases x <;> rfl
        rw [hnil]
        refine OkOrFail.bind hD fun r hr => ?_
        obtain ⟨hr2, G'', hsub, hch, hfr⟩ := hr
        rw [hr2]
        simp only
        refine OkOrFail.ok ⟨fun s hsa hsv => ?_, G'', hsub, hch, hfr⟩
        dsimp only
        rw [Regs.set_other _ _ (hsv _), Regs.set_other _ _ (hsv _), Regs.set_other _ _ (hsa _)]
      · rintro ⟨regs', m'⟩ ⟨hx', G'', hsub, hch, hfr⟩
        simp only at hx' hch hfr
        have hd := tokDisj_of_cheap h hgU hne
        have ht' := ht.dframe hfr hd
        have hfa' := hfa.dframe ht hfr hd
        have hx'' : regs' "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by
          rw [hx' "x0" (fun i => Ne.symm (a_ne_x0 i)) (fun i => Ne.symm (v_ne_x0 i))]; exact hx
        refine (reset_dec_loopF hT8 hT hT16 hTp fd hdec hfree hgU M ks (c + 3) regs' m' G'' L hks'
          hx'' ht' hfa' (fun e he => hne e (hsub.subset he)) hch).mono ?_
        rintro r ⟨h1, h2, h3, G3, hs3, hc3, hf3⟩
        refine ⟨fun s hsa hsv => (h1 s hsa hsv).trans (hx' s hsa hsv), h2, h3, G3, hs3.trans hsub, hc3,
          hfr.trans hf3 (fun e he => hsub.subset he)⟩
    · have hsel : selK g M false (k :: ks) = selK g M false ks := by simp [selK, hb]
      rw [hsel] at h
      simp only [rmOps, hb]
      exact reset_dec_loopF hT8 hT hT16 hTp fd hdec hfree hgU M ks c regs m G L hks' hx ht hfa hne h

/-- **A reference related to a constructor value with object fields** is a counted constructor
    object with that tag and as many field words, the fields related on the view. -/
theorem ctor_shape {R : RtCtx} [NoKinds R] {U G : List CEnt} {m m₀ : MemoryState} {D Tk : List Nat}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hh : CHeap U m G Tk) (hcl : CClosed G Tk)
    {a : Nat} {ci : CtorInfo} {os : List IVal} (hn : 0 < ci.size) (hci : ci.cidx < 245)
    (ha : a ∈ Tk) (hr : RObj R m₀ (.ctor ci os []) a) :
    ∃ e ∈ G, e.a = a ∧ CObj m e (refs G Tk a) ∧ e.ws.length = ci.size ∧ 8 + 8 * ci.size ≤ e.s ∧
      BytesVal m (a + 7) 1 ci.cidx ∧ os.length = ci.size ∧
      ∀ k (h1 : k < os.length) (h2 : k < e.ws.length), RObj R m₀ os[k] e.ws[k] := by
  rw [RObj_ctorN] at hr
  rcases hr with ⟨h0, -⟩ | ⟨hhd, -, hlen, hrf, -⟩
  · omega
  have heven := hhd.2.2.2
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((hcl _ (List.mem_append_left _ ha)).resolve_left (by omega))
  have heU := hh.sub e he
  have hc : CObj m e (refs G Tk e.a) :=
    (hh.obj e he).cObj_of_header hv hh.udisj heU hhd (by omega)
  have hwl : e.ws.length = ci.size := hc.len_eq hv hh.udisj heU hhd
  refine ⟨e, he, rfl, hc, hwl, ?_, ?_, hlen, fun k hk1 hk2 => ?_⟩
  · have := hc.size; rw [hwl] at this; exact this
  · exact (hh.obj e he).tag_of_header hv hh.udisj heU hhd
  · rw [RFields_iff] at hrf
    obtain ⟨q, hq, hrq⟩ := hrf k hk1
    unfold ctorObjOff at hq
    rw [show e.a + (8 + 8 * 0) + 8 * k = e.a + 8 + 8 * k by omega] at hq
    have hqe := hc.field_view hv hh.udisj heU hk2 hq
    rw [← hqe]; exact hrq

/-- References to boxes can be added to those held outside the heap. -/
theorem CHeap.add_odd {U G : List CEnt} {m : MemoryState} {T : List Nat} :
    ∀ (L : List Nat), (∀ p ∈ L, p % 2 = 1) → CHeap U m G T → CHeap U m G (L ++ T)
  | [], _, h => h
  | p :: L, hL, h => by
    have hp := hL p List.mem_cons_self
    have ih := CHeap.add_odd L (fun q hq => hL q (List.mem_cons_of_mem _ hq)) h
    refine ⟨ih.udisj, ih.sub, ih.nodup, fun e he => ?_, fun q hq => ?_, ih.uobj⟩
    · have hne : e.a ≠ p := fun h' => by have := (ih.obj e he).even; omega
      rw [List.cons_append, refs_cons_ne hne]; exact ih.obj e he
    · rw [List.cons_append, List.cons_append] at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact .inl hp
      · exact ih.valid q hq

/-- **The reset to a token in place, as a step of the invariant.** On the owned-only invariant with the
    object `g` held only by the running code (count `1`), after the decrements of its fields (a
    frame `DFrame` of the memory, `g` detached and intact: `Token`) and the writes of the token's
    header (tag `0`, `n` fields) and of `n` boxes into its fields, the counted heap holds the
    token, it is related to `tokVal n` on a view of the memory, and that view is related to the
    start view `M` by `ExtendsV R T`. -/
theorem reset_token_step {R : RtCtx} [NoKinds R] {U s t G₁ : List CEnt} {m m₁ m₂ m₃ M m₀ : MemoryState}
    {D : List Nat} {T : List Nat} {g : CEnt} {n : Nat}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hext : Extends M m₀)
    (hh : CHeap U m (s ++ g :: t) (g.a :: T)) (hcl : CClosed (s ++ g :: t) (g.a :: T))
    (h1 : refs (s ++ g :: t) (g.a :: T) g.a = 1) (hwl : g.ws.length = n) (hn : 0 < n)
    (hn256 : n < 256) (hfr : DFrame (s ++ g :: t) m m₁) (htok : Token m₁ g)
    (hh₁ : CHeap U m₁ G₁ T) (hsub : G₁.Sublist (s ++ t)) (hne : ∀ e ∈ G₁, e.a ≠ g.a)
    (hs1 : m₁.llvmStore (ptrAt g.a)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord 0 n (ctorBytes n 0 0))))) = .ok m₂)
    (hs2 : storeWords m₂ (g.a + 8) (List.replicate n (⟨1⟩ : Pointer)) = .ok m₃) :
    ∃ (m₀' : MemoryState) (U' G' : List CEnt) (D' : List Nat),
      CountViewD (U'.map CEnt.a) D' m₀' m₃ ∧ HeapInv m₀' ∧ CHeap U' m₃ G' (g.a :: T) ∧
      CClosed G' (g.a :: T) ∧ RObj R m₀' (tokVal n) g.a ∧ ExtendsV R T M m₀' ∧
      total G' (g.a :: T) ≤ total (s ++ g :: t) (g.a :: T) := by
  have hgG : g ∈ s ++ g :: t := by simp
  have hsub' : G₁.Sublist (s ++ g :: t) := hsub.trans ((List.sublist_cons_self g t).append_left s)
  have hgU := hh.sub g hgG
  obtain ⟨-, hT0, hwsG, -⟩ := CHeap.detach hh h1
  let ys : List Pointer := List.replicate n ⟨1⟩
  have hyl : ys.length = n := List.length_replicate
  have hym : ys.map (·.address.toNat) = List.replicate n 1 := by simp [ys]
  have hlt := htok.lt
  have hsz := htok.size
  have heven := htok.even
  have h8 : 8 + 8 * n ≤ g.s := by rw [← hwl]; exact hsz
  have hlt' : g.a + 8 + 8 * ys.length < 2 ^ 64 := by
    obtain ⟨o, -, -, -, hb, hs', hlt''⟩ := htok.obj; rw [hyl]; omega
  have hs1' : m₁.llvmStore (ptrAt g.a) (.int 64 (.val (BitVec.ofNat 64
      (RC.initWord 0 ys.length (ctorBytes ys.length 0 0))))) = .ok m₂ := by rw [hyl]; exact hs1
  -- the counted heap
  have hst := reuseStores_gen ys (t := 0) (by decide) (by omega) hlt' hs1' hs2
  rw [hym] at hst
  have hbox : ∀ p ∈ List.replicate n 1, p % 2 = 1 := fun p hp => by
    rw [(List.mem_replicate.mp hp).2]
  have hh₁' := CHeap.add_odd _ hbox hh₁
  have hch := reuse_inplace hh₁' hgU htok hne hT0 (fun e he => hwsG e (hsub'.subset he))
    (fun hm => by rw [(List.mem_replicate.mp hm).2] at heven; omega)
    (by rw [List.length_replicate, hwl]) hst
  -- the view
  obtain ⟨D₁, hv₁⟩ := hv.ofDFrame hfr fun e he => List.mem_map.mpr ⟨e, hh.sub e he, rfl⟩
  obtain ⟨m₀', hv', ho', hg', hout', hhd, hfl⟩ :=
    reuse_view hv₁ hgU htok.obj heven htok.ne0 (by rw [hyl]; exact h8) (by decide) (by omega) hs1' hs2
  refine ⟨m₀', reuseU U g (List.replicate n 1), { g with ws := List.replicate n 1 } :: G₁, D₁,
    by rw [reuseU_map_a]; exact hv', ?_, hch, ?_, ?_, ?_, ?_⟩
  · unfold HeapInv GlobalsInRange at hinv ⊢; rw [ho', hg']; exact hinv
  · -- closedness
    have hcl₁ : CClosed G₁ T := hcl.after hsub' hh₁ hh.sub
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact .inr (by simp)
      · rcases hcl₁ p (List.mem_append_left _ hp) with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
    · rw [List.flatMap_cons] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact .inl (by rw [(List.mem_replicate.mp hp).2])
      · rcases hcl₁ p (List.mem_append_right _ hp) with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
  · -- the token on the new view
    unfold tokVal
    rw [RObj_ctorN]
    refine .inr ⟨by simpa [tokCI, hyl] using hhd, ?_, by simp [tokCI], ?_,
      fun key v hk => by simp at hk, ctorHasFields_of_pos hn⟩
    · obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := htok.obj
      have hgi : g.i < m₀.objects.size := by
        have := hv₁.size; have := (Array.getElem?_eq_some_iff.mp hoi).1; omega
      have hvo := hv₁.objects g.i hgi
      rw [hoi] at hvo
      have hko : m₀.objects[g.i] = o := by
        have h' := Option.some.inj hvo
        unfold killIf at h'
        split at h'
        · rw [h'] at hl; simp at hl
        · exact h'.symm
      have hcb : ctorBytes (tokCI n).size (tokCI n).usize (tokCI n).ssize = 8 + 8 * n := by
        simp only [ctorBytes, tokCI]; omega
      refine ⟨o, ?_, hl, hf, by omega, ?_, by omega⟩
      · rw [ho', ← hko]; exact Array.getElem_mem hgi
      · rw [hcb]; omega
    · rw [RFields_iff]
      intro k hk
      have hk' : k < ys.length := by rw [hyl]; simpa using hk
      have hpk : PtrAt m₀' (g.a + ctorObjOff 0 + 8 * k) 1 := by
        unfold ctorObjOff
        rw [show g.a + (8 + 8 * 0) + 8 * k = g.a + 8 + 8 * k by omega]
        have := hfl k hk'
        simpa [ys] using this
      refine ⟨1, hpk, ?_⟩
      simp only [List.getElem_replicate]
      rw [RObj]; rfl
  · have hh2 : CHeap U m (s ++ g :: t) ([g.a] ++ T) := hh
    have hcl2 : CClosed (s ++ g :: t) ([g.a] ++ T) := hcl
    exact extendsV_update hv hh2 hcl2 hext hgU h1 List.mem_cons_self ho' hg' hout'
  · have hs := sum_length_sublist hsub
    simp only [total, List.length_cons, List.map_cons, List.sum_cons, List.length_replicate,
      List.map_append, List.sum_append, hwl] at hs ⊢
    omega

/-! ## The emitted reset to a token -/

/-- **The emitted reset to a token** `_rcb_resett.n(x0 = x, x1, …, xn)`, called with boxes for
    `x1 … xn`: the checked reuse `reuseLitC 0 n` with the decrements of the fields of `x0` at the
    start of its in-place block. On an object of count `1` its fields are released and it is
    refilled as a token (tag `0`, the boxes) in place; on another count `pg_dec(x0)` and a new
    token. -/
def resetTLit (n : Nat) : MFunc :=
  { name := mangle (nameStr (RCB.resetTName n)), params := List.replicate (n + 1) MTy.ptr,
    ret := MTy.ptr,
    blocks := [
      { label := "entry", args := (List.range' 0 (n + 1)).map fun k => (s!"x{k}", MTy.ptr),
        ops := #[MOp.cast s!"v{n + 1}" "ptrtoint" MTy.ptr (MTy.i 64) s!"x{0}",
                 MOp.const s!"c{n + 2}" (MTy.i 64) 1,
                 MOp.binop s!"v{n + 3}" "and" (MTy.i 64) s!"v{n + 1}" s!"c{n + 2}",
                 MOp.icmp s!"v{n + 4}" 0 (MTy.i 64) s!"v{n + 3}" s!"c{n + 2}"],
        term := MTerm.condBr s!"v{n + 4}" "fresh" [] "chk" [] },
      { label := "chk", args := [], ops := reuseChkOps.toArray,
        term := MTerm.condBr s!"k{3}" "inplace" [] "decf" [] },
      { label := "inplace", args := [],
        ops := (rmOps "pg_dec" false 0 (List.range n) (4 * n + 10) ++
          reuseFill s!"x{0}" (n + 5) (n + 6) n (reuseHW 0 n)).toArray,
        term := MTerm.ret (s!"x{0}", MTy.ptr) },
      { label := "decf", args := [],
        ops := #[MOp.call s!"k{4}" MTy.ptr "pg_dec" [(s!"x{0}", MTy.ptr)]],
        term := MTerm.br "fresh" [] },
      { label := "fresh", args := [],
        ops := (MOp.const s!"c{2 * n + 6}" (MTy.i 64) (ctorBytes n 0 0 : Nat) ::
                MOp.call s!"o{2 * n + 7}" MTy.ptr "pg_alloc" [(s!"c{2 * n + 6}", MTy.i 64)] ::
                reuseFill s!"o{2 * n + 7}" (2 * n + 8) (2 * n + 9) n (reuseHW 0 n)).toArray,
        term := MTerm.ret (s!"o{2 * n + 7}", MTy.ptr) }] }

theorem resetTLit_spec_inplace {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {R : RtCtx} [NoKinds R] {U G : List CEnt} {m M m₀ : MemoryState} {D : List Nat} {Tl : List Nat}
    {a n : Nat} {ci : CtorInfo} {os : List IVal} (f : Nat)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hext : Extends M m₀)
    (hh : CHeap U m G (a :: Tl)) (hcl : CClosed G (a :: Tl))
    (hn : 0 < n) (hn256 : n < 256) (hcn : ci.size = n) (hci : ci.cidx < 245)
    (hrel : RObj R m₀ (.ctor ci os []) a) (h1 : refs G (a :: Tl) a = 1) :
    OkOrFail (runFuncCFG T call (f + 3) (resetTLit n)
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) ::
          (List.replicate n (⟨1⟩ : Pointer)).map fun q => .addr (.val q)).toArray) m)
      fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat a⟩)] ∧
        ∃ (m₃ m₀' : MemoryState) (U' G' : List CEnt) (D' : List Nat),
        r.1 = m₃.popFrame m.depth ∧ CountViewD (U'.map CEnt.a) D' m₀' m₃ ∧ HeapInv m₀' ∧
        CHeap U' m₃ G' (a :: Tl) ∧ CClosed G' (a :: Tl) ∧
        RObj R m₀' (tokVal n) a ∧ ExtendsV R Tl M m₀' ∧ total G' (a :: Tl) ≤ total G (a :: Tl) := by
  obtain ⟨g, hgG, rfl, hc, hwl, hsz, htg, -, -⟩ :=
    ctor_shape hv hh hcl (by omega) hci List.mem_cons_self hrel
  rw [hcn] at hwl hsz
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hgG
  have hgU := hh.sub g hgG
  have hlt := hc.lt
  have hs1 : ScalarAt m g.a 4 1 := by
    have := hc.count; rw [h1] at this
    exact hc.obj.scalarAt (by omega) (by have := hc.size; omega) this
  have haL : g.a < 2 ^ 64 := by
    obtain ⟨o, -, -, -, hb, hs', hlt'⟩ := hc.obj; omega
  let ys : List Pointer := List.replicate n ⟨1⟩
  let vs' : List RuntimeValue := RuntimeValue.addr (.val ⟨UInt64.ofNat g.a⟩) :: ys.map fun q => .addr (.val q)
  have hlen : vs'.length = n + 1 := by simp [vs', ys]
  obtain ⟨regs, hb, hget, -⟩ := bindArgs_xs vs' 0
  rw [hlen] at hb
  have hx0 : regs s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by
    have := hget 0 (by omega); simpa [vs'] using this
  have hxs : ∀ i (h : i < ys.length), regs s!"x{i + 1}" = some (.addr (.val ys[i])) := by
    intro i h
    have := hget (i + 1) (by simp [ys] at h ⊢; omega)
    simp only [Nat.zero_add] at this
    rw [this]; simp [vs']
  simp only [runFuncCFG, resetTLit]
  rw [hb]
  obtain ⟨regsE, hE, hv4, hkeepE⟩ := reuse_entry (T := T) (call := call) n regs hc.even haL hx0
    { m with depth := m.depth + 1 }
  have hxE : regsE s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by
    rw [hkeepE _ (fun i => Ne.symm (v_ne_x _ _)) (fun i => Ne.symm (c_ne_x _ _))]; exact hx0
  obtain ⟨regsK, hK, hk3, hkeepK⟩ := reuse_chk (call := call) hT regsE haL hc.ne0 hxE m hs1
  have hxK : regsK s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by
    rw [hkeepK _ (fun i => Ne.symm (k_ne_x _ _))]; exact hxE
  have h01 : ((0#1 : BitVec 1) = 1) = False := by decide
  have h11 : ((1#1 : BitVec 1) = 1) = True := by decide
  simp only [runFrom, hE, Interp.bind_ok, hv4, h01, ite_false, blockOf, List.find?, String.reduceBEq,
    List.mapM_nil, bindInto, Option.pure_def, hK, hk3, h11, ite_true]
  rw [execOps_append]
  -- the object leaves the heap, its fields are held by the running code
  obtain ⟨hd0, hT0, hwsG, hne⟩ := CHeap.detach hh h1
  obtain ⟨-, htok0, -, -, -, -⟩ := reset_unique hh h1 htg (by omega) (m' := m) ⟨rfl, rfl, fun _ _ _ => rfl⟩
  let md : MemoryState := { m with depth := m.depth + 1 }
  have hsel : selK g 0 false (List.range n) = g.ws := by
    rw [← hwl]
    have := range_filterMap_getElem? g.ws
    simpa [selK, Nat.zero_testBit] using this
  have hd : CHeap U md (s ++ t) (selK g 0 false (List.range n) ++ Tl) := by
    rw [hsel]; exact hd0.frame (DFrame.depth [] m (m.depth + 1)) (by simp) (by simp)
  have htok : Token md g :=
    ⟨htok0.even, htok0.ne0, htok0.lt, htok0.len, htok0.size, htok0.obj, htok0.uniq, htok0.count,
      htok0.excl⟩
  have hfa : FieldsAt md g := fun k hk => hc.fields k hk
  have hxK' : regsK "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by rw [← x0_str]; exact hxK
  have hloop := reset_dec_loopF (call := call) hT8 hT hT16 hTp fi hdec hfree hgU 0 (List.range n)
    (4 * n + 10) regsK md (s ++ t) Tl (fun k hk => by simp at hk; omega) hxK' htok hfa hne hd
  let P : MemoryState → Prop := fun m₃ => ∃ (m₀' : MemoryState) (U' G' : List CEnt) (D' : List Nat),
    CountViewD (U'.map CEnt.a) D' m₀' m₃ ∧ HeapInv m₀' ∧ CHeap U' m₃ G' (g.a :: Tl) ∧
    CClosed G' (g.a :: Tl) ∧ RObj R m₀' (tokVal n) g.a ∧ ExtendsV R Tl M m₀' ∧
    total G' (g.a :: Tl) ≤ total (s ++ g :: t) (g.a :: Tl)
  refine OkOrFail.bind (Q := fun p : RuntimeValue × MemoryState =>
      p.1 = .addr (.val ⟨UInt64.ofNat g.a⟩) ∧ P p.2) ?_ ?_
  · refine OkOrFail.bind (Q := fun st : Regs × MemoryState =>
        st.1 s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) ∧ P st.2) ?_ ?_
    · refine OkOrFail.bind hloop ?_
      rintro ⟨regs', m₁⟩ ⟨hkeep', htok', -, G₁, hsub, hch₁, hfr⟩
      simp only at hkeep' htok' hch₁ hfr
      have hx' : regs' s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by
        rw [hkeep' _ (fun i => Ne.symm (a_ne_x _ _)) (fun i => Ne.symm (v_ne_x _ _))]; exact hxK
      have hxs' : ∀ i (h : i < ys.length), regs' s!"x{i + 1}" = some (.addr (.val ys[i])) := by
        intro i h
        rw [hkeep' _ (fun i => Ne.symm (a_ne_x _ _)) (fun i => Ne.symm (v_ne_x _ _)),
          hkeepK _ (fun i => Ne.symm (k_ne_x _ _)),
          hkeepE _ (fun i => Ne.symm (v_ne_x _ _)) (fun i => Ne.symm (c_ne_x _ _))]
        exact hxs i h
      simp only [reuseFill, execOps_cons, execOp, Interp.bind_ok, Interp.pure_eq]
      let regs1 := regs'.set s!"c{n + 5}"
        (.int 64 (.val (BitVec.ofNat 64 (RC.initWord 0 n (ctorBytes n 0 0)))))
      have hx1 : regs1 s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by
        simp only [regs1]; rw [Regs.set_other _ _ (Ne.symm (c_ne_x _ _))]; exact hx'
      have hW : BitVec.ofInt 64 (reuseHW 0 n) = BitVec.ofNat 64 (RC.initWord 0 n (ctorBytes n 0 0)) :=
        BitVec.ofInt_natCast _ _
      have hxs1 : ∀ i (h : i < ys.length), 0 ≤ i → regs1 s!"x{i + 1}" = some (.addr (.val ys[i])) := by
        intro i h _
        simp only [regs1]; rw [Regs.set_other _ _ (Ne.symm (c_ne_x _ _))]; exact hxs' i h
      have hyl : ys.length = n := by simp [ys]
      have hlt8 : g.a + 8 + 8 * n < 2 ^ 64 := by
        obtain ⟨o, -, -, -, hb, hs', hlt'⟩ := hc.obj; have := hc.size; omega
      obtain ⟨regs'', hkeep, hrun⟩ := reuse_loop (T := T) (call := call) s!"x{0}" (n + 6) g.a ys n 0
        regs1 (by omega) (by omega) hx1 (fun i => Ne.symm (a_ne_x _ _)) hxs1
      have hx'' : regs'' s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by
        rw [hkeep _ (fun i => Ne.symm (a_ne_x _ _))]; exact hx1
      have hys : (ys.drop 0).take n = ys := by rw [List.drop_zero, ← hyl, List.take_length]
      have hpa : ptrAt g.a = ⟨UInt64.ofNat g.a⟩ := rfl
      rw [Regs.set_same, Regs.set_other _ _ (Ne.symm (c_ne_x _ _)), hx']
      simp only [hW, ← hpa]
      obtain ⟨o, hoi, hl, -, hob, hos, holt⟩ := htok'.obj
      have hsz' := htok'.size
      have hlive : ∀ b k, g.a ≤ b → b + k ≤ g.a + 8 + 8 * ys.length → LiveHolds m₁ b k :=
        fun b k h1' h2' => ⟨o, Array.mem_of_getElem? hoi, hl, by omega, by omega, by omega⟩
      cases h1s : m₁.llvmStore (ptrAt g.a)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord 0 n (ctorBytes n 0 0))))) with
      | ok m₂ =>
        have := hrun m₂
        rw [hys, Nat.mul_zero, Nat.add_zero] at this
        simp only [Interp.bind_ok]
        rw [this]
        obtain ⟨ho1, -, -, -⟩ := MemoryState.llvmStore_objects h1s
        cases h2s : storeWords m₂ (g.a + 8) ys with
        | ok m₃ =>
          simp only [Interp.map_ok]
          have hfr' : DFrame (s ++ g :: t) m m₁ :=
            (DFrame.depth (s ++ g :: t) m (m.depth + 1)).trans hfr fun e he => by
              rcases List.mem_append.mp he with he | he
              · exact List.mem_append_left _ he
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
          exact .inr ⟨_, rfl, hx'', reset_token_step hv hinv hext hh hcl h1 hwl hn hn256 hfr' htok'
            hch₁ hsub (fun e he => hne e (hsub.subset he)) h1s h2s⟩
        | ub o' =>
          exfalso
          have hlv : LiveHolds m₂ (g.a + 8) (8 * ys.length) := by
            obtain ⟨o', ho', hl', hb1, hb2, hb3⟩ := hlive (g.a + 8) (8 * ys.length) (by omega) (by omega)
            exact ⟨o', by rw [ho1]; exact ho', hl', hb1, hb2, hb3⟩
          obtain ⟨m₃, hm₃⟩ := storeWords_ok ys m₂ (g.a + 8) hlv (by omega)
          rw [hm₃] at h2s; cases h2s
        | fail o' => exact .inl ⟨o', by simp⟩
      | ub o' =>
        exfalso
        obtain ⟨m₂, hm₂⟩ := llvmStore_int_ok (w := 64) (.inr (.inr (.inr rfl)))
          (hlive g.a 8 (Nat.le_refl _) (by omega)) htok'.ne0
          (BitVec.ofNat 64 (RC.initWord 0 n (ctorBytes n 0 0)))
        rw [hm₂] at h1s; cases h1s
      | fail o' => exact .inl ⟨o', by simp⟩
    · rintro ⟨regs2, m2⟩ ⟨hv2, hP⟩
      simp only at hv2 hP ⊢
      rw [hv2]
      exact OkOrFail.ok ⟨rfl, hP⟩
  · rintro ⟨rv, m2⟩ ⟨hrv, hP⟩
    simp only at hrv hP
    subst hrv
    obtain ⟨m₀', U', G', D', h1', h2', h3', h4', h5', h6', h7'⟩ := hP
    exact OkOrFail.ok ⟨rfl, m2, m₀', U', G', D', rfl, h1', h2', h3', h4', h5', h6', h7'⟩
/-- **The reset to a token on an object of count other than `1`**: the reference is released
    (`pg_dec`) and a new token (tag `0`, `n` boxes) joins the counted heap, related to `tokVal n`
    on a view that extends the view before. -/
theorem resetTLit_spec_dec {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {U G : List CEnt} {m M m₀ : MemoryState} {D : List Nat} {L Tl : List Nat}
    {a n : Nat} {ci : CtorInfo} {os : List IVal} (f : Nat)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hext : Extends M m₀)
    (hh : CHeap U m G (a :: ((List.replicate n (⟨1⟩ : Pointer)).map (·.address.toNat) ++ (L ++ Tl))))
    (hcl : CClosed G (a :: ((List.replicate n (⟨1⟩ : Pointer)).map (·.address.toNat) ++ (L ++ Tl))))
    (hn : 0 < n) (hn256 : n < 256) (hcn : ci.size = n) (hci : ci.cidx < 245)
    (hrel0 : RObj R m₀ (.ctor ci os []) a)
    (h1 : refs G (a :: ((List.replicate n (⟨1⟩ : Pointer)).map (·.address.toNat) ++ (L ++ Tl))) a ≠ 1) :
    OkOrFail (runFuncCFG T call (f + 4) (resetTLit n)
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) ::
          (List.replicate n (⟨1⟩ : Pointer)).map fun q => .addr (.val q)).toArray) m)
      fun r => ∃ (m₃ m₀' : MemoryState) (e : CEnt) (G' : List CEnt) (D' : List Nat),
        r.1 = m₃.popFrame m.depth ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat e.a⟩)] ∧ e.a < 2 ^ 64 ∧
        G'.Sublist G ∧ CountViewD ((e :: U).map CEnt.a) D' m₀' m₃ ∧ HeapInv m₀' ∧
        CHeap (e :: U) m₃ (e :: G') (e.a :: (L ++ Tl)) ∧ CClosed (e :: G') (e.a :: (L ++ Tl)) ∧
        total (e :: G') (e.a :: (L ++ Tl)) =
          total G' ((List.replicate n (⟨1⟩ : Pointer)).map (·.address.toNat) ++ (L ++ Tl)) + 1 ∧
        RObj R m₀' (tokVal n) e.a ∧ ExtendsV R (L ++ Tl) M m₀' := by
  let ys : List Pointer := List.replicate n ⟨1⟩
  have hyn : ys.length = n := by simp [ys]
  have hrel : ∀ k (h1 : k < (List.replicate n IVal.erased).length) (h2 : k < ys.length),
      RObj R m₀ (List.replicate n IVal.erased)[k] ys[k].address.toNat := by
    intro k h1 h2
    simp only [ys, List.getElem_replicate]
    rw [RObj]; rfl
  show OkOrFail (runFuncCFG T call (f + 4) (resetTLit n)
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) :: ys.map fun q => .addr (.val q)).toArray) m) _
  obtain ⟨g, hgG, rfl, hc, -, -, -, -, -⟩ := ctor_shape hv hh hcl (by omega) hci List.mem_cons_self hrel0
  have hlt := hc.lt
  have hs : ScalarAt m g.a 4 (refs G (g.a :: (ys.map (·.address.toNat) ++ (L ++ Tl))) g.a) :=
    hc.obj.scalarAt (by omega) (by have := hc.size; omega) hc.count
  have haL : g.a < 2 ^ 64 := by
    obtain ⟨o, -, -, -, hb, hs', hlt'⟩ := hc.obj; omega
  -- the run up to the call of `pg_dec`
  let vs' : List RuntimeValue :=
    RuntimeValue.addr (.val ⟨UInt64.ofNat g.a⟩) :: ys.map fun q => .addr (.val q)
  have hlen : vs'.length = n + 1 := by simp [vs', hyn]
  obtain ⟨regs, hb, hget, -⟩ := bindArgs_xs vs' 0
  rw [hlen] at hb
  have hx0 : regs s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by
    have := hget 0 (by omega); simpa [vs'] using this
  have hxs : ∀ i (h : i < ys.length), regs s!"x{i + 1}" = some (.addr (.val ys[i])) := by
    intro i h
    have := hget (i + 1) (by omega)
    simp only [Nat.zero_add] at this
    rw [this]; simp [vs']
  simp only [runFuncCFG, resetTLit]
  rw [hb]
  obtain ⟨regsE, hE, hv4, hkeepE⟩ := reuse_entry (T := T) (call := call) n regs hc.even haL hx0
    { m with depth := m.depth + 1 }
  have hxE : regsE s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by
    rw [hkeepE _ (fun i => Ne.symm (v_ne_x _ _)) (fun i => Ne.symm (c_ne_x _ _))]; exact hx0
  obtain ⟨regsK, hK, hk3, hkeepK⟩ :=
    reuse_chk_ne (call := call) hT regsE haL hc.ne0 hxE m hs h1
  have hxK : regsK s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by
    rw [hkeepK _ (fun i => Ne.symm (k_ne_x _ _))]; exact hxE
  have h01 : ((0#1 : BitVec 1) = 1) = False := by decide
  simp only [runFrom, hE, Interp.bind_ok, hv4, h01, ite_false, blockOf, List.find?, String.reduceBEq,
    List.mapM_nil, bindInto, Option.pure_def, hK, hk3, execOps_cons, execOp,
    List.mapM_cons, hxK, Option.bind_eq_bind, Option.bind_some]
  -- the call of `pg_dec` on the token
  have hd : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G
      (g.a :: (ys.map (·.address.toNat) ++ (L ++ Tl))) :=
    hh.frame (DFrame.depth [] m _) (by simp) (by simp)
  have hvd : CountViewD (U.map CEnt.a) D m₀ ({ m with depth := m.depth + 1 } : MemoryState) :=
    hv.depth _
  rcases decCall_spec hT8 hT hT16 hTp fi hdec hfree hd haL with
    ⟨op, hop⟩ | ⟨⟨md, rs⟩, hr, hr2, G', hsub, hch', hfr⟩
  · rw [hop]; exact .inl ⟨op, rfl⟩
  simp only at hr2
  subst hr2
  rw [hr]
  simp only [Interp.bind_ok, Interp.pure_eq, execOps_nil]
  have hxs' : ∀ i (h : i < ys.length), (regsK.set s!"k{4}"
      (.addr (.val ⟨UInt64.ofNat g.a⟩))) s!"x{i + 1}" = some (.addr (.val ys[i])) := by
    intro i h
    rw [Regs.set_other _ _ (Ne.symm (k_ne_x _ _)), hkeepK _ (fun i => Ne.symm (k_ne_x _ _)),
      hkeepE _ (fun i => Ne.symm (v_ne_x _ _)) (fun i => Ne.symm (c_ne_x _ _))]
    exact hxs i h
  have hfb := fresh_block (T := T) hcall 0 n ys hyn hn256 _ hxs' md (resetTLit n).blocks f
  simp only [runFrom, freshOps, execOps_cons, execOp, Option.pure_def, Interp.bind_ok,
    List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some, Regs.set_same,
    Interp.pure_eq] at hfb
  simp only [Regs.set_same, Option.bind_some]
  rw [hfb]
  -- the fresh object on the memory after the release
  have hcl0 : CClosed G' (ys.map (·.address.toNat) ++ (L ++ Tl)) := hcl.after hsub hch' hd.sub
  obtain ⟨D1, hvd'⟩ := hvd.ofDFrame hfr fun e he => List.mem_map.mpr ⟨e, hd.sub e he, rfl⟩
  have hcb : ctorBytes ys.length 0 0 = 8 + 8 * ys.length := by simp [ctorBytes]
  rw [← hyn]
  cases ha : md.alloc (UInt64.ofNat (ctorBytes ys.length 0 0)) none with
  | ok r =>
    obtain ⟨m₁, P⟩ := r
    have hPP : (⟨UInt64.ofNat P.address.toNat⟩ : Pointer) = P := by cases P; simp
    obtain ⟨hm1, hPlt, -, h16, h64k⟩ := alloc_ok ha
    have hbn : (UInt64.ofNat (ctorBytes ys.length 0 0)).toNat = ctorBytes ys.length 0 0 :=
      UInt64.toNat_ofNat_of_lt' (by rw [hcb]; have : UInt64.size = 2 ^ 64 := rfl; omega)
    rw [hbn] at hPlt hm1
    have hlive1 : ∀ b k, P.address.toNat ≤ b → b + k ≤ P.address.toNat + ctorBytes ys.length 0 0 →
        LiveHolds m₁ b k := fun b k hb1 hb2 => by
      rw [hm1]
      exact ⟨_, Array.mem_push_self, rfl, hb1, hb2, hPlt⟩
    simp only [Interp.bind_ok]
    cases h1s : m₁.llvmStore (ptrAt P.address.toNat)
        (.int 64 (.val (BitVec.ofNat 64 (RC.initWord 0 ys.length (ctorBytes ys.length 0 0))))) with
    | ok m₂ =>
      simp only [Interp.bind_ok]
      obtain ⟨ho1, -, -, -⟩ := MemoryState.llvmStore_objects h1s
      cases h2 : storeWords m₂ (P.address.toNat + 8) ys with
      | ok m₃ =>
        obtain ⟨hN, hc'⟩ := freshInit_facts ha (by decide : (0 : Nat) < 245) (by omega) h1s h2
        obtain ⟨hch, hcl', htot⟩ := CHeap.alloc hch' hcl0 hN rfl hc'
        obtain ⟨m₀', hv', hext', hinv', hrv⟩ := fresh_view (ci := tokCI n) hvd' hinv (by simp [tokCI]) (by simp [tokCI, hyn])
          (by simp [tokCI]; omega) (by simp [tokCI]) (by simp [tokCI]) (by simp [tokCI]) hrel ha h1s h2
          (by simp only [tokCI]; omega)
        refine .inr ⟨_, rfl, m₃, m₀', _, G', D1.filter (· < m₀.objects.size), rfl, by simp only [hPP], by dsimp only; omega, hsub, ?_,
          hinv', hch, hcl', by simpa [ys] using htot, by simpa [tokVal, ys] using hrv,
          (hext.trans hext').toV R _⟩
        simpa using hv'
      | ub o =>
        exfalso
        have hlv : LiveHolds m₂ (P.address.toNat + 8) (8 * ys.length) := by
          obtain ⟨o', ho', hl', hb1, hb2, hb3⟩ := hlive1 (P.address.toNat + 8) (8 * ys.length)
            (by omega) (by omega)
          exact ⟨o', by rw [ho1]; exact ho', hl', hb1, hb2, hb3⟩
        obtain ⟨m₃, hm₃⟩ := storeWords_ok ys m₂ (P.address.toNat + 8) hlv (by omega)
        rw [hm₃] at h2; cases h2
      | fail o => exact .inl ⟨o, rfl⟩
    | ub o =>
      exfalso
      obtain ⟨m₂, hm₂⟩ := llvmStore_int_ok (w := 64) (.inr (.inr (.inr rfl)))
        (hlive1 P.address.toNat 8 (Nat.le_refl _) (by omega)) (by omega)
        (BitVec.ofNat 64 (RC.initWord 0 ys.length (ctorBytes ys.length 0 0)))
      rw [hm₂] at h1s; cases h1s
    | fail o => exact .inl ⟨o, rfl⟩
  | ub o =>
    exfalso
    unfold MemoryState.alloc at ha
    dsimp only at ha
    split at ha <;> cases ha
  | fail o => exact .inl ⟨o, rfl⟩


/-! ## The reset to a token as a callee -/

/-- The λpure declaration of the reset to a token `_rcb_resett.n`: `reuseDeclV (tokCI n) n` under
    the name of the reset; called with erased arguments for `p1 … pn` it returns `tokVal n`. -/
def resetDeclV (n : Nat) : Decl .impure := { reuseDeclV (tokCI n) n with name := RCB.resetTName n }

theorem callDecl_resetDeclV {Pg : IProg} {n : Nat}
    (hd : Pg.decl? (RCB.resetTName n) = some (resetDeclV n)) (v0 : IVal) :
    callDecl Pg 3 (RCB.resetTName n) (v0 :: List.replicate n .erased) = .ok (tokVal n) := by
  let ci := tokCI n
  let vs : List IVal := List.replicate n .erased
  have hvl : vs.length = n := by simp [vs]
  have hcn : ci.size = n := rfl
  let qs : List FVarId := (List.range n).map fun i => reuseParam ci.cidx n (i + 1)
  have hps : declParams (resetDeclV n) = reuseParam ci.cidx n 0 :: qs := by
    simp only [declParams, resetDeclV, reuseDeclV, List.toList_toArray, List.map_map, qs]
    rw [List.range_succ_eq_map]
    simp [Function.comp_def, ci]
  have hnd : qs.Nodup := by
    refine List.Pairwise.map _ (fun i j hij h => hij ?_) List.nodup_range
    have := reuseParam_inj h; omega
  have hql : qs.length = vs.length := by simp [qs, hvl]
  have hav := argVals_bindParams [(reuseParam ci.cidx n 0, v0)] qs vs hnd hql
  show callDecl Pg 3 (RCB.resetTName n) (v0 :: vs) = .ok (.ctor ci vs [])
  simp only [callDecl, hd]
  rw [hps]
  simp only [resetDeclV, reuseDeclV, List.size_toArray, List.length_map, List.length_range,
    List.length_cons, hvl, beq_self_eq_true, ite_true, bindParams_cons]
  simp only [qs] at hav ⊢
  simp only [evalCode, evalLet, argVals, hav, bind, Res.bind,
    hvl, hcn, beq_self_eq_true, ite_true, IEnv.find?_cons, Res.ofOption, ci]

theorem sigT_resetDeclV {Pg : IProg} {n : Nat} (hd : Pg.decl? (RCB.resetTName n) = some (resetDeclV n)) :
    SigT Pg (RCB.resetTName n) (resetDeclV n) (List.replicate (n + 1) .obj) .obj := by
  have key : ∀ l : List Nat, (l.map fun i =>
      ({ fvarId := reuseParam (tokCI n).cidx n i, binderName := `p, type := RCB.objTy,
          borrow := false } : Param .impure)).mapM (fun p => rtyOf p.type) =
        .ok (List.replicate l.length .obj) := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, List.mapM_cons, ih]
      rfl
  refine ⟨hd, ⟨_, rfl⟩, ?_, rfl⟩
  have := key (List.range (n + 1))
  rw [List.length_range] at this
  simpa only [resetDeclV, reuseDeclV, List.toList_toArray] using this

/-- **The run of the reset to a token meets the post-condition of `CallSpecCV`**, for every number
    `0 < n < 256` of fields: on an object related to a constructor value with `n` object fields
    and `n` boxes, it returns a token related to `tokVal n`; in place when the object is held only
    by the running code (its fields released), otherwise after `pg_dec` in a new token. -/
theorem resetTLit_runSpecV {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {Pg : IProg} {n : Nat} (fr : Nat)
    (hdecl : ∀ v0 : IVal, ∃ kn, callDecl Pg kn (RCB.resetTName n) (v0 :: List.replicate n .erased) =
      .ok (tokVal n))
    (hn : 0 < n) (hn256 : n < 256)
    (U G : List CEnt) (as Tx : List Nat) (vs : List IVal) (k : Nat) (m m₀ : MemoryState)
    (D : List Nat) (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hvl : vs.length = as.length) (hlen : as.length = n + 1)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (has : ∀ a ∈ as, a < 2 ^ 64) (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx))
    (hbud : total G (as ++ Tx) + ((fun _ => 0) vs + k) < 2 ^ 32)
    (hpre : ∃ (ci : CtorInfo) (os : List IVal), vs = .ctor ci os [] :: List.replicate n .erased ∧
      ci.size = n ∧ ci.cidx < 245) :
    OkOrFail (runFuncCFG T call (fr + 4) (resetTLit n)
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, callDecl Pg kf (RCB.resetTName n) vs = .ok w) ∧ IVal.FirstClass w ∧
        ∃ p, r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ ExtendsV R Tx m₀ m₀' ∧
          RObj R m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32 := by
  obtain ⟨ci, os, rfl, hcn, hci⟩ := hpre
  obtain ⟨a, as', rfl⟩ : ∃ a as', as = a :: as' := by
    cases as with
    | nil => simp at hlen
    | cons a as' => exact ⟨a, as', rfl⟩
  have hlen' : as'.length = n := by simpa using hlen
  -- the box arguments
  have has' : as' = List.replicate n 1 := by
    apply List.ext_getElem (by simp [hlen'])
    intro j h1 h2
    have := hrel (j + 1) (by simp; omega) (by simp; omega)
    simp only [List.getElem_cons_succ, List.getElem_replicate] at this
    rw [RObj] at this
    rw [this, List.getElem_replicate]; rfl
  subst has'
  have hrel0 : RObj R m₀ (.ctor ci os []) a := hrel 0 (by simp) (by simp)
  have ha : a < 2 ^ 64 := has a List.mem_cons_self
  have hargs : ((a :: List.replicate n 1).map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray =
      (RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) ::
        (List.replicate n (⟨1⟩ : Pointer)).map fun q => .addr (.val q)).toArray := by
    simp only [List.map_cons, List.map_replicate]; rfl
  have hbm : (List.replicate n (⟨1⟩ : Pointer)).map (·.address.toNat) = List.replicate n 1 := by
    simp
  have hbox : ∀ p ∈ List.replicate n 1, p % 2 = 1 := fun p hp => by
    rw [(List.mem_replicate.mp hp).2]
  obtain ⟨kn, hkn⟩ := hdecl (.ctor ci os [])
  rw [hargs]
  have hpop : ∀ (U' G' : List CEnt) (m₀' m₃ : MemoryState) (D' : List Nat) (L : List Nat),
      CountViewD (U'.map CEnt.a) D' m₀' m₃ → CHeap U' m₃ G' L →
      (∃ D'', CountViewD (U'.map CEnt.a) D'' m₀' (m₃.popFrame m.depth)) ∧
        CHeap U' (m₃.popFrame m.depth) G' L := fun U' G' m₀' m₃ D' L hv' hch' =>
    ⟨hv'.ofDFrame (DFrame.popFrame [] m₃ m.depth) (by simp),
      hch'.frame (DFrame.popFrame [] m₃ m.depth) (by simp) (by simp)⟩
  by_cases h1 : refs G (a :: (List.replicate n 1 ++ Tx)) a = 1
  · -- in place
    refine (resetTLit_spec_inplace hT8 hT hT16 hTp fi hdec hfree (fr + 1) hv hinv (Extends.refl m₀)
      hch hcl hn hn256 hcn hci hrel0 h1).mono ?_
    rintro r ⟨hr2, m₃, m₀', U', G', D', hr1, hv', hinv', hch', hcl', hrv, hext', htot⟩
    obtain ⟨⟨D'', hvp⟩, hchp⟩ := hpop U' G' m₀' m₃ D' _ hv' hch'
    have hchp' : CHeap U' (m₃.popFrame m.depth) G' (a :: Tx) := by
      have := hchp.perm (List.perm_middle (l₁ := List.replicate n 1) (a := a) (l₂ := Tx)).symm
      exact CHeap.drop_odd _ hbox this
    refine ⟨_, ⟨kn, hkn⟩, trivial, a, hr2, ha, U', m₀', D'', G', by rw [hr1]; exact hvp, hinv',
      ⟨hext'.objects, hext'.globalAt, hext'.globals,
        fun v b hb => hext'.vals v b (List.mem_append_right _ hb)⟩, hrv, by rw [hr1]; exact hchp',
      fun q hq => hcl' q (by
        rcases List.mem_append.mp hq with hq | hq
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact List.mem_append_left _ List.mem_cons_self
          · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ hq))
        · exact List.mem_append_right _ hq), ?_⟩
    simp only [total, List.length_cons, List.length_append, List.length_replicate] at htot hbud ⊢
    omega
  · -- shared: `pg_dec`, then a new token
    have hh : CHeap U m G (a :: ((List.replicate n (⟨1⟩ : Pointer)).map (·.address.toNat) ++ ([] ++ Tx))) := by
      rw [hbm]; exact hch
    have hcl0 : CClosed G (a :: ((List.replicate n (⟨1⟩ : Pointer)).map (·.address.toNat) ++ ([] ++ Tx))) := by
      rw [hbm]; exact hcl
    have h1' : refs G (a :: ((List.replicate n (⟨1⟩ : Pointer)).map (·.address.toNat) ++ ([] ++ Tx))) a ≠ 1 := by
      rw [hbm]; exact h1
    refine (resetTLit_spec_dec hT8 hT hT16 hTp fi hdec hfree hcall fr hv hinv (Extends.refl m₀) hh hcl0
      hn hn256 hcn hci hrel0 h1').mono ?_
    rintro r ⟨m₃, m₀', e, G', D', hr1, hr2, hea, hsub, hv', hinv', hch', hcl', htot, hrv, hext'⟩
    obtain ⟨⟨D'', hvp⟩, hchp⟩ := hpop (e :: U) (e :: G') m₀' m₃ D' _ hv' hch'
    refine ⟨_, ⟨kn, hkn⟩, trivial, e.a, hr2, hea, e :: U, m₀', D'', e :: G', by rw [hr1]; exact hvp,
      hinv', hext', hrv, by rw [hr1]; exact hchp, hcl', ?_⟩
    have hs := sum_length_sublist hsub
    have : total (e :: G') (e.a :: Tx) ≤ total G ((a :: List.replicate n 1) ++ Tx) := by
      change total (e :: G') (e.a :: ([] ++ Tx)) ≤ _
      rw [htot, hbm]
      simp only [total, List.length_cons, List.length_append, List.length_nil] at hs ⊢
      omega
    omega

/-- **The reset to a token is a callee of the generalised specification `CallSpecCV`**. -/
theorem resetTLit_callSpecV {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {Pg : IProg} {n fr : Nat}
    (hre : ∀ args m, call (sym (mangle (nameStr (RCB.resetTName n)))) args m =
      runFuncCFG T call (fr + 4) (resetTLit n) args m)
    (hd : Pg.decl? (RCB.resetTName n) = some (resetDeclV n)) (hn : 0 < n) (hn256 : n < 256) :
    CallSpecCV R Pg call (RCB.resetTName n) (n + 1) (fun _ => 0)
      (fun vs => ∃ (ci : CtorInfo) (os : List IVal), vs = .ctor ci os [] :: List.replicate n .erased ∧
        ci.size = n ∧ ci.cidx < 245) := by
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv _ hvl hlen hrel has hch hcl hbud hpre => ?_⟩
  rw [hre]
  exact resetTLit_runSpecV hT8 hT hT16 hTp fi hdec hfree hcall fr
    (fun v0 => ⟨3, callDecl_resetDeclV hd v0⟩) hn hn256
    U G as Tx vs k m m₀ D hv hinv hvl hlen hrel has hch hcl hbud hpre

/-- **The fragment rule of the reset to a token** `let d := _rcb_resett.n x b₁ … bₙ; k` (the
    `callV` rule with `resetTLit_callSpecV`): `x`, related to a constructor value with `n` object
    fields, and the erased `b₁ … bₙ` are consumed; the result is related to `tokVal n`. -/
theorem RCFragLV.reset {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {Pg : IProg} {Tx : List Nat} {n fr : Nat}
    (hre : ∀ args m, call (sym (mangle (nameStr (RCB.resetTName n)))) args m =
      runFuncCFG T call (fr + 4) (resetTLit n) args m)
    (hd : Pg.decl? (RCB.resetTName n) = some (resetDeclV n)) (hn : 0 < n) (hn256 : n < 256)
    {env : Compiler.Env} {ρ : IEnv} {x : FVarId} {bs O V V' J : List FVarId} {B Bk : Nat}
    {d : LetDecl .impure} {k : Code .impure} {args : Array (Arg .impure)} {ci : CtorInfo}
    {os : List IVal}
    (hval : d.value = .fap (RCB.resetTName n) args) (hty : rtyOf d.type = .ok .obj)
    (hargs : args.toList = (x :: bs).map Arg.fvar)
    (hrel : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) (x :: bs)
      (.ctor ci os [] :: List.replicate n .erased))
    (hcn : ci.size = n) (hci : ci.cidx < 245)
    (hobj : ∀ y ∈ x :: bs, ∃ q, env.vars[y]? = some (q, .obj))
    (hlen : bs.length = n) (hV' : ∀ y ∈ V', y ∈ O) (hdO : d.fvarId ∉ O) (hdV : d.fvarId ∉ V')
    (hB : Bk ≤ B) (hkeep : KeepOK env ρ J O) (hJ : ∀ x ∈ J, NotIn x k)
    (hk : ∀ r w, IVal.FirstClass w → RCFragLV R Pg call Tx
      { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: junkEnv J ρ)
      (d.fvarId :: O) V' Bk k) :
    RCFragLV R Pg call Tx env ρ ((x :: bs) ++ O) V B (.let d k) := by
  have hspec := resetTLit_callSpecV (R := R) hT8 hT hT16 hTp fi hdec hfree hcall hre hd hn hn256
  rw [show n + 1 = (List.replicate (n + 1) RTy.obj).length by simp] at hspec
  exact RCFragLV.callV env ρ (x :: bs) O V V' B (fun _ => 0) _ Bk d k _ args
    (.ctor ci os [] :: List.replicate n .erased) (resetDeclV n) (List.replicate (n + 1) .obj) J hval hty
    hargs hrel hobj (sigT_resetDeclV hd) (fun t ht => (List.mem_replicate.mp ht).2) (by simp [hlen])
    hspec ⟨ci, os, rfl, hcn, hci⟩ hV' hdO hdV (by omega) hkeep hJ hk

end PureVeir.Proof
