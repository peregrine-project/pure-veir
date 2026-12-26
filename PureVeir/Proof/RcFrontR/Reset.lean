module

public import PureVeir.Proof.RcFrontR.Fill
public import PureVeir.Proof.RcReuse.Reset
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The emitted reset on the counted heap with number objects

The text of `RcReuse/Reset.lean` over the heap of `RcFrontR/Heap.lean`, for `pg_dec` of any mode (`decM`) and any
`pg_free` with `FreeOK`. The object of a reset has a tag below 245, so it is a constructor object and no number
object. Its fields can be numbers: `pg_dec` and `pg_inc` of the runtime count them.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

attribute [local instance] rankAny

/-- The lemmas about `Held` carry an argument that they do not use. -/
local instance : PureVeir.Proof.RcMain.Live.LiveB := ⟨False, 0⟩

export PureVeir.Proof.RcMain.Live.Reu (TokRes)

theorem total_cons (G : List CEnt) (L : List Nat) (p : Nat) : total G (p :: L) = total G L + 1 := by
  simp only [total, List.length_cons]; omega

variable {T : MTy → TypeAttr} {call : CallOracle} [NumM] [LiveB] {K : List CEnt}

/-- The tag byte of a counted entry survives a frame of `pg_inc` and `pg_dec`. -/
theorem tag_frame {X : List Nat} {U G : List CEnt} {m m' : MemoryState} {Tk : List Nat} {g : CEnt}
    (h : Free.CHeapX X U m G Tk) (hgG : g ∈ G) (hf : DFrame G m m') {t : Nat}
    (ht : BytesVal m (g.a + 7) 1 t) : BytesVal m' (g.a + 7) 1 t := by
  have hgU := h.sub g hgG
  have hg8 := h.udisj.size g hgU
  refine hf.byteVal ht ?_ fun e he => ?_
  · have := (h.obj g hgG).lt
    omega
  · have heU := h.sub e he
    have he8 := h.udisj.size e heU
    by_cases hea : e.a = g.a
    · right; omega
    · rcases (h.udisj.disj e heU g hgU hea).2 with h1 | h1
      · right; omega
      · left; omega

/-- **A reference related to a constructor value with object fields** is a counted constructor object with that
    tag and as many field words, the fields related on the view. -/
theorem ctor_shape {R : RtCtx} [NoKinds R] {X : List Nat} {U G : List CEnt} {m m₀ : MemoryState} {D Tk : List Nat}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hh : Free.CHeapX X U m G Tk) (hcl : CClosed G Tk)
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
    (hh.obj e he).cObj_of_header hv hh.udisj heU hhd hci
  have hwl : e.ws.length = ci.size := hc.len_eq hv hh.udisj.toOld heU hhd
  refine ⟨e, he, rfl, hc, hwl, ?_, ?_, hlen, fun k hk1 hk2 => ?_⟩
  · have := hc.size; rw [hwl] at this; exact this
  · exact (hh.obj e he).tag_of_header hv hh.udisj heU hhd
  · rw [RFields_iff] at hrf
    obtain ⟨q, hq, hrq⟩ := hrf k hk1
    unfold ctorObjOff at hq
    rw [show e.a + (8 + 8 * 0) + 8 * k = e.a + 8 + 8 * k by omega] at hq
    have hqe := hc.field_view hv hh.udisj.toOld heU hk2 hq
    rw [← hqe]; exact hrq

/-- **The decrements of the fields of an object `g` that left the heap.** -/
theorem dec_loopX {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fd : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decM args m)
    (hfree : FreeOK call)
    {X : List Nat} {U : List CEnt} {g : CEnt} (hgU : g ∈ U) (M : Nat) :
    ∀ (ks : List Nat) (c : Nat) (regs : Regs) (m : MemoryState) (G : List CEnt) (L : List Nat),
      (∀ k ∈ ks, k < g.ws.length) → regs "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) →
      CObj m g 1 → (∀ e ∈ G, e.a ≠ g.a) → CHeapX K X U m G (selK g M false ks ++ L) →
      OkOrFail (execOps T call (rmOps "pg_dec" false M ks c) (regs, m)) fun r =>
        (∀ s, (∀ i : Nat, s ≠ s!"a{i}") → (∀ i : Nat, s ≠ s!"v{i}") → r.1 s = regs s) ∧
          CObj r.2 g 1 ∧ ∃ G', G'.Sublist G ∧ CHeapX K X U r.2 G' L ∧ DFrame G m r.2
  | [], c, regs, m, G, L, _, _, hc, _, h => by
    simp only [rmOps, execOps_nil]
    exact .ok ⟨fun _ _ _ => rfl, hc, G, List.Sublist.refl _, by simpa [selK] using h, DFrame.refl G m⟩
  | k :: ks, c, regs, m, G, L, hks, hx, hc, hne, h => by
    have hk := hks k (by simp)
    have hks' : ∀ k ∈ ks, k < g.ws.length := fun k' hk' => hks k' (by simp [hk'])
    by_cases hb : M.testBit k = false
    · have hsel : selK g M false (k :: ks) = g.ws[k] :: selK g M false ks := by
        simp [selK, hb, List.getElem?_eq_getElem hk]
      rw [hsel] at h
      simp only [rmOps, hb, ite_true]
      rw [execOps_append]
      have hlt := hc.lt
      have hsz := hc.size
      have hw : WordAt m (g.a + 8 + 8 * k) g.ws[k] := hc.obj.scalarAt (by omega) (by omega) (hc.fields k hk)
      have hwl : g.ws[k] < 2 ^ 64 := hw.1
      have hL := llvmLoad_ptr_of_wordAt hw (by omega) hTp
      have hg' := gep_field g.a k (by omega)
      have hD := decCall_spec hT8 hT hT16 hTp fd hdec hfree h hwl
      refine OkOrFail.bind (Q := fun r : Regs × MemoryState =>
          (∀ s, (∀ i : Nat, s ≠ s!"a{i}") → (∀ i : Nat, s ≠ s!"v{i}") → r.1 s = regs s) ∧
          ∃ G'', G''.Sublist G ∧ CHeapX K X U r.2 G'' (selK g M false ks ++ L) ∧ DFrame G m r.2) ?_ ?_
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
        have hc' : CObj m' g 1 := hfr.cObj hc
          (fun e he => h.udisj.disj g hgU e (h.sub e he) (fun hh => hne e he hh.symm))
          (fun e he => by have := h.udisj.size e (h.sub e he); omega)
        have hx'' : regs' "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by
          rw [hx' "x0" (fun i => Ne.symm (a_ne_x0 i)) (fun i => Ne.symm (v_ne_x0 i))]; exact hx
        refine (dec_loopX hT8 hT hT16 hTp fd hdec hfree hgU M ks (c + 3) regs' m' G'' L hks'
          hx'' hc' (fun e he => hne e (hsub.subset he)) hch).mono ?_
        rintro r ⟨h1, h2, G3, hs3, hc3, hf3⟩
        exact ⟨fun s hsa hsv => (h1 s hsa hsv).trans (hx' s hsa hsv), h2, G3, hs3.trans hsub, hc3,
          hfr.trans hf3 (fun e he => hsub.subset he)⟩
    · have hsel : selK g M false (k :: ks) = selK g M false ks := by simp [selK, hb]
      rw [hsel] at h
      simp only [rmOps, hb]
      exact dec_loopX hT8 hT hT16 hTp fd hdec hfree hgU M ks c regs m G L hks' hx hc hne h

/-- **The increments of the fields in the mask**, on the path of a shared object. -/
theorem inc_loopX {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {X : List Nat} {U G : List CEnt} {g : CEnt} (hg : g ∈ G) (M : Nat) {tg : Nat} (h245 : tg < 245) :
    ∀ (ks : List Nat) (c : Nat) (regs : Regs) (m : MemoryState) (L : List Nat),
      (∀ k ∈ ks, k < g.ws.length) → regs "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) →
      CHeapX K X U m G L → BytesVal m (g.a + 7) 1 tg → CClosed G L →
      total G L + (selK g M true ks).length < 2 ^ 32 →
      OkOrFail (execOps T call (rmOps "pg_inc" true M ks c) (regs, m)) fun r =>
        r.1 "x0" = regs "x0" ∧ CHeapX K X U r.2 G ((selK g M true ks).reverse ++ L) ∧
          CClosed G ((selK g M true ks).reverse ++ L) ∧ DFrame G m r.2
  | [], c, regs, m, L, _, _, h, _, hcl, hb => by
    simp only [rmOps, execOps_nil, selK, List.filterMap_nil, List.reverse_nil, List.nil_append]
    exact .ok ⟨rfl, h, hcl, DFrame.refl G m⟩
  | k :: ks, c, regs, m, L, hks, hx, h, htg, hcl, hb => by
    have hk := hks k (by simp)
    have hks' : ∀ k ∈ ks, k < g.ws.length := fun k' hk' => hks k' (by simp [hk'])
    by_cases hbit : M.testBit k = true
    · have hsel : selK g M true (k :: ks) = g.ws[k] :: selK g M true ks := by
        simp [selK, hbit, List.getElem?_eq_getElem hk]
      rw [hsel] at hb ⊢
      simp only [rmOps, hbit, ite_true]
      rw [execOps_append]
      have hc := (h.obj g hg).cObj_of_tag htg h245
      have hlt := hc.lt
      have hsz := hc.size
      have hw : WordAt m (g.a + 8 + 8 * k) g.ws[k] :=
        hc.obj.scalarAt (by omega) (by omega) (hc.fields k hk)
      have hwl : g.ws[k] < 2 ^ 64 := hw.1
      have hL := llvmLoad_ptr_of_wordAt hw (by omega) hTp
      have hg' := gep_field g.a k (by omega)
      have hp : g.ws[k] ∈ L ++ G.flatMap CEnt.ws :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, List.getElem_mem hk⟩)
      obtain ⟨m', hcall, hch', hfr⟩ := incCall_spec hT fi hinc h hcl (.inr hp)
        (by simp at hb; omega) hwl
      let regs1 := ((regs.set s!"a{c}" (.addr (.val (ptrAt (g.a + 8 + 8 * k))))).set
        s!"v{c + 1}" (.addr (.val ⟨UInt64.ofNat g.ws[k]⟩))).set s!"v{c + 2}"
          (.addr (.val ⟨UInt64.ofNat g.ws[k]⟩))
      have hx1 : regs1 "x0" = regs "x0" := by
        simp only [regs1]
        rw [Regs.set_other _ _ (Ne.symm (v_ne_x0 _)), Regs.set_other _ _ (Ne.symm (v_ne_x0 _)),
          Regs.set_other _ _ (Ne.symm (a_ne_x0 _))]
      have hstep : execOps T call [MOp.gep s!"a{c}" "x0" ((8 + 8 * k : Nat) : Int),
          MOp.load s!"v{c + 1}" MTy.ptr s!"a{c}",
          MOp.call s!"v{c + 2}" MTy.ptr "pg_inc" [(s!"v{c + 1}", MTy.ptr)]] (regs, m) =
            .ok (regs1, m') := by
        simp only [execOps_cons, execOp, hx, hg', Interp.bind_ok, Regs.set_same, hL,
          Interp.pure_eq, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some]
        rw [hcall]
        rfl
      rw [hstep, Interp.bind_ok]
      have hcl' : CClosed G (g.ws[k] :: L) := hcl.cons_field hg (List.getElem_mem hk)
      have hb' : total G (g.ws[k] :: L) + (selK g M true ks).length < 2 ^ 32 := by
        rw [total_cons]; simp at hb; omega
      refine (inc_loopX hT hTp fi hinc hg M h245 ks (c + 3) regs1 m' (g.ws[k] :: L) hks'
        (hx1.trans hx) hch' (tag_frame h.toCHeapX hg hfr htg) hcl' hb').mono ?_
      rintro r ⟨h1, h2, h3, h5⟩
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ⟨h1.trans hx1, h2, h3, hfr.trans h5 fun e he => he⟩
    · have hsel : selK g M true (k :: ks) = selK g M true ks := by simp [selK, hbit]
      rw [hsel] at hb ⊢
      simp only [rmOps, hbit]
      exact inc_loopX hT hTp fi hinc hg M h245 ks c regs m L hks' hx h htg hcl hb

/-- The run of the emitted reset on an object of count one, up to the last store. -/
theorem resetLit_unique {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fd : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decM args m)
    (hfree : FreeOK call)
    (name : String) (n M : Nat) {U s t : List CEnt} {m : MemoryState} {Tk : List Nat} {g : CEnt}
    (h : CHeap K U m (s ++ g :: t) (g.a :: Tk)) (h1 : refs (s ++ g :: t) (g.a :: Tk) g.a = 1)
    {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg < 245) (hn : g.ws.length = n) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) (resetMLitG name n M) #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m)
      fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat g.a⟩)] ∧ ∃ m' m₁ G', r.1 = m₁.popFrame m.depth ∧
        G'.Sublist (s ++ t) ∧ CHeapX K [g.i] U m' G' (selK g M true (List.range n) ++ Tk) ∧
        DFrame (s ++ t) m m' ∧ CObj m' g 1 ∧
        m'.llvmStore (ptrAt (g.a + 6)) (.int 8 (.val 0#8)) = .ok m₁ := by
  have hgG : g ∈ s ++ g :: t := by simp
  have hgU : g ∈ U := h.sub g hgG
  have hc : CObj m g 1 := ((h1 ▸ h.obj g hgG : CAny m g 1)).cObj_of_tag htg h245
  have hlt := hc.lt
  have hsz := hc.size
  have hs1 : ScalarAt m g.a 4 1 := hc.obj.scalarAt (Nat.le_refl _) (by omega) hc.count
  have hP : (⟨UInt64.ofNat g.a⟩ : Pointer).address.toNat = g.a :=
    UInt64.toNat_ofNat_of_lt (show g.a < 2 ^ 64 by omega)
  have hL := load_depth_i32' hT (a := ⟨UInt64.ofNat g.a⟩) (m := m) (w := 1)
    (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hs1)
  obtain ⟨hd0, -, -, hne⟩ := h.detach h1 (cObj_arrI hc)
  let md : MemoryState := { m with depth := m.depth + 1 }
  have hd : CHeapX K [g.i] U md (s ++ t)
      (selK g M false (List.range n) ++ (selK g M true (List.range n) ++ Tk)) := by
    have := hd0.frame (DFrame.depth [] m (m.depth + 1)) (by simp) (by simp)
    refine this.perm ?_
    rw [← List.append_assoc, ← hn]
    exact (ws_perm_selK g M).append_right _
  have hcd : CObj md g 1 := (DFrame.depth [] m (m.depth + 1)).cObj hc (by simp) (by simp)
  have hicmp : (LLVM.Int.val (BitVec.ofNat 32 1)).icmp (LLVM.Int.val (BitVec.ofInt 32 1))
      LLVM.IntPred.eq = LLVM.Int.val 1#1 := by decide
  have h11 : ((1#1 : BitVec 1) = 1) = True := by decide
  simp only [runFuncCFG, resetMLitG, bindArgs, Option.map, runFrom,
    execOps_cons, execOp, Regs.set_same, hL, Interp.bind_ok, Interp.pure_eq]
  simp only [Regs.int, regs_set_apply, String.reduceEq, ↓reduceIte, ↓reduceDIte, LLVM.IntPred.fromNat,
    hicmp, h11, blockOf, List.find?, String.reduceBEq, List.mapM_nil, Option.pure_def, bindInto,
    Interp.bind_ok, execOps_nil]
  rw [execOps_append]
  let regsS : Regs := (((Regs.set (fun _ => none) "x0" (.addr (.val ⟨UInt64.ofNat g.a⟩))).set "v1"
    (.int 32 (.val 1#32))).set "c2" (.int 32 (.val (BitVec.ofInt 32 1)))).set "v3" (.int 1 (.val 1#1))
  have hxS : regsS "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by simp [regsS, regs_set_apply]
  have hloop := dec_loopX (call := call) hT8 hT hT16 hTp fd hdec hfree hgU M (List.range n) 4 regsS md
    (s ++ t) (selK g M true (List.range n) ++ Tk) (fun k hk => by simp at hk; omega) hxS hcd hne hd
  let P : MemoryState → Prop := fun m₁ => ∃ m' G', G'.Sublist (s ++ t) ∧
    CHeapX K [g.i] U m' G' (selK g M true (List.range n) ++ Tk) ∧ DFrame (s ++ t) m m' ∧ CObj m' g 1 ∧
    m'.llvmStore (ptrAt (g.a + 6)) (.int 8 (.val 0#8)) = .ok m₁
  refine OkOrFail.bind (Q := fun p : RuntimeValue × MemoryState =>
      p.1 = .addr (.val ⟨UInt64.ofNat g.a⟩) ∧ P p.2) ?_ ?_
  · refine OkOrFail.bind (Q := fun st : Regs × MemoryState =>
        st.1 "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) ∧ P st.2) ?_ ?_
    · refine OkOrFail.bind hloop ?_
      rintro ⟨regs', m'⟩ ⟨hx', hc', G', hsub, hch, hfr⟩
      simp only at hx' hc' hch hfr
      have hx' : regs' "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by
        rw [hx' "x0" (fun i => Ne.symm (a_ne_x0 i)) (fun i => Ne.symm (v_ne_x0 i))]; exact hxS
      have hg6 := ptr_add6 (a := g.a) (by omega)
      have hz : BitVec.ofInt 8 0 = 0#8 := by decide
      have e1 : s!"c{rmNext false M (List.range n) 4}" ≠ s!"a{rmNext false M (List.range n) 4 + 1}" :=
        c_ne_a _ _
      simp only [execOps_cons, execOp, Regs.set_same, Regs.set_other _ _ e1,
        Regs.set_other _ _ (Ne.symm (c_ne_x0 _)), hx', hg6, hz, Interp.bind_ok]
      cases hst : m'.llvmStore (ptrAt (g.a + 6)) (.int 8 (.val 0#8)) with
      | ok m₁ =>
        simp only [Interp.bind_ok, Interp.pure_eq]
        refine OkOrFail.ok ⟨?_, m', G', hsub, hch, ?_, hc', hst⟩
        · dsimp only
          rw [Regs.set_other _ _ (Ne.symm (a_ne_x0 _)), Regs.set_other _ _ (Ne.symm (c_ne_x0 _)), hx']
        · exact (DFrame.depth (s ++ t) m (m.depth + 1)).trans hfr fun e he => he
      | ub o =>
        exfalso
        obtain ⟨o', hoi, hl, -, hob, hos, holt⟩ := hc'.obj
        obtain ⟨m'', hm''⟩ := llvmStore_int_ok (m := m') (a := g.a + 6) (w := 8) (.inl rfl)
          ⟨o', Array.mem_of_getElem? hoi, hl, by omega, by omega, by omega⟩ (by omega) 0#8
        rw [hm''] at hst; cases hst
      | fail o => exact .inl ⟨o, rfl⟩
    · rintro ⟨regs2, m2⟩ ⟨hv, hP⟩
      simp only at hv hP ⊢
      rw [hv]
      exact OkOrFail.ok ⟨rfl, hP⟩
  · rintro ⟨rv, m2⟩ ⟨hv, m', G', h1', h2', h3', h4', h5'⟩
    simp only at hv h5'
    subst hv
    exact OkOrFail.ok ⟨rfl, m', m2, G', rfl, h1', h2', h3', h4', h5'⟩

/-- The run of the emitted reset on a shared object. -/
theorem resetLit_shared {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fd : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decM args m)
    (hfree : FreeOK call)
    (name : String) (n M : Nat) {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {g : CEnt}
    (h : CHeap K U m G (g.a :: Tk)) (hg : g ∈ G) (hcl : CClosed G (g.a :: Tk))
    {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg < 245)
    (hb : total G (g.a :: Tk) + (selK g M true (List.range n)).length < 2 ^ 32) (hn : g.ws.length = n)
    (h2 : refs G (g.a :: Tk) g.a ≠ 1) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 2) (resetMLitG name n M) #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m)
      fun r => r.2 = #[.addr (.val (ptrAt 1))] ∧ ∃ m₁ G', r.1 = m₁.popFrame m.depth ∧
        G'.Sublist G ∧ CHeap K U m₁ G' (selK g M true (List.range n) ++ Tk) ∧ DFrame G m m₁ := by
  have hc := (h.obj g hg).cObj_of_tag htg h245
  have hlt := hc.lt
  have hsz := hc.size
  have hs1 : ScalarAt m g.a 4 (refs G (g.a :: Tk) g.a) :=
    hc.obj.scalarAt (Nat.le_refl _) (by omega) hc.count
  have hP : (⟨UInt64.ofNat g.a⟩ : Pointer).address.toNat = g.a :=
    UInt64.toNat_ofNat_of_lt (show g.a < 2 ^ 64 by omega)
  have hL := load_depth_i32' hT (a := ⟨UInt64.ofNat g.a⟩) (m := m)
    (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hs1)
  have hr32 : refs G (g.a :: Tk) g.a < 2 ^ 32 := hs1.1
  have hd : CHeap K U ({ m with depth := m.depth + 1 } : MemoryState) G (g.a :: Tk) :=
    h.frame (DFrame.depth [] m _) (by simp) (by simp)
  simp only [runFuncCFG, resetMLitG, bindArgs, Option.map, runFrom,
    execOps_cons, execOp, Regs.set_same, hL, Interp.bind_ok, Interp.pure_eq]
  have hicmp : (LLVM.Int.val (BitVec.ofNat 32 (refs G (g.a :: Tk) g.a))).icmp
      (LLVM.Int.val (BitVec.ofInt 32 1)) LLVM.IntPred.eq = LLVM.Int.val 0#1 := by
    have hne : BitVec.ofNat 32 (refs G (g.a :: Tk) g.a) ≠ BitVec.ofInt 32 1 := by
      intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat, BitVec.ofInt_ofNat] at this
      rw [Nat.mod_eq_of_lt hr32] at this
      exact h2 (by simpa using this)
    have hbf : (BitVec.ofNat 32 (refs G (g.a :: Tk) g.a) == BitVec.ofInt 32 1) = false := by
      simpa using hne
    simp only [LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, hbf]
    rfl
  have h01 : ((0#1 : BitVec 1) = 1) = False := by decide
  simp only [Regs.int, regs_set_apply, String.reduceEq, ↓reduceIte, ↓reduceDIte, LLVM.IntPred.fromNat,
    hicmp, h01, blockOf, List.find?, String.reduceBEq, List.mapM_nil, Option.pure_def, bindInto,
    Interp.bind_ok, execOps_nil]
  rw [execOps_append]
  let regsS : Regs := (((Regs.set (fun _ => none) "x0" (.addr (.val ⟨UInt64.ofNat g.a⟩))).set "v1"
    (.int 32 (.val (BitVec.ofNat 32 (refs G (g.a :: Tk) g.a))))).set "c2"
      (.int 32 (.val (BitVec.ofInt 32 1)))).set "v3" (.int 1 (.val 0#1))
  have hxS : regsS "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by simp [regsS, regs_set_apply]
  have hloop := inc_loopX (call := call) hT hTp fi hinc hg M h245 (List.range n)
    (rmNext false M (List.range n) 4 + 2) regsS ({ m with depth := m.depth + 1 } : MemoryState)
    (g.a :: Tk) (fun k hk => by simp at hk; omega) hxS hd htg hcl hb
  let P : MemoryState → Prop := fun m₁ => ∃ G', G'.Sublist G ∧
    CHeap K U m₁ G' (selK g M true (List.range n) ++ Tk) ∧ DFrame G m m₁
  refine OkOrFail.bind (Q := fun p : RuntimeValue × MemoryState => p.1 = .addr (.val (ptrAt 1)) ∧
      P p.2) ?_ ?_
  · refine OkOrFail.bind (Q := fun st : Regs × MemoryState =>
        st.1 s!"v{rmNext true M (List.range n) (rmNext false M (List.range n) 4 + 2) + 2}" =
          some (.addr (.val (ptrAt 1))) ∧ P st.2) ?_ ?_
    · refine OkOrFail.bind hloop ?_
      rintro ⟨regs', m'⟩ ⟨hx', hch', -, hfr⟩
      simp only at hx' hch' hfr
      have hch'' : CHeap K U m' G (g.a :: ((selK g M true (List.range n)).reverse ++ Tk)) :=
        hch'.perm List.perm_middle
      have hdc := decCall_spec hT8 hT hT16 hTp fd hdec hfree hch'' (by omega)
      have hpf : ∀ mm : MemoryState, mm.ptrFromInt (.val (BitVec.ofInt 64 1)) = .val (ptrAt 1) :=
        fun mm => by simpa using ptrFromInt_ofInt mm (a := 1) (by decide)
      simp only [execOps_cons, execOp, hx'.trans hxS, List.mapM_cons, List.mapM_nil, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some]
      refine OkOrFail.bind (OkOrFail.bind hdc (R := fun s : Regs × MemoryState => P s.2)
        fun r hr => ?_) fun st hst => ?_
      · obtain ⟨hr2, G', hsub, hch, hfr'⟩ := hr
        rw [hr2]
        exact OkOrFail.ok ⟨G', hsub, hch.perm ((List.reverse_perm _).append_right _),
          ((DFrame.depth G m (m.depth + 1)).trans hfr fun e he => he).trans hfr' fun e he => he⟩
      · obtain ⟨regs2, m2⟩ := st
        simp only at hst
        simp only [execOps_cons, execOps_nil, execOp, Regs.set_same, castSem, dite_true, hpf,
          Interp.bind_ok]
        exact OkOrFail.ok ⟨Regs.set_same _ _ _, hst⟩
    · rintro ⟨regs2, m2⟩ ⟨hv, hP⟩
      simp only at hv hP ⊢
      rw [hv]
      exact OkOrFail.ok ⟨rfl, hP⟩
  · rintro ⟨rv, m2⟩ ⟨hv, G', h1', h2', h3'⟩
    simp only at hv h2' h3'
    subst hv
    exact OkOrFail.ok ⟨rfl, m2, G', rfl, h1', h2', h3'⟩

/-- **The specification of a reset** `f` of `n` fields with the mask `M`. The object has a tag below 245: it is
    no closure and no number. -/
structure ResetSpecC (call : CallOracle) (f : Name) (n M : Nat) : Prop where
  spec : ∀ (K U G : List CEnt) (g : CEnt) (Tk : List Nat) (k tg : Nat) (m m₀ : MemoryState) (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → CHeap K U m G (g.a :: Tk) → CClosed G (g.a :: Tk) →
    g ∈ G → BytesVal m (g.a + 7) 1 tg → tg < 245 → g.ws.length = n →
    total G (g.a :: Tk) + ((selK g M true (List.range n)).length + k) < 2 ^ 32 →
    OkOrFail (call (sym (mangle (nameStr f))) #[.addr (.val ⟨UInt64.ofNat g.a⟩)] m)
      fun r => ∃ p, r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' K' : List CEnt),
          TokRes K n p K' ∧ CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧
          Keep G (selK g M true (List.range n) ++ Tk) m₀ G' m₀' ∧
          CHeap K' U' r.1 G' (selK g M true (List.range n) ++ Tk) ∧
          CClosed G' (selK g M true (List.range n) ++ Tk) ∧
          total G' (selK g M true (List.range n) ++ Tk) + k < 2 ^ 32

/-- **The emitted reset meets its specification**, for every number of fields and mask. -/
theorem resetSpecC {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fd fr : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fd + 6) decM args m)
    (hfree : FreeOK call)
    {f : Name} {name : String} {n M : Nat}
    {call' : CallOracle} (hf : ∀ args m, call' (sym (mangle (nameStr f))) args m =
      runFuncCFG T call (fr + 2) (resetMLitG name n M) args m) : ResetSpecC call' f n M := by
  refine ⟨fun K U G g Tk k tg m m₀ D hv hinv h hcl hg htg h245 hn hb => ?_⟩
  rw [hf]
  have hgU := h.sub g hg
  have hlt : g.a < 2 ^ 64 := by have := (h.obj g hg).lt; omega
  have hTsub : ∀ p ∈ selK g M true (List.range n) ++ Tk, p ∈ (g.a :: Tk) ++ G.flatMap CEnt.ws := fun p hp => by
    rcases List.mem_append.mp hp with hp | hp
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, mem_selK hp⟩)
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ hp)
  have htot : ∀ G' : List CEnt, G'.Sublist G →
      total G' (selK g M true (List.range n) ++ Tk) + k < 2 ^ 32 := fun G' hs => by
    have := sum_length_sublist hs
    simp only [total, List.length_cons, List.length_append] at hb ⊢; omega
  by_cases h1 : refs G (g.a :: Tk) g.a = 1
  · have hc0 := (h.obj g hg).cObj_of_tag htg h245
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hg
    obtain ⟨-, -, -, hne⟩ := h.detach h1 (cObj_arrI hc0)
    have hst : (s ++ t).Sublist (s ++ g :: t) := (List.sublist_cons_self g t).append_left s
    refine (resetLit_unique hT8 hT hT16 hTp fd hdec hfree name n M h h1 htg h245 hn fr).mono ?_
    rintro r ⟨hr, m', m₁, G', hpop, hsub, hch, hfr, hc, hs⟩
    obtain ⟨D₁, hv₁⟩ := hfr.view hv fun e he => h.sub e (hst.subset he)
    have hsub' := hsub.trans hst
    have hcl' := CClosed.part hcl (fun e he => hsub'.subset he) hch h.sub hTsub
    obtain ⟨m₀', hv', hinv', hch', hk⟩ := reset_mark hv₁ hinv hch hgU (fun e he => hne e (hsub.subset he))
      (fun e he => fun ha => (h.toks e he).notG g hg ha.symm) hc hs
    have hk0 : Keep (s ++ g :: t) (selK g M true (List.range n) ++ Tk) m₀ G' m₀ :=
      (Keep.refl _ _ m₀).sub (fun a ha => ha) (fun e he => hsub'.subset he) h.nodup
        (fun e he => (h.obj e he).even) hcl'
    refine ⟨g.a, hr, hlt, _, m₀'.popFrame m.depth, D₁, G', _, .inr ⟨{ g with ws := [] }, rfl, rfl, ?_⟩,
      by rw [hpop]; exact hv'.popFrame _, heapInv_popFrame hinv' _, ?_,
      by rw [hpop]; exact hch'.frame (DFrame.popFrame [] _ _) (by simp) (by simp), hcl', htot G' hsub'⟩
    · have := hc.size; rw [hn] at this; exact this
    · exact (hk0.trans hk fun a ha => List.mem_append_left _ ha).ext hv'
        (fun e he => ⟨_, hch'.obj e he⟩) (extends_popFrame _ _)
  · refine (resetLit_shared hT8 hT hT16 hTp fi fd hinc hdec hfree name n M h hg hcl htg h245
      (by omega) hn h1 fr).mono ?_
    rintro r ⟨hr, m₁, G', hpop, hsub, hch, hfr⟩
    obtain ⟨D₁, hv₁⟩ := hfr.view hv h.sub
    have hcl' := CClosed.part hcl (fun e he => hsub.subset he) hch h.sub hTsub
    have hk0 : Keep G (selK g M true (List.range n) ++ Tk) m₀ G' m₀ :=
      (Keep.refl _ _ m₀).sub (fun a ha => ha) (fun e he => hsub.subset he) h.nodup
        (fun e he => (h.obj e he).even) hcl'
    exact ⟨1, hr, by decide, U, m₀.popFrame m.depth, D₁, G', K, .inl ⟨rfl, rfl⟩,
      by rw [hpop]; exact hv₁.popFrame _, heapInv_popFrame hinv _,
      hk0.ext hv₁ (fun e he => ⟨_, hch.obj e he⟩) (extends_popFrame _ _),
      by rw [hpop]; exact hch.frame (DFrame.popFrame [] _ _) (by simp) (by simp), hcl', htot G' hsub⟩

end PureVeir.Proof.RcMain.Free.Reu
