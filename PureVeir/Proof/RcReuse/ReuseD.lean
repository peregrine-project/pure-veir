module

public import PureVeir.Proof.RcReuse.Reuse
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The reuse that takes the matched object itself (`rrd`)

In this mode the pass inserts no reset. `_rcb_reuse.t.n x ys` releases the fields of `x` and writes `ys`
into its cell when `x` has one reference; otherwise it releases `x` and allocates. So it is a callee of
`CallSpecCB` with all parameters owned, and it needs no token variable.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle} [LiveB] [CntBound] {K : List CEnt}
  {R : RtCtx} [NoKinds R] {U G : List CEnt} {m m₀ : MemoryState} {Tx D : List Nat} {ci ci0 : CtorInfo}
  {os vs : List IVal} {ys : List Pointer} {n a : Nat}

/-- What a run of the reuse gives: `NewRes` for a part `G₁` of the live objects. -/
def DRes (R : RtCtx) (K G : List CEnt) (Lf Tx : List Nat) (m₀ : MemoryState) (w : IVal)
    (r : MemoryState × Array RuntimeValue) : Prop :=
  ∃ p G₁, r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ G₁.Sublist G ∧ CClosed G₁ (Lf ++ Tx) ∧
    NewRes R K G₁ Lf Tx m₀ w p r.1

omit [CntBound] in
/-- The run on an object of count one. -/
theorem reuseLitD_inplace {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m) (f : Nat)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hh : CHeap K U m G (a :: (ys.map (·.address.toNat) ++ Tx)))
    (hcl : CClosed G (a :: (ys.map (·.address.toNat) ++ Tx)))
    (hn : 0 < n) (hn256 : n < 256) {g : CEnt} (hgG : g ∈ G) (hga : a = g.a)
    (hc : CObj m g (refs G (a :: (ys.map (·.address.toNat) ++ Tx)) a)) (hwl : g.ws.length = n)
    (h1 : refs G (a :: (ys.map (·.address.toNat) ++ Tx)) a = 1)
    (hci : ci.cidx < 245) (hyn : ys.length = n) (hcn : ci.size = n) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) (hvl : vs.length = ys.length) (hrc : RCVals vs)
    (hrel : ∀ k (h1 : k < vs.length) (h2 : k < ys.length), RObj R m₀ vs[k] ys[k].address.toNat) :
    OkOrFail (runFuncCFG T call (f + 3) (reuseLitD ci.cidx n)
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) :: ys.map fun q => .addr (.val q)).toArray) m)
      (DRes R K G (ys.map (·.address.toNat)) Tx m₀ (.ctor ci vs [])) := by
  subst hga
  rw [h1] at hc
  have hsz := hc.size
  have hlt := hc.lt
  rw [hwl] at hsz hlt
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hgG
  have hst : (s ++ t).Sublist (s ++ g :: t) := (List.sublist_cons_self g t).append_left s
  have hgU := hh.sub g hgG
  obtain ⟨o, hoi, hl, -, hob, hos, holt⟩ := hc.obj
  have hs1 : ScalarAt m g.a 4 1 := hc.obj.scalarAt (by omega) (by omega) hc.count
  have haL : g.a < 2 ^ 64 := by omega
  let vs' : List RuntimeValue := RuntimeValue.addr (.val ⟨UInt64.ofNat g.a⟩) :: ys.map fun q => .addr (.val q)
  have hlen : vs'.length = n + 1 := by simp [vs', hyn]
  obtain ⟨regs, hb, hget, -⟩ := bindArgs_xs vs' 0
  rw [hlen] at hb
  have hx0 : regs s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by
    have := hget 0 (by omega); simpa [vs'] using this
  have hxs : ∀ i (h : i < ys.length), regs s!"x{i + 1}" = some (.addr (.val ys[i])) := by
    intro i h
    have := hget (i + 1) (by simp [vs']; omega)
    simp only [Nat.zero_add] at this
    rw [this]; simp [vs']
  simp only [runFuncCFG, reuseLitD]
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
  obtain ⟨hd0, -, -, hne⟩ := hh.detach h1
  let md : MemoryState := { m with depth := m.depth + 1 }
  have hsel : selK g 0 false (List.range n) = g.ws := by
    rw [← hwl]
    have := range_filterMap_getElem? g.ws
    simpa [selK, Nat.zero_testBit] using this
  have hd : CHeapX K [g.i] U md (s ++ t)
      (selK g 0 false (List.range n) ++ (ys.map (·.address.toNat) ++ Tx)) := by
    rw [hsel]; exact hd0.frame (DFrame.depth [] m (m.depth + 1)) (by simp) (by simp)
  have hcd : CObj md g 1 := (DFrame.depth [] m (m.depth + 1)).cObj hc (by simp) (by simp)
  have hxK' : regsK "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by rw [← x0_str]; exact hxK
  have hloop := dec_loopX (call := call) hT8 hT hT16 hTp fi hdec hfree hgU 0 (List.range n)
    (4 * n + 10) regsK md (s ++ t) (ys.map (·.address.toNat) ++ Tx) (fun k hk => by simp at hk; omega)
    hxK' hcd hne hd
  let P : MemoryState → Prop := fun m₃ => ∃ G₁, G₁.Sublist (s ++ g :: t) ∧
    CClosed G₁ (ys.map (·.address.toNat) ++ Tx) ∧
    NewRes R K G₁ (ys.map (·.address.toNat)) Tx m₀ (.ctor ci vs []) g.a m₃
  refine OkOrFail.bind (Q := fun p : RuntimeValue × MemoryState =>
      p.1 = .addr (.val ⟨UInt64.ofNat g.a⟩) ∧ P p.2) ?_ ?_
  · refine OkOrFail.bind (Q := fun st : Regs × MemoryState =>
        st.1 s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) ∧ P st.2) ?_ ?_
    · refine OkOrFail.bind hloop ?_
      rintro ⟨regs', m₁⟩ ⟨hkeep', hc', G₁, hsub, hch₁, hfr⟩
      simp only at hkeep' hc' hch₁ hfr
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
        (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx n (ctorBytes n 0 0)))))
      have hx1 : regs1 s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by
        simp only [regs1]; rw [Regs.set_other _ _ (Ne.symm (c_ne_x _ _))]; exact hx'
      have hW : BitVec.ofInt 64 (reuseHW ci.cidx n) =
          BitVec.ofNat 64 (RC.initWord ci.cidx n (ctorBytes n 0 0)) := BitVec.ofInt_natCast _ _
      have hxs1 : ∀ i (h : i < ys.length), 0 ≤ i → regs1 s!"x{i + 1}" = some (.addr (.val ys[i])) := by
        intro i h _
        simp only [regs1]; rw [Regs.set_other _ _ (Ne.symm (c_ne_x _ _))]; exact hxs' i h
      obtain ⟨regs'', hkeep, hrun⟩ := reuse_loop (T := T) (call := call) s!"x{0}" (n + 6) g.a ys n 0
        regs1 (by omega) (by omega) hx1 (fun i => Ne.symm (a_ne_x _ _)) hxs1
      have hx'' : regs'' s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by
        rw [hkeep _ (fun i => Ne.symm (a_ne_x _ _))]; exact hx1
      have hys : (ys.drop 0).take n = ys := by rw [List.drop_zero, ← hyn, List.take_length]
      have hpa : ptrAt g.a = ⟨UInt64.ofNat g.a⟩ := rfl
      rw [Regs.set_same, Regs.set_other _ _ (Ne.symm (c_ne_x _ _)), hx']
      simp only [hW, ← hpa]
      obtain ⟨o', hoi', hl', -, hob', hos', holt'⟩ := hc'.obj
      have hst' := stores_ok (t := ci.cidx) (m := m₁) (a := g.a) ys hc.ne0 (by omega)
        ⟨o', Array.mem_of_getElem? hoi', hl', by omega, by omega, by omega⟩
      rw [hyn] at hst'
      rcases hst' with ⟨op, hop⟩ | ⟨m₃, hok, m₂, h1s, h2s⟩
      · left
        cases h1s : m₁.llvmStore (ptrAt g.a)
            (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx n (ctorBytes n 0 0))))) with
        | ok m₂ =>
          rw [h1s, Interp.bind_ok] at hop
          have := hrun m₂
          rw [hys, Nat.mul_zero, Nat.add_zero] at this
          simp only [Interp.bind_ok]
          rw [this, hop]; exact ⟨op, rfl⟩
        | ub o => rw [h1s] at hop; cases hop
        | fail o => exact ⟨o, rfl⟩
      · have := hrun m₂
        rw [hys, Nat.mul_zero, Nat.add_zero] at this
        rw [h1s]
        simp only [Interp.bind_ok]
        rw [this, h2s]
        have hsub' := hsub.trans hst
        have hcl₁ : CClosed G₁ (ys.map (·.address.toNat) ++ Tx) :=
          CClosed.part hcl (fun e he => hsub'.subset he) hch₁ hh.sub
            fun p hp => List.mem_append_left _ (List.mem_cons_of_mem _ hp)
        obtain ⟨D₁, hv₁⟩ := (hv.depth (m.depth + 1)).ofDFrame hfr
          fun e he => List.mem_map.mpr ⟨e, hh.sub e (hst.subset he), rfl⟩
        rw [← hyn] at h1s
        exact OkOrFail.ok ⟨hx'', G₁, hsub', hcl₁, fill_step hv₁ hinv hch₁ hcl₁ hgU
          (fun e he => hne e (hsub.subset he)) (fun e he ha => (hh.toks e he).notG g hgG ha.symm) hc'
          (by rw [hyn]; exact hsz) hci (hyn.trans hcn.symm) (by omega) hus hss hvl hrc hrel h1s h2s (by omega)⟩
    · rintro ⟨regs2, m2⟩ ⟨hv2, hP⟩
      simp only at hv2 hP ⊢
      rw [hv2]
      exact OkOrFail.ok ⟨rfl, hP⟩
  · rintro ⟨rv, m2⟩ ⟨hrv, G₁, h1', h2', h3'⟩
    simp only at hrv h3'
    subst hrv
    exact OkOrFail.ok ⟨g.a, G₁, rfl, h1', h2', h3'.popFrame _⟩

omit [CntBound] in
/-- The run on a shared object. -/
theorem reuseLitD_shared {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (f : Nat)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hh : CHeap K U m G (a :: (ys.map (·.address.toNat) ++ Tx)))
    (hcl : CClosed G (a :: (ys.map (·.address.toNat) ++ Tx)))
    (hn : 0 < n) (hn256 : n < 256) {g : CEnt} (hga : a = g.a)
    (hc : CObj m g (refs G (a :: (ys.map (·.address.toNat) ++ Tx)) a)) {q : Nat} (hq : q < 2 ^ 32)
    (h1 : refs G (a :: (ys.map (·.address.toNat) ++ Tx)) a ≠ q)
    (hci : ci.cidx < 245) (hyn : ys.length = n) (hcn : ci.size = n) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) (hvl : vs.length = ys.length)
    (hrel : ∀ k (h1 : k < vs.length) (h2 : k < ys.length), RObj R m₀ vs[k] ys[k].address.toNat) :
    OkOrFail (runFuncCFG T call (f + 4) (reuseLitD ci.cidx n (q : Int))
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) :: ys.map fun q => .addr (.val q)).toArray) m)
      (DRes R K G (ys.map (·.address.toNat)) Tx m₀ (.ctor ci vs [])) := by
  subst hga
  have hs : ScalarAt m g.a 4 (refs G (g.a :: (ys.map (·.address.toNat) ++ Tx)) g.a) :=
    hc.obj.scalarAt (by omega) (by have := hc.size; omega) hc.count
  have haL : g.a < 2 ^ 64 := by have := hc.lt; omega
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
  simp only [runFuncCFG, reuseLitD]
  rw [hb]
  obtain ⟨regsE, hE, hv4, hkeepE⟩ := reuse_entry (T := T) (call := call) n regs hc.even haL hx0
    { m with depth := m.depth + 1 }
  have hxE : regsE s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by
    rw [hkeepE _ (fun i => Ne.symm (v_ne_x _ _)) (fun i => Ne.symm (c_ne_x _ _))]; exact hx0
  obtain ⟨regsK, hK, hk3, hkeepK⟩ :=
    reuse_chk_neq (call := call) hT regsE haL hc.ne0 hxE m hs h1 hq
  have hxK : regsK s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by
    rw [hkeepK _ (fun i => Ne.symm (k_ne_x _ _))]; exact hxE
  have h01 : ((0#1 : BitVec 1) = 1) = False := by decide
  simp only [runFrom, hE, Interp.bind_ok, hv4, h01, ite_false, blockOf, List.find?, String.reduceBEq,
    List.mapM_nil, bindInto, Option.pure_def, hK, hk3, execOps_cons, execOp,
    List.mapM_cons, hxK, Option.bind_eq_bind, Option.bind_some]
  have hd : CHeap K U ({ m with depth := m.depth + 1 } : MemoryState) G
      (g.a :: (ys.map (·.address.toNat) ++ Tx)) :=
    hh.frame (DFrame.depth [] m _) (by simp) (by simp)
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
  have hfb := fresh_block (T := T) hcall ci.cidx n ys hyn hn256 _ hxs' md (reuseLitD ci.cidx n (q : Int)).blocks f
  simp only [runFrom, freshOps, execOps_cons, execOp, Option.pure_def, Interp.bind_ok,
    List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some, Regs.set_same,
    Interp.pure_eq] at hfb
  simp only [Regs.set_same, Option.bind_some]
  rw [hfb]
  have hcl0 : CClosed G' (ys.map (·.address.toNat) ++ Tx) := CClosed.after hcl hsub hch' hd.sub
  obtain ⟨D1, hvd'⟩ := (hv.depth (m.depth + 1)).ofDFrame hfr
    fun e he => List.mem_map.mpr ⟨e, hd.sub e he, rfl⟩
  have hf := fresh_run (fun P m₃ => (RuntimeValue.addr (.val P), m₃)) hvd' hinv hch' hcl0 hci
    (hyn.trans hcn.symm) (by omega) hus hss hvl hrel (by omega)
  rw [hyn] at hf
  refine OkOrFail.bind hf ?_
  rintro r ⟨P, m₃, rfl, hr⟩
  have hPP : (⟨UInt64.ofNat P.address.toNat⟩ : Pointer) = P := by cases P; simp
  exact OkOrFail.ok ⟨P.address.toNat, G', by simp only [hPP], hsub, hcl0, hr.popFrame _⟩

/-- **The reuse that releases the old fields is a callee with all parameters owned.** -/
theorem reuseLitD_callSpecCB {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {Pg : IProg} {fr : Nat} {Bf : List IVal → Nat}
    {call' : CallOracle} (hre : ∀ args m, call' (sym (mangle (nameStr (RCB.reuseName ci.cidx n)))) args m =
      runFuncCFG T call (fr + 4) (reuseLitDH ci.cidx n) args m)
    (hdecl : ∀ (v : IVal) (vs : List IVal), RArg 0 0 v → vs.length = n →
      ∃ kn, callDecl Pg kn (RCB.reuseName ci.cidx n) (v :: vs) = .ok (.ctor ci vs []))
    (hn : 0 < n) (hn256 : n < 256) (hci : ci.cidx < 245) (hcn : ci.size = n) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) :
    CallSpecCB R Pg call' (RCB.reuseName ci.cidx n) (List.replicate (n + 1) true) Bf
      (fun vs => ∃ (v : IVal) (vs' : List IVal), vs = v :: vs' ∧ RArg 0 0 v ∧ RCVals vs') := by
  refine ⟨fun K U G as Tx vs k m m₀ D hv hinv _ hvl hlen hrel has _ hch hcl hbud hpre => ?_⟩
  rw [List.length_replicate] at hlen
  rw [selT_replicate' hlen] at hch hcl hbud
  obtain ⟨v, vs', rfl, hv0, hrc⟩ := hpre
  obtain ⟨a, as', rfl⟩ : ∃ a as', as = a :: as' := by
    cases as with
    | nil => simp at hlen
    | cons a as' => exact ⟨a, as', rfl⟩
  have hvl' : vs'.length = as'.length := by simpa using hvl
  have hlen' : as'.length = n := by simpa using hlen
  let ys : List Pointer := as'.map fun b => ⟨UInt64.ofNat b⟩
  have hys : ys.map (·.address.toNat) = as' := ptrs_of as' fun b hb => has b (List.mem_cons_of_mem _ hb)
  have hyn : ys.length = n := by simp [ys, hlen']
  have hvy : vs'.length = ys.length := by simp [ys, hvl']
  have hrel0 : RObj R m₀ v a := hrel 0 (by simp) (by simp)
  have haL : a < 2 ^ 64 := has a List.mem_cons_self
  have hrel' : ∀ k (h1 : k < vs'.length) (h2 : k < ys.length),
      RObj R m₀ vs'[k] ys[k].address.toNat := by
    intro k h1 h2
    have := hrel (k + 1) (by simp; omega) (by simp; omega)
    simp only [List.getElem_cons_succ] at this
    have e : ys[k].address.toNat = as'[k]'(by omega) := by
      have := List.getElem_map (fun p : Pointer => p.address.toNat) (l := ys) (i := k) (h := by simpa using h2)
      rw [← this]; simp only [hys]
    rw [e]; exact this
  have hargs : ((a :: as').map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray =
      (RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) :: ys.map fun q => .addr (.val q)).toArray := by
    simp [ys, List.map_map, Function.comp_def]
  have hh : CHeap K U m G (a :: (ys.map (·.address.toNat) ++ Tx)) := by rw [hys]; exact hch
  have hcl' : CClosed G (a :: (ys.map (·.address.toNat) ++ Tx)) := by rw [hys]; exact hcl
  obtain ⟨kn, hkn⟩ := hdecl v vs' hv0 (by omega)
  rw [hre, hargs]
  have key : OkOrFail (runFuncCFG T call (fr + 4) (reuseLitDH ci.cidx n)
      ((RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) :: ys.map fun q => .addr (.val q)).toArray) m)
      (DRes R K G (ys.map (·.address.toNat)) Tx m₀ (.ctor ci vs' [])) := by
    rcases rarg_shape hv hh.toCHeap hcl' hv0 List.mem_cons_self hrel0 with
      ⟨hodd, -⟩ | ⟨g, hgG, -, hga, hc, -, -, -⟩
    · -- a box
      rw [reuseLitDH_box ci.cidx n ys hyn hodd haL m (fr + 2),
        reuseLit_freshRun hcall ci.cidx n ys hyn hn256 hodd haL m (fr + 2), ← hyn]
      have hch0 : CHeap K U ({ m with depth := m.depth + 1 } : MemoryState) G (ys.map (·.address.toNat) ++ Tx) :=
        (hh.drop (hh.not_mem_of_odd hodd)).frame (DFrame.depth [] m _) (by simp) (by simp)
      have hcl0 : CClosed G (ys.map (·.address.toNat) ++ Tx) := CClosed.part hcl' (fun e he => he) hch0 hh.sub
        fun p hp => List.mem_append_left _ (List.mem_cons_of_mem _ hp)
      refine (fresh_run (fun P m₃ => (m₃.popFrame m.depth, #[RuntimeValue.addr (.val P)])) (hv.depth (m.depth + 1))
        hinv hch0 hcl0 hci (hyn.trans hcn.symm) (by omega) hus hss hvy hrel' (by omega)).mono ?_
      rintro r ⟨P, m₃, rfl, hr⟩
      have hPP : (⟨UInt64.ofNat P.address.toNat⟩ : Pointer) = P := by cases P; simp
      exact ⟨P.address.toNat, G, by simp only [hPP], List.Sublist.refl _, hcl0, hr.popFrame _⟩
    · have hc' : CObj m g (refs G (a :: (ys.map (·.address.toNat) ++ Tx)) a) := by rw [hga] at hc ⊢; exact hc
      have h0 : refs G (a :: (ys.map (·.address.toNat) ++ Tx)) a ≠ 0 := by rw [refs_cons_self]; omega
      subst hga
      refine (reuseLitDH_run (call := call) hT8 hT ci.cidx hn256 (by have := hc.lt; omega) hc.ne0 hc.even m
        (hc.obj.scalarAt (Nat.le_refl _) (by have := hc.size; omega) hc.count) hc.sizeAt h0 ys hyn
        (fr + 1)).okOrFail ?_
      by_cases hs1 : g.ws.length = n ∧ refs G (g.a :: (ys.map (·.address.toNat) ++ Tx)) g.a = 1
      · obtain ⟨hwl, h1⟩ := hs1
        rw [if_pos hwl]
        exact reuseLitD_inplace hT8 hT hT16 hTp fi hdec hfree (fr + 1) hv hinv hh hcl' hn hn256 hgG rfl hc' hwl
          h1 hci hyn hcn hus hss hvy hrc hrel'
      · have hqi : (if g.ws.length = n then 1 else 0 : Int) = ((if g.ws.length = n then 1 else 0 : Nat) : Int) := by
          split <;> rfl
        rw [hqi]
        exact reuseLitD_shared hT8 hT hT16 hTp fi hdec hfree hcall fr hv hinv hh hcl' hn hn256 rfl hc'
          (by split <;> decide) (by
            split
            · rename_i hn; exact fun h1 => hs1 ⟨hn, h1⟩
            · exact h0) hci hyn hcn hus hss hvy hrel'
  refine key.mono ?_
  rintro r ⟨p, G₁, hr2, hsub, hcl₁, hp, U', m₀', D', e, h1, h2, h3, h4, h5, h6, h7, -⟩
  have hk0 : Keep G Tx m₀ G₁ m₀ :=
    (Keep.refl G Tx m₀).sub (fun a ha => List.mem_append_right _ ha) (fun e he => hsub.subset he) hh.nodup
      (fun e he => (hh.obj e he).even) hcl₁
  refine ⟨_, ⟨kn, hkn⟩, trivial, p, hr2, hp, U', m₀', D', _, h1, h2,
    hk0.trans h7 (fun a ha => List.mem_append_left _ (List.mem_append_right _ ha)), h3, h4, h5, ?_⟩
  have hs := sum_length_sublist hsub
  rw [h6, hys]
  simp only [total, List.length_cons, List.length_append] at hbud ⊢
  omega

end PureVeir.Proof.RcMain.Live.Reu
