module

public import PureVeir.Proof.Arena.Gap.ReuPad
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic
import Std.Data.String.ToNat

/-!
# The functions of the reuse in a world with a gap

The texts of `fresh_block` (`ReuseInv/ReuseC.lean`), `reuseLit_freshRun` (`ReuseInv/General.lean`),
`reuseSpecC` (`RcReuse/Reuse.lean`), `reuseLitD_shared` and `reuseLitD_callSpecCB` (`RcReuse/ReuseD.lean`),
for an oracle whose `pg_alloc` allocates in the memory with a gap. `fresh_run` moves the facts of the start
state to that memory and the result back.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu.Gap

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF PureVeir.Proof.Arena

variable {T : MTy → TypeAttr} {call : CallOracle} [PadC]

/-- **The allocation in the memory with the gap and the stores of a new object.** -/
theorem fresh_run [LiveB] {K : List CEnt} {R : RtCtx} [NoKinds R] {U G : List CEnt} {m m₀ : MemoryState}
    {Tk D : List Nat} {ci : CtorInfo} {vs : List IVal} {ys : List Pointer} {β : Type}
    (F : Pointer → MemoryState → β) (hv: CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (h : CHeap K U m G (ys.map (·.address.toNat) ++ Tk)) (hcl : CClosed G (ys.map (·.address.toNat) ++ Tk))
    (hci : ci.cidx < 245) (hn : ys.length = ci.size) (hn256 : ci.size < 256) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) (hvl : vs.length = ys.length)
    (hrel : ∀ k (h1 : k < vs.length) (h2 : k < ys.length), RObj R m₀ vs[k] ys[k].address.toNat)
    (hpos : 0 < ci.size) :
    OkOrFail (do
        let (m₁, P) ← (pad m).alloc (UInt64.ofNat (ctorBytes ys.length 0 0)) none
        let m₂ ← m₁.llvmStore (ptrAt P.address.toNat)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx ys.length (ctorBytes ys.length 0 0)))))
        let m₃ ← storeWords m₂ (P.address.toNat + 8) ys
        return F P m₃)
      fun r => ∃ P m₃, r = F P m₃ ∧
        NewRes R K G (ys.map (·.address.toNat)) Tk m₀ (.ctor ci vs []) P.address.toNat m₃ := by
  refine (Reu.fresh_run F (viewPad (c := PadC.c) (Q := PadC.q) hv) (heapInvPad hinv) (cHeapPad h) hcl hci hn
    hn256 hus hss hvl (fun k h1 h2 => RObj_mono_ext (extendsPad hinv) _ _ (hrel k h1 h2)) hpos).mono ?_
  rintro r ⟨P, m₃, hr, hN⟩
  exact ⟨P, m₃, hr, newResPad hinv hN⟩

/-- **The fresh block of the emitted reuse**, from any registers holding the fields: the
    allocation, the counted header and the fields. -/
theorem fresh_block (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a (pad m)) (t n : Nat)
    (ys : List Pointer) (hn : ys.length = n) (hn256 : n < 256) (R0 : Regs)
    (hxs : ∀ i (h : i < ys.length), R0 s!"x{i + 1}" = some (.addr (.val ys[i])))
    (m : MemoryState) (bs : List MBlock) (F : Nat) :
    runFrom T call bs (F + 1) (freshOps t n) (.ret (s!"o{2 * n + 7}", MTy.ptr)) R0 m =
      (do
        let (m₁, P) ← (pad m).alloc (UInt64.ofNat (ctorBytes n 0 0)) none
        let m₂ ← m₁.llvmStore (ptrAt P.address.toNat)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0)))))
        let m₃ ← storeWords m₂ (P.address.toNat + 8) ys
        return (RuntimeValue.addr (.val P), m₃)) := by
  simp only [runFrom, freshOps, reuseFill, execOps_cons, execOp, Option.pure_def, Regs.set_same,
    Interp.bind_ok,
    List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some, hcall]
  have hB : BitVec.ofInt 64 ((ctorBytes n 0 0 : Nat) : Int) = BitVec.ofNat 64 (ctorBytes n 0 0) :=
    BitVec.ofInt_natCast _ _
  simp only [hB, pgAlloc]
  have hU : ({ toBitVec := BitVec.ofNat 64 (ctorBytes n 0 0) } : UInt64) = UInt64.ofNat (ctorBytes n 0 0) :=
    rfl
  have hW : BitVec.ofInt 64 (reuseHW t n) = BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0)) :=
    BitVec.ofInt_natCast _ _
  rw [hU]
  cases ha : (pad m).alloc (UInt64.ofNat (ctorBytes n 0 0)) none with
  | ok r =>
    obtain ⟨m₁, P⟩ := r
    have hPP : (⟨UInt64.ofNat P.address.toNat⟩ : Pointer) = P := by
      cases P; simp
    let regs2 := (R0.set s!"c{2 * n + 6}" (.int 64 (.val (BitVec.ofNat 64 (ctorBytes n 0 0))))).set
      s!"o{2 * n + 7}" (.addr (.val P))
    let regs3 := regs2.set s!"c{2 * n + 8}" (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0)))))
    have ho3 : regs3 s!"o{2 * n + 7}" = some (.addr (.val ⟨UInt64.ofNat P.address.toNat⟩)) := by
      simp only [regs3, regs2]; rw [Regs.set_other _ _ (Ne.symm (c_ne_o _ _)), Regs.set_same, hPP]
    have hxs3 : ∀ i (h : i < ys.length), 0 ≤ i → regs3 s!"x{i + 1}" = some (.addr (.val ys[i])) := by
      intro i h _
      simp only [regs3, regs2]
      rw [Regs.set_other _ _ (Ne.symm (c_ne_x _ _)), Regs.set_other _ _ (Ne.symm (o_ne_x _ _)),
        Regs.set_other _ _ (Ne.symm (c_ne_x _ _))]
      exact hxs i h
    have hPlt := (alloc_ok ha).2.1
    have hbn : (UInt64.ofNat (ctorBytes n 0 0)).toNat = ctorBytes n 0 0 :=
      UInt64.toNat_ofNat_of_lt' (by simp only [ctorBytes]; have : UInt64.size = 2 ^ 64 := rfl; omega)
    rw [hbn] at hPlt
    have hcb : ctorBytes n 0 0 = 8 + 8 * n := by simp [ctorBytes]
    obtain ⟨regs', hkeep, hrun⟩ := reuse_loop (T := T) (call := call) s!"o{2 * n + 7}" (2 * n + 9)
      P.address.toNat ys n 0 regs3 (by omega) (by omega) ho3 (fun i => o_ne_a _ _) hxs3
    have ho' : regs' s!"o{2 * n + 7}" = some (.addr (.val P)) := by
      rw [hkeep _ (fun i => o_ne_a _ _), ho3, hPP]
    have hys : (ys.drop 0).take n = ys := by rw [List.drop_zero, ← hn, List.take_length]
    simp only [Interp.bind_ok, Interp.pure_eq, execOps_cons, execOp,
      Regs.set_same, hW]
    rw [Regs.set_other _ _ (Ne.symm (c_ne_o _ _)), Regs.set_same]
    have hpP : ptrAt P.address.toNat = P := hPP
    rw [hpP]
    cases h1 : m₁.llvmStore P
        (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0))))) with
    | ok m₂ =>
      have := hrun m₂
      rw [hys, Nat.mul_zero, Nat.add_zero] at this
      simp only [h1, Interp.bind_ok]
      rw [this]
      cases h2 : storeWords m₂ (P.address.toNat + 8) ys with
      | ok m₃ => simp only [Interp.map_ok, Interp.bind_ok, ho']
      | ub o => simp only [Interp.map_ub, Interp.bind_ub]
      | fail o => simp only [Interp.map_fail, Interp.bind_fail]
    | ub o => simp only [h1, Interp.bind_ub]
    | fail o => simp only [h1, Interp.bind_fail]
  | ub o => simp only [Interp.bind_ub]
  | fail o => simp only [Interp.bind_fail]


/-- **The emitted reuse on a box** (an odd address), for every tag and number of fields: the
    allocation `pg_alloc(8 + 8 n)` (VeIR's allocator, the owned-only model), the header store and the stores
    of the fields into the new object. -/
theorem reuseLit_freshRun (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a (pad m)) (t n : Nat)
    {w : Nat} (ys : List Pointer) (hn : ys.length = n) (hn256 : n < 256) (hodd : w % 2 = 1)
    (hw : w < 2 ^ 64) (m : MemoryState) (f : Nat) :
    runFuncCFG T call (f + 2) (reuseLit t n)
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat w⟩) :: ys.map fun q => .addr (.val q)).toArray) m =
      (do
        let (m₁, P) ← (pad ({ m with depth := m.depth + 1 } : MemoryState)).alloc
          (UInt64.ofNat (ctorBytes n 0 0)) none
        let m₂ ← m₁.llvmStore (ptrAt P.address.toNat)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0)))))
        let m₃ ← storeWords m₂ (P.address.toNat + 8) ys
        return (m₃.popFrame m.depth, #[RuntimeValue.addr (.val P)])) := by
  let vs : List RuntimeValue := RuntimeValue.addr (.val ⟨UInt64.ofNat w⟩) :: ys.map fun q => .addr (.val q)
  have hlen : vs.length = n + 1 := by simp [vs, hn]
  obtain ⟨regs, hb, hget, -⟩ := bindArgs_xs vs 0
  rw [hlen] at hb
  have hx0 : regs s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat w⟩)) := by
    have := hget 0 (by omega); simpa [vs] using this
  have hxs : ∀ i (h : i < ys.length), regs s!"x{i + 1}" = some (.addr (.val ys[i])) := by
    intro i h
    have := hget (i + 1) (by omega)
    simp only [Nat.zero_add] at this
    rw [this]; simp [vs]
  simp only [runFuncCFG, reuseLit]
  rw [hb]
  obtain ⟨regsE, hE, hv4, hkeepE⟩ := reuse_entry_odd (T := T) (call := call) n regs hodd hw hx0
    { m with depth := m.depth + 1 }
  have h11 : ((1#1 : BitVec 1) = 1) = True := by decide
  simp only [runFrom, hE, Interp.bind_ok, hv4, h11, ite_true, blockOf, List.find?, String.reduceBEq,
    List.mapM_nil, bindInto, reuseFill, execOps_cons, execOp, Option.pure_def, Regs.set_same,
    List.mapM_cons, Option.bind_eq_bind, Option.bind_some, hcall]
  have hB : BitVec.ofInt 64 ((ctorBytes n 0 0 : Nat) : Int) = BitVec.ofNat 64 (ctorBytes n 0 0) :=
    BitVec.ofInt_natCast _ _
  simp only [hB, pgAlloc]
  have hU : ({ toBitVec := BitVec.ofNat 64 (ctorBytes n 0 0) } : UInt64) = UInt64.ofNat (ctorBytes n 0 0) :=
    rfl
  have hW : BitVec.ofInt 64 (reuseHW t n) = BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0)) :=
    BitVec.ofInt_natCast _ _
  rw [hU]
  cases ha : (pad ({ m with depth := m.depth + 1 } : MemoryState)).alloc (UInt64.ofNat (ctorBytes n 0 0)) none with
  | ok r =>
    obtain ⟨m₁, P⟩ := r
    have hPP : (⟨UInt64.ofNat P.address.toNat⟩ : Pointer) = P := by
      cases P; simp
    let regs2 := (regsE.set s!"c{2 * n + 6}" (.int 64 (.val (BitVec.ofNat 64 (ctorBytes n 0 0))))).set
      s!"o{2 * n + 7}" (.addr (.val P))
    let regs3 := regs2.set s!"c{2 * n + 8}" (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0)))))
    have ho3 : regs3 s!"o{2 * n + 7}" = some (.addr (.val ⟨UInt64.ofNat P.address.toNat⟩)) := by
      simp only [regs3, regs2]; rw [Regs.set_other _ _ (Ne.symm (c_ne_o _ _)), Regs.set_same, hPP]
    have hxs3 : ∀ i (h : i < ys.length), 0 ≤ i → regs3 s!"x{i + 1}" = some (.addr (.val ys[i])) := by
      intro i h _
      simp only [regs3, regs2]
      rw [Regs.set_other _ _ (Ne.symm (c_ne_x _ _)), Regs.set_other _ _ (Ne.symm (o_ne_x _ _)),
        Regs.set_other _ _ (Ne.symm (c_ne_x _ _)),
        hkeepE _ (fun i => Ne.symm (v_ne_x _ _)) (fun i => Ne.symm (c_ne_x _ _))]
      exact hxs i h
    have hPlt := (alloc_ok ha).2.1
    have hbn : (UInt64.ofNat (ctorBytes n 0 0)).toNat = ctorBytes n 0 0 :=
      UInt64.toNat_ofNat_of_lt' (by simp only [ctorBytes]; have : UInt64.size = 2 ^ 64 := rfl; omega)
    rw [hbn] at hPlt
    have hcb : ctorBytes n 0 0 = 8 + 8 * n := by simp [ctorBytes]
    obtain ⟨regs', hkeep, hrun⟩ := reuse_loop (T := T) (call := call) s!"o{2 * n + 7}" (2 * n + 9)
      P.address.toNat ys n 0 regs3 (by omega) (by omega) ho3 (fun i => o_ne_a _ _) hxs3
    have ho' : regs' s!"o{2 * n + 7}" = some (.addr (.val P)) := by
      rw [hkeep _ (fun i => o_ne_a _ _), ho3, hPP]
    have hys : (ys.drop 0).take n = ys := by rw [List.drop_zero, ← hn, List.take_length]
    simp only [Interp.bind_ok, Interp.pure_eq, execOps_cons, execOp,
      Regs.set_same, hW]
    rw [Regs.set_other _ _ (Ne.symm (c_ne_o _ _)), Regs.set_same]
    have hpP : ptrAt P.address.toNat = P := hPP
    rw [hpP]
    cases h1 : m₁.llvmStore P
        (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0))))) with
    | ok m₂ =>
      have := hrun m₂
      rw [hys, Nat.mul_zero, Nat.add_zero] at this
      simp only [h1, Interp.bind_ok]
      rw [this]
      cases h2 : storeWords m₂ (P.address.toNat + 8) ys with
      | ok m₃ => simp only [Interp.map_ok, Interp.bind_ok, ho']
      | ub o => simp only [Interp.map_ub, Interp.bind_ub]
      | fail o => simp only [Interp.map_fail, Interp.bind_fail]
    | ub o => simp only [h1, Interp.bind_ub]
    | fail o => simp only [h1, Interp.bind_fail]
  | ub o => simp only [Interp.bind_ub]
  | fail o => simp only [Interp.bind_fail]

variable [LiveB] {K : List CEnt}

/-- **The emitted reuse meets its specification**, for every tag below 245 and number of fields from 1 to 255. -/
theorem reuseSpecC {R : RtCtx} [NoKinds R] (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a (pad m)) (fr : Nat) {f : Name} {t n : Nat}
    (ht : t < 245) (hn256 : n < 256) (hn0 : 0 < n)
    {call' : CallOracle}
    (hf : ∀ args m, call' (sym (mangle (nameStr f))) args m = runFuncCFG T call (fr + 2) (reuseLit t n) args m) :
    ReuseSpecC R call' f t n := by
  refine ⟨fun K K₁ U G w as Tk ci vs m m₀ D hv hinv hw hal hvl has hrel hrc hci hcn hus hss h hcl => ?_⟩
  subst hci
  let ys : List Pointer := as.map fun b => ⟨UInt64.ofNat b⟩
  have hys : ys.map (·.address.toNat) = as := ptrs_of as has
  have hyn : ys.length = n := by simp [ys, hal]
  have hargs : ((w :: as).map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray =
      (RuntimeValue.addr (.val ⟨UInt64.ofNat w⟩) :: ys.map fun q => .addr (.val q)).toArray := by
    simp [ys, List.map_map, Function.comp_def]
  have hrel' : ∀ k (h1 : k < vs.length) (h2 : k < ys.length), RObj R m₀ vs[k] ys[k].address.toNat := by
    intro k h1 h2
    have e : ys[k].address.toNat = as[k]'(by omega) := by
      have := List.getElem_map (fun p : Pointer => p.address.toNat) (l := ys) (i := k) (h := by simpa using h2)
      rw [← this]; simp only [hys]
    rw [e]; exact hrel k h1 (by omega)
  have hvd := hv.depth (m.depth + 1)
  rw [hf, hargs]
  rw [← hys] at h hcl ⊢
  rcases hw with ⟨rfl, rfl⟩ | ⟨g, rfl, rfl, hsz⟩
  · rw [reuseLit_freshRun hcall ci.cidx n ys hyn hn256 (by decide) (by decide) m fr, ← hyn]
    refine (fresh_run (fun P m₃ => (m₃.popFrame m.depth, #[RuntimeValue.addr (.val P)])) hvd hinv
      (h.frame (DFrame.depth [] m (m.depth + 1)) (by simp) (by simp)) hcl ht
      (hyn.trans hcn.symm) (by omega) hus hss (hvl.trans hyn.symm) hrel' (by omega)).mono ?_
    rintro r ⟨P, m₃, rfl, hr⟩
    have hPP : (⟨UInt64.ofNat P.address.toNat⟩ : Pointer) = P := by cases P; simp
    exact ⟨P.address.toNat, by simp only [hPP], hr.popFrame _⟩
  · obtain ⟨h', hgK⟩ := h.fromTok
    have hg := h.toks g List.mem_cons_self
    obtain ⟨o, hoi, hl, -, hob, hos, holt⟩ := hg.obj.obj
    rw [← hyn] at hsz ⊢
    rw [reuseLit_inplace ci.cidx ys.length ys rfl (by omega) hg.obj.even m fr]
    have hst := stores_ok (t := ci.cidx) (m := ({ m with depth := m.depth + 1 } : MemoryState)) (a := g.a) ys
      hg.obj.ne0 (by omega) ⟨o, Array.mem_of_getElem? hoi, hl, by omega, by omega, by omega⟩
    rcases hst with ⟨op, hop⟩ | ⟨m₃, hok, m₂, h1, h2⟩
    · rw [hop]; exact .inl ⟨op, rfl⟩
    · rw [hok]
      exact OkOrFail.ok ⟨g.a, rfl, (fill_step hvd hinv
        (h'.frame (DFrame.depth [] m (m.depth + 1)) (by simp) (by simp)) hcl hg.mem hg.notG hgK
        ((DFrame.depth [] m (m.depth + 1)).cObj hg.obj (by simp) (by simp)) hsz ht (hyn.trans hcn.symm)
        (by omega) hus hss (hvl.trans hyn.symm) hrc hrel' h1 h2 (by omega)).popFrame _⟩

variable {R : RtCtx} [NoKinds R] {U G : List CEnt} {m m₀ : MemoryState} {Tx D : List Nat} {ci ci0 : CtorInfo}
  {os vs : List IVal} {ys : List Pointer} {n a : Nat}

/-- The run on a shared object. -/
theorem reuseLitD_shared {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a (pad m)) (f : Nat)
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
theorem reuseLitD_callSpecCB [CntBound] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a (pad m))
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

end PureVeir.Proof.RcMain.Live.Reu.Gap
