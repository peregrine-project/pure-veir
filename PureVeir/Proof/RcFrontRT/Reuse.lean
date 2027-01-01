module

public import PureVeir.Proof.RcFrontRT.Reset
public import PureVeir.Proof.RcFrontR.Reuse
public import PureVeir.Proof.RcRet.Ctor
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The emitted reuses return

The text of `RcFrontR/Reuse.lean` for runs that return. A reuse costs the bytes of a new object (`ctorCost`): the token
can be the box of a shared object, and then the reuse allocates.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet.Tok

open PureVeir.Proof.RcMain.Free
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

attribute [local instance] rankAny

/-- The lemmas about `Held` carry an argument that they do not use. -/
local instance : PureVeir.Proof.RcMain.Live.LiveB := ⟨False, 0⟩

export PureVeir.Proof.RcMain.Live.Reu (ptrs_of)
export PureVeir.Proof.RcMain.Free.Reu (NewRes.popFrame CHeapX.fromTok)

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## The stores -/

/-- **The two stores of a new object into live memory succeed**, and they keep the objects, the limit and the depth. -/
theorem stores_ret {m : MemoryState} {a t : Nat} (ys : List Pointer) (h0 : a ≠ 0)
    (hlt : a + 8 + 8 * ys.length < 2 ^ 64) (hlive : LiveHolds m a (8 + 8 * ys.length)) :
    ∃ m₂ m₃, m.llvmStore (ptrAt a)
        (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t ys.length (ctorBytes ys.length 0 0))))) = .ok m₂ ∧
      storeWords m₂ (a + 8) ys = .ok m₃ ∧ m₃.objects = m.objects ∧ m₃.heapLimit = m.heapLimit ∧ m₃.depth = m.depth := by
  obtain ⟨o, ho, hl, hb1, hb2, hb3⟩ := hlive
  obtain ⟨m₁, h1⟩ := llvmStore_int_ok (m := m) (a := a) (w := 64) (.inr (.inr (.inr rfl)))
    ⟨o, ho, hl, hb1, by omega, hb3⟩ h0 (BitVec.ofNat 64 (RC.initWord t ys.length (ctorBytes ys.length 0 0)))
  obtain ⟨ho1, -, hl1, hd1⟩ := MemoryState.llvmStore_objects h1
  obtain ⟨m₃, h3⟩ := storeWords_ok ys m₁ (a + 8)
    ⟨o, by rw [ho1]; exact ho, hl, by omega, by omega, hb3⟩ (by omega)
  exact ⟨m₁, m₃, h1, h3, (storeWords_spec ys h3 (by omega)).1.trans ho1, (storeWords_heapLimit ys h3).trans hl1,
    (storeWords_depth ys h3).trans hd1⟩

/-! ## A new object -/

variable [NumM] [LiveB] {K : List CEnt} {R : RtCtx} [NoKinds R]

/-- **The allocation and the stores of a new object return**, and the object takes its cell. -/
theorem fresh_run {U G : List CEnt} {m m₀ : MemoryState} {Tk D : List Nat} {ci : CtorInfo}
    {vs : List IVal} {ys : List Pointer} {lim c dp : Nat} {β : Type} (F : Pointer → MemoryState → β)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (h : CHeap K U m G (ys.map (·.address.toNat) ++ Tk)) (hcl : CClosed G (ys.map (·.address.toNat) ++ Tk))
    (hci : ci.cidx < 245) (hn : ys.length = ci.size) (hn256 : ci.size < 256) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) (hvl : vs.length = ys.length)
    (hrel : ∀ k (h1 : k < vs.length) (h2 : k < ys.length), RObj R m₀ vs[k] ys[k].address.toNat)
    (hpos : 0 < ci.size) (hroom : Room lim (cell (ctorBytes ys.length 0 0) + c) m) (har : Arena dp m) :
    OkOrFail (do
        let (m₁, P) ← m.alloc (UInt64.ofNat (ctorBytes ys.length 0 0)) none
        let m₂ ← m₁.llvmStore (ptrAt P.address.toNat)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx ys.length (ctorBytes ys.length 0 0)))))
        let m₃ ← storeWords m₂ (P.address.toNat + 8) ys
        return F P m₃)
      fun r => ∃ P m₃, r = F P m₃ ∧
        NewRes R K G (ys.map (·.address.toNat)) Tk m₀ (.ctor ci vs []) P.address.toNat m₃ ∧
          Room lim c m₃ ∧ Arena dp m₃ := by
  have hcb : ctorBytes ys.length 0 0 = 8 + 8 * ys.length := by simp [ctorBytes]
  have hbn : (UInt64.ofNat (ctorBytes ys.length 0 0)).toNat = ctorBytes ys.length 0 0 :=
    UInt64.toNat_ofNat_of_lt' (by rw [hcb]; have : UInt64.size = 2 ^ 64 := rfl; omega)
  obtain ⟨m₁, P, ha, hr1⟩ := alloc_room (n := UInt64.ofNat (ctorBytes ys.length 0 0)) (by rw [hbn]; exact hroom)
  obtain ⟨hm1, hPlt, -, h16, h64k⟩ := alloc_ok ha
  rw [hbn] at hPlt hm1
  obtain ⟨m₂, m₃, h1, h2, ho, hl, hd⟩ := stores_ret (t := ci.cidx) (m := m₁) (a := P.address.toNat) ys (by omega)
    (by omega) (by rw [hm1]; exact ⟨_, Array.mem_push_self, rfl, Nat.le_refl _, by dsimp only; omega, hPlt⟩)
  rw [ha]
  simp only [Interp.bind_ok]
  rw [h1]
  simp only [Interp.bind_ok, h2]
  exact OkOrFail.ok ⟨P, m₃, rfl, fresh_step hv hinv h hcl hci hn hn256 hus hss hvl hrel ha h1 h2 hpos,
    hr1.congr ho hl, har.push (by rw [hd, hm1]) (by rw [ho, hm1]) rfl⟩

variable [LimB]

/-- **The specification of a reuse** `f` for the tag `t` and `n` fields, which returns. -/
structure ReuseSpecC (R : RtCtx) (call : CallOracle) (f : Name) (t n : Nat) : Prop where
  spec : ∀ (K K₁ U G : List CEnt) (w : Nat) (as Tk : List Nat) (ci : CtorInfo) (vs : List IVal) (k : Bud)
      (m m₀ : MemoryState) (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → TokRes K n w K₁ → as.length = n → vs.length = n →
    (∀ a ∈ as, a < 2 ^ 64) → (∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j]) →
    SVals vs → ci.cidx = t → ci.size = n → ci.usize = 0 → ci.ssize = 0 →
    CHeap K₁ U m G (as ++ Tk) → CClosed G (as ++ Tk) → Fits G (as ++ Tk) (ctorCost ci + k) m →
    OkOrFail (call (sym (mangle (nameStr f)))
        ((w :: as).map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ p, r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ NewRes R K G as Tk m₀ (.ctor ci vs []) p r.1 ∧
        Room LimB.lim k.b r.1 ∧ Arena LimB.base r.1

variable [CntR R]

/-- **The emitted reuse meets its specification**, for every tag below 245 and number of fields from 1 to 255. -/
theorem reuseSpecC (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {f : Name} {t n : Nat} (ht : t < 245) (hn256 : n < 256) (hn0 : 0 < n)
    {call' : CallOracle}
    (hf : ∀ F args m r, PureVeir.Proof.runFuncCFG T call F (reuseLit t n) args m = .ok r →
      call' (sym (mangle (nameStr f))) args m = .ok r) :
    ReuseSpecC R call' f t n := by
  refine ⟨fun K K₁ U G w as Tk ci vs k m m₀ D hv hinv hw hal hvl has hrel hrc hci hcn hus hss h hcl hb => ?_⟩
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
  have hroom : Room LimB.lim (cell (ctorBytes n 0 0) + k.b) m := by
    have := hb.room; simp only [ctorCost, Bud.add_b, hcn, hus, hss] at this; exact this
  have hard : Arena LimB.base ({ m with depth := m.depth + 1 } : MemoryState) :=
    hb.arena.frame (RcMain.Free.DFrame.depth [] m _) (Nat.le_succ_of_le hb.arena.depth)
  have hbase : LimB.base ≤ m.depth := hb.arena.depth
  rw [hargs]
  rw [← hys] at h hcl
  have key : ∃ F r, PureVeir.Proof.runFuncCFG T call F (reuseLit ci.cidx n)
      (RuntimeValue.addr (.val ⟨UInt64.ofNat w⟩) :: ys.map fun q => .addr (.val q)).toArray m = .ok r ∧
      ∃ p, r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
        NewRes R K G (ys.map (·.address.toNat)) Tk m₀ (.ctor ci vs []) p r.1 ∧
        Room LimB.lim k.b r.1 ∧ Arena LimB.base r.1 := by
    rcases hw with ⟨rfl, rfl⟩ | ⟨g, rfl, rfl, hsz⟩
    · have hrun := PureVeir.Proof.reuseLit_freshRun (T := T) hcall ci.cidx n (w := 1) ys hyn hn256 (by decide) (by decide) m 0
      rw [← hyn] at hrun hroom
      obtain ⟨r, hr, P, m₃, rfl, hN, hrm, hra⟩ :=
        fresh_run (fun P m₃ => (m₃.popFrame m.depth, #[RuntimeValue.addr (.val P)])) hvd hinv
          (h.frame (RcMain.Free.DFrame.depth [] m (m.depth + 1)) (by simp) (by simp)) hcl ht
          (hyn.trans hcn.symm) (by omega) hus hss (hvl.trans hyn.symm) hrel' (by omega) (hroom.congr rfl rfl) hard
      have hPP : (⟨UInt64.ofNat P.address.toNat⟩ : Pointer) = P := by cases P; simp
      rw [← hyn]
      exact ⟨_, _, hrun.trans hr, P.address.toNat, by simp only [hPP], hN.popFrame _, hrm.popFrame _,
        hra.frame (RcMain.Free.DFrame.popFrame [] _ _) hbase⟩
    · obtain ⟨h', hgK⟩ := h.fromTok
      have hg := h.toks g List.mem_cons_self
      obtain ⟨o, hoi, hl, -, hob, hos, holt⟩ := hg.obj.obj
      rw [← hyn] at hsz ⊢
      have hrun := reuseLit_inplace (T := T) (call := call) ci.cidx ys.length ys rfl (by omega) hg.obj.even m 0
      obtain ⟨m₂, m₃, h1, h2, ho3, hl3, hd3⟩ := stores_ret (t := ci.cidx)
        (m := ({ m with depth := m.depth + 1 } : MemoryState)) (a := g.a) ys
        hg.obj.ne0 (by omega) ⟨o, Array.mem_of_getElem? hoi, hl, by omega, by omega, by omega⟩
      rw [h1, Interp.bind_ok, h2] at hrun
      exact ⟨_, _, hrun, g.a, rfl, (fill_step hvd hinv
        (h'.frame (RcMain.Free.DFrame.depth [] m (m.depth + 1)) (by simp) (by simp)) hcl hg.mem hg.notG hgK
        ((RcMain.Free.DFrame.depth [] m (m.depth + 1)).cObj hg.obj (by simp) (by simp)) hsz ht (hyn.trans hcn.symm)
        (by omega) hus hss (hvl.trans hyn.symm) hrc hrel' h1 h2 (by omega)).popFrame _,
        ((hroom.sub (Nat.le_add_left _ _)).congr ho3 hl3).popFrame _,
        (hard.congr hd3 ho3).frame (RcMain.Free.DFrame.popFrame [] _ _) hbase⟩
  obtain ⟨F, r, hr, hP⟩ := key
  rw [hys] at hP
  exact ⟨r, hf F _ _ _ hr, hP⟩

/-! ## The reuse that releases the old fields -/

variable {U G : List CEnt} {m m₀ : MemoryState} {Tx D : List Nat} {ci ci0 : CtorInfo}
  {os vs : List IVal} {ys : List Pointer} {n a c : Nat}

/-- What a run of the reuse gives: `NewRes` for a part `G₁` of the live objects, with `c` bytes left. -/
def DRes (R : RtCtx) (K G : List CEnt) (Lf Tx : List Nat) (m₀ : MemoryState) (w : IVal) (c : Nat)
    (r : MemoryState × Array RuntimeValue) : Prop :=
  ∃ p G₁, r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ G₁.Sublist G ∧ CClosed G₁ (Lf ++ Tx) ∧
    NewRes R K G₁ Lf Tx m₀ w p r.1 ∧ Room LimB.lim c r.1 ∧ Arena LimB.base r.1

/-- The run on an object of count one. -/
theorem reuseLitD_inplace [NoArr] (ho : NumM.old = false) {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (hdec : RunsAt T call "pg_dec" decM) (hfree : FreeOK call) (f : Nat)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hh : CHeap K U m G (a :: (ys.map (·.address.toNat) ++ Tx)))
    (hcl : CClosed G (a :: (ys.map (·.address.toNat) ++ Tx)))
    (hn : 0 < n) (hn256 : n < 256) {g : CEnt} (hgG : g ∈ G) (hga : a = g.a)
    (hc : CObj m g (refs G (a :: (ys.map (·.address.toNat) ++ Tx)) a)) (hwl : g.ws.length = n)
    (h1 : refs G (a :: (ys.map (·.address.toNat) ++ Tx)) a = 1)
    (hci : ci.cidx < 245) (hyn : ys.length = n) (hcn : ci.size = n) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) (hvl : vs.length = ys.length) (hrc : SVals vs)
    (hrel : ∀ k (h1 : k < vs.length) (h2 : k < ys.length), RObj R m₀ vs[k] ys[k].address.toNat)
    (hroom : Room LimB.lim c m) (har : Arena LimB.base m) :
    OkOrFail (PureVeir.Proof.runFuncCFG T call (f + 3) (reuseLitD ci.cidx n)
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) :: ys.map fun q => .addr (.val q)).toArray) m)
      (DRes R K G (ys.map (·.address.toNat)) Tx m₀ (.ctor ci vs []) c) := by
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
  simp only [PureVeir.Proof.runFuncCFG, reuseLitD]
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
  simp only [PureVeir.Proof.runFrom, hE, Interp.bind_ok, hv4, h01, ite_false, blockOf, List.find?, String.reduceBEq,
    List.mapM_nil, bindInto, Option.pure_def, hK, hk3, h11, ite_true]
  rw [execOps_append]
  -- the object leaves the heap, its fields are held by the running code
  obtain ⟨hd0, -, -, hne⟩ := hh.detach h1 (cObj_arrI hc)
  let md : MemoryState := { m with depth := m.depth + 1 }
  have hsel : selK g 0 false (List.range n) = g.ws := by
    rw [← hwl]
    have := range_filterMap_getElem? g.ws
    simpa [selK, Nat.zero_testBit] using this
  have hd : CHeapX K [g.i] U md (s ++ t)
      (selK g 0 false (List.range n) ++ (ys.map (·.address.toNat) ++ Tx)) := by
    rw [hsel]; exact hd0.frame (RcMain.Free.DFrame.depth [] m (m.depth + 1)) (by simp) (by simp)
  have hcd : CObj md g 1 := (RcMain.Free.DFrame.depth [] m (m.depth + 1)).cObj hc (by simp) (by simp)
  have hxK' : regsK "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by rw [← x0_str]; exact hxK
  have hloop := dec_loopX (call := call) ho hT8 hT hT16 hTp hdec hfree hgU 0 (List.range n)
    (4 * n + 10) regsK md (s ++ t) (ys.map (·.address.toNat) ++ Tx) (fun k hk => by simp at hk; omega)
    hxK' hcd hne hd
  let P : MemoryState → Prop := fun m₃ => ∃ G₁, G₁.Sublist (s ++ g :: t) ∧
    CClosed G₁ (ys.map (·.address.toNat) ++ Tx) ∧
    NewRes R K G₁ (ys.map (·.address.toNat)) Tx m₀ (.ctor ci vs []) g.a m₃ ∧ Room LimB.lim c m₃ ∧ Arena LimB.base m₃
  refine OkOrFail.bind (Q := fun p : RuntimeValue × MemoryState =>
      p.1 = .addr (.val ⟨UInt64.ofNat g.a⟩) ∧ P p.2) ?_ ?_
  · refine OkOrFail.bind (Q := fun st : Regs × MemoryState =>
        st.1 s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) ∧ P st.2) ?_ ?_
    · refine OkOrFail.bind hloop ?_
      rintro ⟨regs', m₁⟩ ⟨hkeep', hc', hdp, G₁, hsub, hch₁, hfr⟩
      simp only at hkeep' hc' hdp hch₁ hfr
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
      obtain ⟨m₂, m₃, h1s, h2s, ho3, hl3, hd3⟩ := stores_ret (t := ci.cidx) (m := m₁) (a := g.a) ys hc.ne0 (by omega)
        ⟨o', Array.mem_of_getElem? hoi', hl', by omega, by omega, by omega⟩
      have h1s' := h1s
      rw [hyn] at h1s'
      have := hrun m₂
      rw [hys, Nat.mul_zero, Nat.add_zero] at this
      rw [h1s']
      simp only [Interp.bind_ok]
      rw [this, h2s]
      have hsub' := hsub.trans hst
      have hcl₁ : CClosed G₁ (ys.map (·.address.toNat) ++ Tx) :=
        CClosed.part hcl (fun e he => hsub'.subset he) hch₁ hh.sub
          fun p hp => List.mem_append_left _ (List.mem_cons_of_mem _ hp)
      obtain ⟨D₁, hv₁⟩ := hfr.base.view (hv.depth (m.depth + 1)) fun e he => hh.sub e (hst.subset he)
      have hfr' : DFrame (s ++ t) m m₁ := (DFrame.depth (s ++ t) m (m.depth + 1)).trans hfr fun e he => he
      have hdm : m₁.depth = m.depth + 1 := hdp
      exact OkOrFail.ok ⟨hx'', G₁, hsub', hcl₁, fill_step hv₁ hinv hch₁ hcl₁ hgU
        (fun e he => hne e (hsub.subset he)) (fun e he ha => (hh.toks e he).notG g hgG ha.symm) hc'
        (by rw [hyn]; exact hsz) hci (hyn.trans hcn.symm) (by omega) hus hss hvl hrc hrel h1s h2s (by omega),
        (hfr'.room hroom).congr ho3 hl3,
        (har.frame hfr'.base (by have := har.depth; omega)).congr hd3 ho3⟩
    · rintro ⟨regs2, m2⟩ ⟨hv2, hP⟩
      simp only at hv2 hP ⊢
      rw [hv2]
      exact OkOrFail.ok ⟨rfl, hP⟩
  · rintro ⟨rv, m2⟩ ⟨hrv, G₁, h1', h2', h3', h4', h5'⟩
    simp only at hrv h3' h4' h5'
    subst hrv
    exact OkOrFail.ok ⟨g.a, G₁, rfl, h1', h2', h3'.popFrame _, h4'.popFrame _,
      h5'.frame (RcMain.Free.DFrame.popFrame [] _ _) har.depth⟩

omit [CntR R] in
/-- The run on a shared object. -/
theorem reuseLitD_shared [NoArr] (ho : NumM.old = false) {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (hdec : RunsAt T call "pg_dec" decM) (hfree : FreeOK call)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (f : Nat)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hh : CHeap K U m G (a :: (ys.map (·.address.toNat) ++ Tx)))
    (hcl : CClosed G (a :: (ys.map (·.address.toNat) ++ Tx)))
    (hn : 0 < n) (hn256 : n < 256) {g : CEnt} (hga : a = g.a)
    (hc : CObj m g (refs G (a :: (ys.map (·.address.toNat) ++ Tx)) a)) {q : Nat} (hq : q < 2 ^ 32)
    (h1 : refs G (a :: (ys.map (·.address.toNat) ++ Tx)) a ≠ q)
    (hci : ci.cidx < 245) (hyn : ys.length = n) (hcn : ci.size = n) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) (hvl : vs.length = ys.length)
    (hrel : ∀ k (h1 : k < vs.length) (h2 : k < ys.length), RObj R m₀ vs[k] ys[k].address.toNat)
    (hroom : Room LimB.lim (cell (ctorBytes n 0 0) + c) m) (har : Arena LimB.base m) :
    OkOrFail (PureVeir.Proof.runFuncCFG T call (f + 4) (reuseLitD ci.cidx n (q : Int))
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) :: ys.map fun q => .addr (.val q)).toArray) m)
      (DRes R K G (ys.map (·.address.toNat)) Tx m₀ (.ctor ci vs []) c) := by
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
  simp only [PureVeir.Proof.runFuncCFG, reuseLitD]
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
  simp only [PureVeir.Proof.runFrom, hE, Interp.bind_ok, hv4, h01, ite_false, blockOf, List.find?, String.reduceBEq,
    List.mapM_nil, bindInto, Option.pure_def, hK, hk3, execOps_cons, execOp,
    List.mapM_cons, hxK, Option.bind_eq_bind, Option.bind_some]
  have hd : CHeap K U ({ m with depth := m.depth + 1 } : MemoryState) G
      (g.a :: (ys.map (·.address.toNat) ++ Tx)) :=
    hh.frame (RcMain.Free.DFrame.depth [] m _) (by simp) (by simp)
  obtain ⟨⟨md, rs⟩, hr, hr2, hdp, G', hsub, hch', hfr⟩ := decCall_spec ho hT8 hT hT16 hTp hdec hfree hd haL
  simp only at hr2 hdp
  subst hr2
  rw [hr]
  simp only [Interp.bind_ok, Interp.pure_eq, execOps_nil]
  have hxs' : ∀ i (h : i < ys.length), (regsK.set s!"k{4}"
      (.addr (.val ⟨UInt64.ofNat g.a⟩))) s!"x{i + 1}" = some (.addr (.val ys[i])) := by
    intro i h
    rw [Regs.set_other _ _ (Ne.symm (k_ne_x _ _)), hkeepK _ (fun i => Ne.symm (k_ne_x _ _)),
      hkeepE _ (fun i => Ne.symm (v_ne_x _ _)) (fun i => Ne.symm (c_ne_x _ _))]
    exact hxs i h
  have hfb := PureVeir.Proof.fresh_block (T := T) hcall ci.cidx n ys hyn hn256 _ hxs' md (reuseLitD ci.cidx n (q : Int)).blocks f
  simp only [PureVeir.Proof.runFrom, freshOps, execOps_cons, execOp, Option.pure_def, Interp.bind_ok,
    List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some, Regs.set_same,
    Interp.pure_eq] at hfb
  simp only [Regs.set_same, Option.bind_some]
  rw [hfb]
  have hcl0 : CClosed G' (ys.map (·.address.toNat) ++ Tx) := CClosed.after hcl hsub hch' hd.sub
  obtain ⟨D1, hvd'⟩ := hfr.base.view (hv.depth (m.depth + 1)) hd.sub
  have hfr' : DFrame G m md := (DFrame.depth G m (m.depth + 1)).trans hfr fun e he => he
  have hf := fresh_run (lim := LimB.lim) (c := c) (dp := LimB.base) (fun P m₃ => (RuntimeValue.addr (.val P), m₃))
    hvd' hinv hch' hcl0 hci (hyn.trans hcn.symm) (by omega) hus hss hvl hrel (by omega)
    (by rw [hyn]; exact hfr'.room hroom) (har.frame hfr'.base (by
      have := har.depth
      have e : md.depth = m.depth + 1 := hdp
      show LimB.base ≤ md.depth
      omega))
  rw [hyn] at hf
  refine OkOrFail.bind hf ?_
  rintro r ⟨P, m₃, rfl, hr, hrm, hra⟩
  have hPP : (⟨UInt64.ofNat P.address.toNat⟩ : Pointer) = P := by cases P; simp
  exact OkOrFail.ok ⟨P.address.toNat, G', by simp only [hPP], hsub, hcl0, hr.popFrame _, hrm.popFrame _,
    hra.frame (RcMain.Free.DFrame.popFrame [] _ _) har.depth⟩

/-- **The reuse that releases the old fields is a callee with all parameters owned.** -/
theorem reuseLitD_callSpecCB [NoArr] (ho : NumM.old = false) {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (hdec : RunsAt T call "pg_dec" decM) (hfree : FreeOK call)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {Pg : IProg} {Bf : List IVal → Bud}
    {call' : CallOracle} (hre : ∀ F args m r, PureVeir.Proof.runFuncCFG T call F (reuseLitDH ci.cidx n) args m = .ok r →
      call' (sym (mangle (nameStr (RCB.reuseName ci.cidx n)))) args m = .ok r)
    (hdecl : ∀ (v : IVal) (vs : List IVal), RArg 0 0 v → vs.length = n →
      ∃ kn, callDecl Pg kn (RCB.reuseName ci.cidx n) (v :: vs) = .ok (.ctor ci vs []))
    (hBf : ∀ vs, cell (ctorBytes n 0 0) ≤ (Bf vs).b)
    (hn : 0 < n) (hn256 : n < 256) (hci : ci.cidx < 245) (hcn : ci.size = n) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) :
    CallSpecCB R Pg call' (RCB.reuseName ci.cidx n) (List.replicate (n + 1) true) Bf
      (fun vs => ∃ (v : IVal) (vs' : List IVal), vs = v :: vs' ∧ RArg 0 0 v ∧ SVals vs') := by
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
  have hroom : Room LimB.lim (cell (ctorBytes n 0 0) + k.b) m :=
    hbud.room.sub (by have := hBf (v :: vs'); simp only [Bud.add_b]; omega)
  rw [hargs]
  have key : OkOrFail (PureVeir.Proof.runFuncCFG T call 4 (reuseLitDH ci.cidx n)
      ((RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) :: ys.map fun q => .addr (.val q)).toArray) m)
      (DRes R K G (ys.map (·.address.toNat)) Tx m₀ (.ctor ci vs' []) k.b) := by
    rcases RcMain.Free.Reu.rarg_shape hv hh.toCHeapX hcl' hv0 List.mem_cons_self hrel0 with
      ⟨hodd, -⟩ | ⟨g, hgG, -, hga, hc, -, -, -⟩
    · -- a box
      have hch0 : CHeap K U ({ m with depth := m.depth + 1 } : MemoryState) G (ys.map (·.address.toNat) ++ Tx) :=
        (hh.drop (hh.not_mem_of_odd hodd)).frame (RcMain.Free.DFrame.depth [] m _) (by simp) (by simp)
      have hcl0 : CClosed G (ys.map (·.address.toNat) ++ Tx) := CClosed.part hcl' (fun e he => he) hch0 hh.sub
        fun p hp => List.mem_append_left _ (List.mem_cons_of_mem _ hp)
      have hard : Arena LimB.base ({ m with depth := m.depth + 1 } : MemoryState) :=
        hbud.arena.frame (RcMain.Free.DFrame.depth [] m _) (Nat.le_succ_of_le hbud.arena.depth)
      rw [reuseLitDH_box ci.cidx n ys hyn hodd haL m 2,
        PureVeir.Proof.reuseLit_freshRun hcall ci.cidx n ys hyn hn256 hodd haL m 2, ← hyn]
      rw [← hyn] at hroom
      refine (fresh_run (fun P m₃ => (m₃.popFrame m.depth, #[RuntimeValue.addr (.val P)])) (hv.depth (m.depth + 1))
        hinv hch0 hcl0 hci (hyn.trans hcn.symm) (by omega) hus hss hvy hrel' (by omega) (hroom.congr rfl rfl)
        hard).mono ?_
      rintro r ⟨P, m₃, rfl, hr, hrm, hra⟩
      have hPP : (⟨UInt64.ofNat P.address.toNat⟩ : Pointer) = P := by cases P; simp
      exact ⟨P.address.toNat, G, by simp only [hPP], List.Sublist.refl _, hcl0, hr.popFrame _, hrm.popFrame _,
        hra.frame (RcMain.Free.DFrame.popFrame [] _ _) hbud.arena.depth⟩
    · have hc' : CObj m g (refs G (a :: (ys.map (·.address.toNat) ++ Tx)) a) := by rw [hga] at hc ⊢; exact hc
      have h0 : refs G (a :: (ys.map (·.address.toNat) ++ Tx)) a ≠ 0 := by rw [refs_cons_self]; omega
      subst hga
      have hrun := reuseLitDH_run (call := call) hT8 hT ci.cidx hn256 (by have := hc.lt; omega) hc.ne0 hc.even m
        (hc.obj.scalarAt (Nat.le_refl _) (by have := hc.size; omega) hc.count) hc.sizeAt h0 ys hyn 1
      by_cases hs1 : g.ws.length = n ∧ refs G (g.a :: (ys.map (·.address.toNat) ++ Tx)) g.a = 1
      · obtain ⟨hwl, h1⟩ := hs1
        rw [if_pos hwl] at hrun
        obtain ⟨r, hr, hP⟩ := reuseLitD_inplace (c := k.b) ho hT8 hT hT16 hTp hdec hfree 1 hv hinv hh hcl' hn hn256 hgG
          rfl hc' hwl h1 hci hyn hcn hus hss hvy hrc hrel' (hroom.sub (Nat.le_add_left _ _)) hbud.arena
        exact ⟨r, hrun.ok hr, hP⟩
      · have hqi : (if g.ws.length = n then 1 else 0 : Int) = ((if g.ws.length = n then 1 else 0 : Nat) : Int) := by
          split <;> rfl
        rw [hqi] at hrun
        obtain ⟨r, hr, hP⟩ := reuseLitD_shared (c := k.b) (q := if g.ws.length = n then 1 else 0) ho hT8 hT hT16 hTp
          hdec hfree hcall 0 hv hinv hh hcl' hn hn256 rfl hc'
          (by split <;> decide) (by
            split
            · rename_i hn; exact fun h1 => hs1 ⟨hn, h1⟩
            · exact h0) hci hyn hcn hus hss hvy hrel' hroom hbud.arena
        exact ⟨r, hrun.ok hr, hP⟩
  obtain ⟨r, hrun, p, G₁, hr2, hsub, hcl₁, ⟨hp, U', m₀', D', e, h1, h2, h3, h4, h5, h6, h7, -⟩, hrm, hra⟩ := key
  refine ⟨r, hre _ _ _ _ hrun, ?_⟩
  have hk0 : Keep G Tx m₀ G₁ m₀ :=
    (Keep.refl G Tx m₀).sub (fun a ha => List.mem_append_right _ ha) (fun e he => hsub.subset he) hh.nodup
      (fun e he => (hh.obj e he).even) hcl₁
  refine ⟨_, ⟨kn, hkn⟩, trivial, p, hr2, hp, U', m₀', D', _, h1, h2,
    hk0.trans h7 (fun a ha => List.mem_append_left _ (List.mem_append_right _ ha)), h3, h4, h5, ?_, hrm, hra⟩
  have hs := sum_length_sublist hsub
  have hrefs := hbud.refs
  rw [h6, hys]
  simp only [total, List.length_cons, List.length_append, Bud.add_r] at hrefs ⊢
  omega

end PureVeir.Proof.RcRet.Tok
