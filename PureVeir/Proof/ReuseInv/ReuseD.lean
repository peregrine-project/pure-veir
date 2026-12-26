module

public import PureVeir.Proof.ReuseInv.PostRC
public meta import PureVeir.Proof.ReuseInv.ResetT
public meta import PureVeir.Proof.InlineDec.Split
import all PureVeir.Compiler.RCReuse
import all PureVeir.Compiler.Emit
import all Init.Data.Repr
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import Std.Data.String.ToNat

/-!
# The reuse that releases the old fields

A design without tokens: no reset, the reuse takes the object of the `cases` itself (dead from that
point) and the new fields. `reuseLitD t n` is `resetTLit` for the tag `t` with the new fields: on
an object of count `1` its `n` old fields are decremented and it is refilled in place; on another
count `pg_dec` and a new object. The object stays related to its own λpure value until the reuse,
as every rule keeps the variable relation.

* `reuseD_step`: **the reuse in place with the old fields released, as a step of the invariant**.
* `reuseLitD_spec_inplace`, `reuseLitD_spec_dec`: its two paths; `reuseLitD_runSpecV`,
  `reuseLitD_callSpecV`: **a callee of `CallSpecCV`**; `RCFragLV.reuseD`: **its fragment rule**.
* `reuseFnD_eq`: the emitter `reuseFnD` (route option `rrd`) returns `reuseLitD t n` for every
  shape; `reuseFnD_callSpecV`; `rrProg_decl_reuseD`; `RCFragLV.reuseD_route`: **the rule over the
  program of the route with `rrd`** after the RC pass; `reuseLitD_inl_runSpecV`: after `inlineDec`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- **The reuse in place of an object held only by the running code, its fields released first,
    as a step of the invariant.** On the owned-only invariant with the object `g` (count `1`) and the new
    fields `ys` held outside, after the decrements of the old fields (a frame `DFrame`, `g` detached
    and intact) and the writes of the new header (tag `ci.cidx`, `n` fields) and of `ys`, the
    counted heap holds the new object, its value `.ctor ci vs []` is related on a view of the
    memory, and that view is related to the start view `M` by `ExtendsV R T`. -/
theorem reuseD_step {R : RtCtx} [NoKinds R] {U s t G₁ : List CEnt} {m m₁ m₂ m₃ M m₀ : MemoryState}
    {D : List Nat} {T : List Nat} {g : CEnt} {n : Nat} {ci : CtorInfo} {vs : List IVal}
    {ys : List Pointer}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hext : Extends M m₀)
    (hh : CHeap U m (s ++ g :: t) (g.a :: (ys.map (·.address.toNat) ++ T)))
    (hcl : CClosed (s ++ g :: t) (g.a :: (ys.map (·.address.toNat) ++ T)))
    (h1 : refs (s ++ g :: t) (g.a :: (ys.map (·.address.toNat) ++ T)) g.a = 1)
    (hwl : g.ws.length = n) (hn : 0 < n) (hn256 : n < 256) (hci : ci.cidx < 245)
    (hyn : ys.length = n) (hcn : ci.size = n) (hus : ci.usize = 0) (hss : ci.ssize = 0)
    (hvl : vs.length = ys.length) (hrc : RCVals vs)
    (hrel : ∀ k (h1 : k < vs.length) (h2 : k < ys.length), RObj R m₀ vs[k] ys[k].address.toNat)
    (hfr : DFrame (s ++ g :: t) m m₁) (htok : Token m₁ g)
    (hh₁ : CHeap U m₁ G₁ (ys.map (·.address.toNat) ++ T)) (hsub : G₁.Sublist (s ++ t))
    (hne : ∀ e ∈ G₁, e.a ≠ g.a)
    (hs1 : m₁.llvmStore (ptrAt g.a)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx n (ctorBytes n 0 0))))) = .ok m₂)
    (hs2 : storeWords m₂ (g.a + 8) ys = .ok m₃) :
    ∃ (m₀' : MemoryState) (U' G' : List CEnt) (D' : List Nat),
      CountViewD (U'.map CEnt.a) D' m₀' m₃ ∧ HeapInv m₀' ∧ CHeap U' m₃ G' (g.a :: T) ∧
      CClosed G' (g.a :: T) ∧ RObj R m₀' (.ctor ci vs []) g.a ∧ ExtendsV R T M m₀' ∧
      total G' (g.a :: T) ≤ total (s ++ g :: t) (g.a :: (ys.map (·.address.toNat) ++ T)) := by
  have hgG : g ∈ s ++ g :: t := by simp
  have hsub' : G₁.Sublist (s ++ g :: t) := hsub.trans ((List.sublist_cons_self g t).append_left s)
  have hgU := hh.sub g hgG
  obtain ⟨-, hT0, hwsG, -⟩ := CHeap.detach hh h1
  have hlt := htok.lt
  have hsz := htok.size
  have heven := htok.even
  have h8 : 8 + 8 * n ≤ g.s := by rw [← hwl]; exact hsz
  have hlt' : g.a + 8 + 8 * ys.length < 2 ^ 64 := by
    obtain ⟨o, -, -, -, hb, hs', hlt''⟩ := htok.obj; rw [hyn]; omega
  have hs1' : m₁.llvmStore (ptrAt g.a) (.int 64 (.val (BitVec.ofNat 64
      (RC.initWord ci.cidx ys.length (ctorBytes ys.length 0 0))))) = .ok m₂ := by rw [hyn]; exact hs1
  -- the counted heap
  have hst := reuseStores_gen ys hci (by omega) hlt' hs1' hs2
  have hT0' : T.count g.a = 0 := by
    simp only [List.count_append] at hT0; omega
  have hys : g.a ∉ ys.map (·.address.toNat) := fun hm => by
    simp only [List.count_append] at hT0; have := List.count_pos_iff.mpr hm; omega
  have hch := reuse_inplace hh₁ hgU htok hne hT0' (fun e he => hwsG e (hsub'.subset he)) hys
    (by rw [List.length_map, hyn, hwl]) hst
  -- the view
  obtain ⟨D₁, hv₁⟩ := hv.ofDFrame hfr fun e he => List.mem_map.mpr ⟨e, hh.sub e he, rfl⟩
  obtain ⟨m₀', hv', ho', hg', hout', hhd, hfl⟩ :=
    reuse_view hv₁ hgU htok.obj heven htok.ne0 (by rw [hyn]; exact h8) hci (by omega) hs1' hs2
  refine ⟨m₀', reuseU U g (ys.map (·.address.toNat)),
    { g with ws := ys.map (·.address.toNat) } :: G₁, D₁, by rw [reuseU_map_a]; exact hv', ?_, hch,
    ?_, ?_, ?_, ?_⟩
  · unfold HeapInv GlobalsInRange at hinv ⊢; rw [ho', hg']; exact hinv
  · -- closedness
    have hcl₁ : CClosed G₁ (ys.map (·.address.toNat) ++ T) := hcl.after hsub' hh₁ hh.sub
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact .inr (by simp)
      · rcases hcl₁ p (List.mem_append_left _ (List.mem_append_right _ hp)) with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
    · rw [List.flatMap_cons] at hp
      rcases List.mem_append.mp hp with hp | hp
      · rcases hcl₁ p (List.mem_append_left _ (List.mem_append_left _ hp)) with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
      · rcases hcl₁ p (List.mem_append_right _ hp) with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
  · -- the new value on the new view
    rw [RObj_ctorN]
    refine .inr ⟨by rw [hyn, ← hcn] at hhd; exact hhd, ?_, by rw [hvl, hyn, hcn], ?_,
      fun key v hk => by simp at hk, ctorHasFields_of_pos (by omega)⟩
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
      have hcb : ctorBytes ci.size ci.usize ci.ssize = 8 + 8 * ys.length := by
        simp only [ctorBytes, hus, hss, hcn, hyn]; omega
      refine ⟨o, ?_, hl, hf, by omega, ?_, by omega⟩
      · rw [ho', ← hko]; exact Array.getElem_mem hgi
      · rw [hcb]; omega
    · rw [RFields_iff]
      intro k hk
      have hk' : k < ys.length := by omega
      have hpk : PtrAt m₀' (g.a + ctorObjOff 0 + 8 * k) ys[k].address.toNat := by
        unfold ctorObjOff
        rw [show g.a + (8 + 8 * 0) + 8 * k = g.a + 8 + 8 * k by omega]
        exact hfl k hk'
      refine ⟨ys[k].address.toNat, hpk, ?_⟩
      have hcl' : CClosed (s ++ g :: t) (g.a :: (ys.map (·.address.toNat) ++ T)) := hcl
      refine RObj_frameP (P := CReach (s ++ g :: t) (ys.map (·.address.toNat) ++ T))
        ⟨hv, hh, fun a ha => CReach.valid hcl' (fun a ha => List.mem_cons_of_mem _ ha) ha,
          fun e he hP q hq => .field he hP hq, ho', hg', fun e he hP b hb1 hb2 => hout' b ?_ ?_⟩
        vs[k] _ ((RCVals_iff vs).mp hrc _ (List.getElem_mem hk))
        (.root (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.getElem_mem hk', rfl⟩)))
        (hrel k hk hk')
      · obtain ⟨o, -, -, -, -, -, hlt'⟩ := (hh.obj e he).obj
        omega
      · have hne' : e.a ≠ g.a := CReach.ne_unique (L := [g.a]) h1 (List.mem_singleton_self _) hP
        have := (hh.udisj.disj e (hh.sub e he) g hgU hne').2
        omega
  · have hh2 : CHeap U m (s ++ g :: t) ([g.a] ++ (ys.map (·.address.toNat) ++ T)) := hh
    have hcl2 : CClosed (s ++ g :: t) ([g.a] ++ (ys.map (·.address.toNat) ++ T)) := hcl
    have hx := extendsV_update (R := R) hv hh2 hcl2 hext hgU h1 List.mem_cons_self ho' hg' hout'
    exact ⟨hx.objects, hx.globalAt, hx.globals, fun v b hb => hx.vals v b (List.mem_append_right _ hb)⟩
  · have hs := sum_length_sublist hsub
    simp only [total, List.length_cons, List.map_cons, List.sum_cons, List.length_map,
      List.map_append, List.sum_append, List.length_append, hwl, hyn] at hs ⊢
    omega

/-! ## The emitted reuse that releases the old fields -/

/-- **The emitted reuse that releases the old fields** `_rcb_reuse.t.n(x0 = x, x1, …, xn)`: the
    checked reuse `reuseLitC t n` with the decrements of the fields of `x0` at the start of its
    in-place block (`resetTLit` for the tag `t`). -/
def reuseLitD (t n : Nat) : MFunc :=
  { name := mangle (nameStr (RCB.reuseName t n)), params := List.replicate (n + 1) MTy.ptr,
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
          reuseFill s!"x{0}" (n + 5) (n + 6) n (reuseHW t n)).toArray,
        term := MTerm.ret (s!"x{0}", MTy.ptr) },
      { label := "decf", args := [],
        ops := #[MOp.call s!"k{4}" MTy.ptr "pg_dec" [(s!"x{0}", MTy.ptr)]],
        term := MTerm.br "fresh" [] },
      { label := "fresh", args := [],
        ops := (MOp.const s!"c{2 * n + 6}" (MTy.i 64) (ctorBytes n 0 0 : Nat) ::
                MOp.call s!"o{2 * n + 7}" MTy.ptr "pg_alloc" [(s!"c{2 * n + 6}", MTy.i 64)] ::
                reuseFill s!"o{2 * n + 7}" (2 * n + 8) (2 * n + 9) n (reuseHW t n)).toArray,
        term := MTerm.ret (s!"o{2 * n + 7}", MTy.ptr) }] }

/-- **The reuse that releases the old fields, in place, on an object of count `1`**. -/
theorem reuseLitD_spec_inplace {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {R : RtCtx} [NoKinds R] {U G : List CEnt} {m M m₀ : MemoryState} {D : List Nat} {Tl : List Nat}
    {a n : Nat} {ci0 ci : CtorInfo} {os vs : List IVal} {ys : List Pointer} (f : Nat)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hext : Extends M m₀)
    (hh : CHeap U m G (a :: (ys.map (·.address.toNat) ++ Tl)))
    (hcl : CClosed G (a :: (ys.map (·.address.toNat) ++ Tl)))
    (hn : 0 < n) (hn256 : n < 256) (hcn0 : ci0.size = n) (hci0 : ci0.cidx < 245)
    (hrel0 : RObj R m₀ (.ctor ci0 os []) a)
    (h1 : refs G (a :: (ys.map (·.address.toNat) ++ Tl)) a = 1)
    (hci : ci.cidx < 245) (hyn : ys.length = n) (hcn : ci.size = n) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) (hvl : vs.length = ys.length) (hrc : RCVals vs)
    (hrel : ∀ k (h1 : k < vs.length) (h2 : k < ys.length), RObj R m₀ vs[k] ys[k].address.toNat) :
    OkOrFail (runFuncCFG T call (f + 3) (reuseLitD ci.cidx n)
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) :: ys.map fun q => .addr (.val q)).toArray) m)
      fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat a⟩)] ∧
        ∃ (m₃ m₀' : MemoryState) (U' G' : List CEnt) (D' : List Nat),
        r.1 = m₃.popFrame m.depth ∧ CountViewD (U'.map CEnt.a) D' m₀' m₃ ∧ HeapInv m₀' ∧
        CHeap U' m₃ G' (a :: Tl) ∧ CClosed G' (a :: Tl) ∧
        RObj R m₀' (.ctor ci vs []) a ∧ ExtendsV R Tl M m₀' ∧
        total G' (a :: Tl) ≤ total G (a :: (ys.map (·.address.toNat) ++ Tl)) := by
  obtain ⟨g, hgG, rfl, hc, hwl, hsz, htg, -, -⟩ :=
    ctor_shape hv hh hcl (by omega) hci0 List.mem_cons_self hrel0
  rw [hcn0] at hwl hsz
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hgG
  have hgU := hh.sub g hgG
  have hlt := hc.lt
  have hs1 : ScalarAt m g.a 4 1 := by
    have := hc.count; rw [h1] at this
    exact hc.obj.scalarAt (by omega) (by have := hc.size; omega) this
  have haL : g.a < 2 ^ 64 := by
    obtain ⟨o, -, -, -, hb, hs', hlt'⟩ := hc.obj; omega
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
  obtain ⟨hd0, hT0, hwsG, hne⟩ := CHeap.detach hh h1
  obtain ⟨-, htok0, -, -, -, -⟩ := reset_unique hh h1 htg (by omega) (m' := m) ⟨rfl, rfl, fun _ _ _ => rfl⟩
  let md : MemoryState := { m with depth := m.depth + 1 }
  have hsel : selK g 0 false (List.range n) = g.ws := by
    rw [← hwl]
    have := range_filterMap_getElem? g.ws
    simpa [selK, Nat.zero_testBit] using this
  have hd : CHeap U md (s ++ t) (selK g 0 false (List.range n) ++ (ys.map (·.address.toNat) ++ Tl)) := by
    rw [hsel]; exact hd0.frame (DFrame.depth [] m (m.depth + 1)) (by simp) (by simp)
  have htok : Token md g :=
    ⟨htok0.even, htok0.ne0, htok0.lt, htok0.len, htok0.size, htok0.obj, htok0.uniq, htok0.count,
      htok0.excl⟩
  have hfa : FieldsAt md g := fun k hk => hc.fields k hk
  have hxK' : regsK "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by rw [← x0_str]; exact hxK
  have hloop := reset_dec_loopF (call := call) hT8 hT hT16 hTp fi hdec hfree hgU 0 (List.range n)
    (4 * n + 10) regsK md (s ++ t) (ys.map (·.address.toNat) ++ Tl) (fun k hk => by simp at hk; omega)
    hxK' htok hfa hne hd
  let P : MemoryState → Prop := fun m₃ => ∃ (m₀' : MemoryState) (U' G' : List CEnt) (D' : List Nat),
    CountViewD (U'.map CEnt.a) D' m₀' m₃ ∧ HeapInv m₀' ∧ CHeap U' m₃ G' (g.a :: Tl) ∧
    CClosed G' (g.a :: Tl) ∧ RObj R m₀' (.ctor ci vs []) g.a ∧ ExtendsV R Tl M m₀' ∧
    total G' (g.a :: Tl) ≤ total (s ++ g :: t) (g.a :: (ys.map (·.address.toNat) ++ Tl))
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
        (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx n (ctorBytes n 0 0)))))
      have hx1 : regs1 s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by
        simp only [regs1]; rw [Regs.set_other _ _ (Ne.symm (c_ne_x _ _))]; exact hx'
      have hW : BitVec.ofInt 64 (reuseHW ci.cidx n) = BitVec.ofNat 64 (RC.initWord ci.cidx n (ctorBytes n 0 0)) :=
        BitVec.ofInt_natCast _ _
      have hxs1 : ∀ i (h : i < ys.length), 0 ≤ i → regs1 s!"x{i + 1}" = some (.addr (.val ys[i])) := by
        intro i h _
        simp only [regs1]; rw [Regs.set_other _ _ (Ne.symm (c_ne_x _ _))]; exact hxs' i h
      have hyl : ys.length = n := hyn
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
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx n (ctorBytes n 0 0))))) with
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
          exact .inr ⟨_, rfl, hx'', reuseD_step hv hinv hext hh hcl h1 hwl hn hn256 hci hyn hcn hus hss hvl hrc hrel hfr' htok'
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
          (BitVec.ofNat 64 (RC.initWord ci.cidx n (ctorBytes n 0 0)))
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

/-- **The reuse that releases the old fields, on an object of count other than `1`**: the
    reference is released (`pg_dec`) and a new object with the fields joins the counted heap. -/
theorem reuseLitD_spec_dec {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {U G : List CEnt} {m M m₀ : MemoryState} {D : List Nat} {L Tl : List Nat}
    {a n : Nat} {ci0 ci : CtorInfo} {os vs : List IVal} {ys : List Pointer} (f : Nat)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hext : Extends M m₀)
    (hh : CHeap U m G (a :: (ys.map (·.address.toNat) ++ (L ++ Tl))))
    (hcl : CClosed G (a :: (ys.map (·.address.toNat) ++ (L ++ Tl))))
    (hn : 0 < n) (hcn0 : ci0.size = n) (hci0 : ci0.cidx < 245) (hrel0 : RObj R m₀ (.ctor ci0 os []) a)
    (h1 : refs G (a :: (ys.map (·.address.toNat) ++ (L ++ Tl))) a ≠ 1)
    (hci : ci.cidx < 245) (hyn : ys.length = n) (hcn : ci.size = n) (hn256 : n < 256)
    (hus : ci.usize = 0) (hss : ci.ssize = 0) (hvl : vs.length = ys.length)
    (hrel : ∀ k (h1 : k < vs.length) (h2 : k < ys.length), RObj R m₀ vs[k] ys[k].address.toNat) :
    OkOrFail (runFuncCFG T call (f + 4) (reuseLitD ci.cidx n)
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) :: ys.map fun q => .addr (.val q)).toArray) m)
      fun r => ∃ (m₃ m₀' : MemoryState) (e : CEnt) (G' : List CEnt) (D' : List Nat),
        r.1 = m₃.popFrame m.depth ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat e.a⟩)] ∧ e.a < 2 ^ 64 ∧
        G'.Sublist G ∧ CountViewD ((e :: U).map CEnt.a) D' m₀' m₃ ∧ HeapInv m₀' ∧
        CHeap (e :: U) m₃ (e :: G') (e.a :: (L ++ Tl)) ∧ CClosed (e :: G') (e.a :: (L ++ Tl)) ∧
        total (e :: G') (e.a :: (L ++ Tl)) = total G' (ys.map (·.address.toNat) ++ (L ++ Tl)) + 1 ∧
        RObj R m₀' (.ctor ci vs []) e.a ∧ ExtendsV R (L ++ Tl) M m₀' := by
  obtain ⟨g, hgG, rfl, hc, -, -, -, -, -⟩ :=
    ctor_shape hv hh hcl (by omega) hci0 List.mem_cons_self hrel0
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
  simp only [runFuncCFG, reuseLitD]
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
  have hfb := fresh_block (T := T) hcall ci.cidx n ys hyn hn256 _ hxs' md (reuseLitD ci.cidx n).blocks f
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
        (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx ys.length (ctorBytes ys.length 0 0))))) with
    | ok m₂ =>
      simp only [Interp.bind_ok]
      obtain ⟨ho1, -, -, -⟩ := MemoryState.llvmStore_objects h1s
      cases h2 : storeWords m₂ (P.address.toNat + 8) ys with
      | ok m₃ =>
        obtain ⟨hN, hc'⟩ := freshInit_facts ha hci (by omega) h1s h2
        obtain ⟨hch, hcl', htot⟩ := CHeap.alloc hch' hcl0 hN rfl hc'
        obtain ⟨m₀', hv', hext', hinv', hrv⟩ := fresh_view hvd' hinv hci (by omega) (by omega) hus hss
          (by omega) hrel ha h1s h2 (by omega)
        refine .inr ⟨_, rfl, m₃, m₀', _, G', D1.filter (· < m₀.objects.size), rfl, by simp only [hPP], by dsimp only; omega, hsub, ?_,
          hinv', hch, hcl', htot, hrv, (hext.trans hext').toV R _⟩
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
        (BitVec.ofNat 64 (RC.initWord ci.cidx ys.length (ctorBytes ys.length 0 0)))
      rw [hm₂] at h1s; cases h1s
    | fail o => exact .inl ⟨o, rfl⟩
  | ub o =>
    exfalso
    unfold MemoryState.alloc at ha
    dsimp only at ha
    split at ha <;> cases ha
  | fail o => exact .inl ⟨o, rfl⟩

/-- **The run of the reuse that releases the old fields meets the post-condition of `CallSpecCV`**:
    on an object related to a constructor value with `n` object fields and `n` new fields, it
    returns the constructor of the new fields, in place when the object is held only by the
    running code (its old fields released), otherwise after `pg_dec` in a new object. -/
theorem reuseLitD_runSpecV {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {Pg : IProg} {ci : CtorInfo} {n : Nat} (fr : Nat)
    (hdecl : ∀ (v0 : IVal) (vs : List IVal), vs.length = n →
      ∃ kn, callDecl Pg kn (RCB.reuseName ci.cidx n) (v0 :: vs) = .ok (.ctor ci vs []))
    (hn : 0 < n) (hn256 : n < 256) (hci : ci.cidx < 245) (hcn : ci.size = n) (hus : ci.usize = 0)
    (hss : ci.ssize = 0)
    (U G : List CEnt) (as Tx : List Nat) (vs : List IVal) (k : Nat) (m m₀ : MemoryState)
    (D : List Nat) (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hvl : vs.length = as.length)
    (hlen : as.length = n + 1)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (has : ∀ a ∈ as, a < 2 ^ 64) (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx))
    (hbud : total G (as ++ Tx) + ((fun _ => 0) vs + k) < 2 ^ 32)
    (hpre : ∃ (ci0 : CtorInfo) (os vs' : List IVal), vs = .ctor ci0 os [] :: vs' ∧ ci0.size = n ∧
      ci0.cidx < 245 ∧ RCVals vs') :
    OkOrFail (runFuncCFG T call (fr + 4) (reuseLitD ci.cidx n)
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, callDecl Pg kf (RCB.reuseName ci.cidx n) vs = .ok w) ∧ IVal.FirstClass w ∧
        ∃ p, r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ ExtendsV R Tx m₀ m₀' ∧
          RObj R m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32 := by
  obtain ⟨ci0, os, vs', rfl, hcn0, hci0, hrc⟩ := hpre
  obtain ⟨a, as', rfl⟩ : ∃ a as', as = a :: as' := by
    cases as with
    | nil => simp at hlen
    | cons a as' => exact ⟨a, as', rfl⟩
  have hvl' : vs'.length = as'.length := by simpa using hvl
  have hlen' : as'.length = n := by simpa using hlen
  let ys : List Pointer := as'.map fun b => ⟨UInt64.ofNat b⟩
  have hya : ∀ k (h : k < ys.length), ys[k].address.toNat = as'[k]'(by simpa [ys] using h) := by
    intro k h
    simp only [ys, List.getElem_map]
    exact UInt64.toNat_ofNat_of_lt (has _ (List.mem_cons_of_mem _ (List.getElem_mem _)))
  have hys : ys.map (·.address.toNat) = as' := by
    apply List.ext_getElem (by simp [ys])
    intro k h1 h2
    rw [List.getElem_map]
    exact hya k (by simpa using h1)
  have hyn : ys.length = n := by simp [ys, hlen']
  have hvy : vs'.length = ys.length := by simp [ys, hvl']
  have hrel0 : RObj R m₀ (.ctor ci0 os []) a := hrel 0 (by simp) (by simp)
  have hrel' : ∀ k (h1 : k < vs'.length) (h2 : k < ys.length),
      RObj R m₀ vs'[k] ys[k].address.toNat := by
    intro k h1 h2
    have := hrel (k + 1) (by simp; omega) (by simp; omega)
    simp only [List.getElem_cons_succ] at this
    rw [hya k h2]; exact this
  have ha : a < 2 ^ 64 := has a List.mem_cons_self
  have hargs : ((a :: as').map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray =
      (RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) :: ys.map fun q => .addr (.val q)).toArray := by
    simp [ys, List.map_map, Function.comp_def]
  have hh : CHeap U m G (a :: (ys.map (·.address.toNat) ++ ([] ++ Tx))) := by
    rw [hys]; exact hch
  have hcl' : CClosed G (a :: (ys.map (·.address.toNat) ++ ([] ++ Tx))) := by
    rw [hys]; exact hcl
  obtain ⟨kn, hkn⟩ := hdecl (.ctor ci0 os []) vs' (by omega)
  have htot0 : total G (a :: (ys.map (·.address.toNat) ++ ([] ++ Tx))) = total G ((a :: as') ++ Tx) := by
    rw [hys]; rfl
  rw [hargs]
  by_cases h1 : refs G (a :: (ys.map (·.address.toNat) ++ ([] ++ Tx))) a = 1
  · -- in place
    refine (reuseLitD_spec_inplace hT8 hT hT16 hTp fi hdec hfree (fr + 1) hv hinv (Extends.refl m₀) hh
      hcl' hn hn256 hcn0 hci0 hrel0 h1 hci hyn hcn hus hss hvy hrc hrel').mono ?_
    rintro r ⟨hr2, m₃, m₀', U', G', D₃, hr1, hv', hinv', hch', hcl'', hrv, hext', htot⟩
    obtain ⟨D', hvp⟩ := hv'.ofDFrame (DFrame.popFrame [] m₃ m.depth) (by simp)
    refine ⟨_, ⟨kn, hkn⟩, trivial, a, hr2, ha, U', m₀', D', G', by rw [hr1]; exact hvp, hinv', hext',
      hrv, by rw [hr1]; exact hch'.frame (DFrame.popFrame [] m₃ m.depth) (by simp) (by simp), hcl'', ?_⟩
    have : total G' (a :: Tx) ≤ total G ((a :: as') ++ Tx) := htot0 ▸ htot
    omega
  · -- a shared token: `pg_dec`, then a new object
    refine (reuseLitD_spec_dec hT8 hT hT16 hTp fi hdec hfree hcall fr hv hinv (Extends.refl m₀) hh hcl'
      hn hcn0 hci0 hrel0 h1 hci hyn hcn hn256 hus hss hvy hrel').mono ?_
    rintro r ⟨m₃, m₀', e, G', D', hr1, hr2, hea, hsub, hv', hinv', hch', hcl'', htot, hrv, hext'⟩
    obtain ⟨D'', hvp⟩ := hv'.ofDFrame (DFrame.popFrame [] m₃ m.depth) (by simp)
    refine ⟨_, ⟨kn, hkn⟩, trivial, e.a, hr2, hea, e :: U, m₀', D'', e :: G', by rw [hr1]; exact hvp, hinv',
      hext', hrv, by rw [hr1]; exact hch'.frame (DFrame.popFrame [] m₃ m.depth) (by simp) (by simp),
      hcl'', ?_⟩
    have hs := sum_length_sublist hsub
    have : total (e :: G') (e.a :: Tx) ≤ total G ((a :: as') ++ Tx) := by
      rw [← htot0]
      change total (e :: G') (e.a :: ([] ++ Tx)) ≤ _
      rw [htot]
      simp only [total, List.length_cons, List.length_append] at hs ⊢
      omega
    omega



/-- **The reuse that releases the old fields is a callee of `CallSpecCV`**. -/
theorem reuseLitD_callSpecV {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {Pg : IProg} {ci : CtorInfo} {n fr : Nat}
    (hre : ∀ args m, call (sym (mangle (nameStr (RCB.reuseName ci.cidx n)))) args m =
      runFuncCFG T call (fr + 4) (reuseLitD ci.cidx n) args m)
    (hdecl : ∀ (v0 : IVal) (vs : List IVal), vs.length = n →
      ∃ kn, callDecl Pg kn (RCB.reuseName ci.cidx n) (v0 :: vs) = .ok (.ctor ci vs []))
    (hn : 0 < n) (hn256 : n < 256) (hci : ci.cidx < 245) (hcn : ci.size = n) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) :
    CallSpecCV R Pg call (RCB.reuseName ci.cidx n) (n + 1) (fun _ => 0)
      (fun vs => ∃ (ci0 : CtorInfo) (os vs' : List IVal), vs = .ctor ci0 os [] :: vs' ∧
        ci0.size = n ∧ ci0.cidx < 245 ∧ RCVals vs') := by
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv _ hvl hlen hrel has hch hcl hbud hpre => ?_⟩
  rw [hre]
  exact reuseLitD_runSpecV hT8 hT hT16 hTp fi hdec hfree hcall fr hdecl hn hn256 hci hcn hus hss
    U G as Tx vs k m m₀ D hv hinv hvl hlen hrel has hch hcl hbud hpre

/-- **The fragment rule of the reuse that releases the old fields** `let d := _rcb_reuse.t.n x ys; k`
    over any declaration with the constructor's meaning: `x`, related to a constructor value with
    `n` object fields, and the fields `ys` are consumed. -/
theorem RCFragLV.reuseD {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {Pg : IProg} {Tx : List Nat} {ci : CtorInfo} {n fr : Nat} {fd : Decl .impure}
    (hre : ∀ args m, call (sym (mangle (nameStr (RCB.reuseName ci.cidx n)))) args m =
      runFuncCFG T call (fr + 4) (reuseLitD ci.cidx n) args m)
    (hsig : SigT Pg (RCB.reuseName ci.cidx n) fd (List.replicate (n + 1) .obj) .obj)
    (hdecl : ∀ (v0 : IVal) (vs : List IVal), vs.length = n →
      ∃ kn, callDecl Pg kn (RCB.reuseName ci.cidx n) (v0 :: vs) = .ok (.ctor ci vs []))
    (hn : 0 < n) (hn256 : n < 256) (hci : ci.cidx < 245) (hcn : ci.size = n) (hus : ci.usize = 0)
    (hss : ci.ssize = 0)
    {env : Compiler.Env} {ρ : IEnv} {x : FVarId} {ys O V V' J : List FVarId} {B Bk : Nat}
    {d : LetDecl .impure} {k : Code .impure} {args : Array (Arg .impure)} {ci0 : CtorInfo}
    {os vs : List IVal}
    (hval : d.value = .fap (RCB.reuseName ci.cidx n) args) (hty : rtyOf d.type = .ok .obj)
    (hargs : args.toList = (x :: ys).map Arg.fvar)
    (hrel : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) (x :: ys) (.ctor ci0 os [] :: vs))
    (hcn0 : ci0.size = n) (hci0 : ci0.cidx < 245)
    (hrc : RCVals vs) (hobj : ∀ y ∈ x :: ys, ∃ q, env.vars[y]? = some (q, .obj))
    (hlen : ys.length = n) (hV' : ∀ y ∈ V', y ∈ O) (hdO : d.fvarId ∉ O) (hdV : d.fvarId ∉ V')
    (hB : Bk ≤ B) (hkeep : KeepOK env ρ J O) (hJ : ∀ x ∈ J, NotIn x k)
    (hk : ∀ r w, IVal.FirstClass w → RCFragLV R Pg call Tx
      { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: junkEnv J ρ)
      (d.fvarId :: O) V' Bk k) :
    RCFragLV R Pg call Tx env ρ ((x :: ys) ++ O) V B (.let d k) := by
  have hspec := reuseLitD_callSpecV (R := R) hT8 hT hT16 hTp fi hdec hfree hcall hre hdecl hn hn256
    hci hcn hus hss
  rw [show n + 1 = (List.replicate (n + 1) RTy.obj).length by simp] at hspec
  exact RCFragLV.callV env ρ (x :: ys) O V V' B (fun _ => 0) _ Bk d k _ args (.ctor ci0 os [] :: vs)
    fd (List.replicate (n + 1) .obj) J hval hty hargs hrel hobj hsig
    (fun t ht => (List.mem_replicate.mp ht).2) (by simp [hlen]) hspec ⟨ci0, os, vs, rfl, hcn0, hci0, hrc⟩
    hV' hdO hdV (by omega) hkeep hJ hk

/-- **The declaration that `rrProg … false true` adds for a reuse shape.** -/
theorem rrProg_decl_reuseD {P : IProg} {roots : List Name} {t n : Nat}
    (hP : P.decl? (RCB.reuseName t n) = none) (hs : (n, some t) ∈ (RCB.rrProg P roots false true).2) :
    (RCB.rrProg P roots false true).1.decl? (RCB.reuseName t n) =
      some (RCB.ctorDeclRR (RCB.reuseName t n) (RCB.reuseCI t n) n) := by
  unfold RCB.rrProg at hs ⊢
  simp only [hP, Option.map_none, ite_true, Bool.false_or, Bool.false_eq_true, ite_false] at hs ⊢
  generalize (List.flatMap _ _ : List (Nat × Option Nat)).eraseDups = L at hs ⊢
  rw [List.find?_map]
  have hp : ∀ s : Nat × Option Nat,
      ((match s with
        | (n, none) => RCB.rrDecl (RCB.resetName n) 1
        | (n, some t) => RCB.ctorDeclRR (RCB.reuseName t n) (RCB.reuseCI t n) n).name ==
          RCB.reuseName t n) = true → s = (n, some t) := by
    rintro ⟨k, _ | t'⟩ h
    · simp [RCB.rrDecl, RCB.resetName, RCB.reuseName] at h
    · simp [RCB.ctorDeclRR, RCB.reuseName] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
  cases hf : L.find? _ with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf (n, some t) hs
    simp [RCB.ctorDeclRR] at this
  | some s =>
    have := List.find?_some hf
    rw [hp s this]
    rfl

-- The kernel check of the five blocks needs more than the default heartbeats.
set_option maxHeartbeats 4000000 in
/-- **The emitted reuse that releases the old fields is `reuseLitD`**, for every tag and number of
    fields. -/
theorem reuseFnD_eq (P : PureVeir.Impure.IProg) (t n : Nat) :
    reuseFnD P t n = .ok (reuseLitD t n) := by
  unfold reuseFnD runFn
  simp only [ReaderT.run_bind, StateT.run_bind, g_fresh_run, g_emit_run, g_constI_run,
    g_terminate_run, g_startBlock_run, except_ok_bind, g_mapM_fresh_run, loop_fill_run,
    List.length_range, g_modifyOps_run]
  simp only [Nat.reduceAdd, x0_str, ReaderT.run_pure, StateT.run_pure, zipIdx_xs0, fill_fold0]
  simp only [pure, Except.pure, except_ok_bind]
  have e7 : 1 + n + 1 + 1 + 1 + 1 + 1 + n = 2 * n + 6 := by omega
  have e6 : 1 + n + 1 + 1 + 1 + 1 + 1 = n + 6 := by omega
  have e5 : 1 + n + 1 + 1 + 1 + 1 = n + 5 := by omega
  have e4 : 1 + n + 1 + 1 + 1 = n + 4 := by omega
  have e3 : 1 + n + 1 + 1 = n + 3 := by omega
  have e2 : 1 + n + 1 = n + 2 := by omega
  have e1 : 1 + n = n + 1 := by omega
  have f3 : 2 * n + 6 + 1 + 1 + 1 = 2 * n + 9 := by omega
  have f2 : 2 * n + 6 + 1 + 1 = 2 * n + 8 := by omega
  have f1 : 2 * n + 6 + 1 = 2 * n + 7 := by omega
  simp only [e7]
  simp only [e6]
  simp only [e5]
  simp only [e4]
  simp only [e3]
  simp only [e2]
  simp only [e1]
  simp only [f3]
  simp only [f2]
  simp only [f1]
  simp only [decFieldsOps_eq, push_mid]
  simp only [reuseLitD, reuseChkOps, reuseFill, reuseHW, x0_str, k1_str, k2_str, k3_str, k4_str,
    Except.ok.injEq, MFunc.mk.injEq, true_and, push_append4, List.map_map,
    ← List.range_eq_range']
  refine ⟨by simp only [Function.comp_def]; rw [List.map_const', List.length_range], ?_⟩
  rfl


/-- **The function that `reuseFnD` emits is a callee of `CallSpecCV`.** -/
theorem reuseFnD_callSpecV {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {Pg P : IProg} {ci : CtorInfo} {n fr : Nat} {fn : MFunc}
    (hfn : reuseFnD P ci.cidx n = .ok fn)
    (hre : ∀ args m, call (sym (mangle (nameStr (RCB.reuseName ci.cidx n)))) args m =
      runFuncCFG T call (fr + 4) fn args m)
    (hdecl : ∀ (v0 : IVal) (vs : List IVal), vs.length = n →
      ∃ kn, callDecl Pg kn (RCB.reuseName ci.cidx n) (v0 :: vs) = .ok (.ctor ci vs []))
    (hn : 0 < n) (hn256 : n < 256) (hci : ci.cidx < 245) (hcn : ci.size = n) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) :
    CallSpecCV R Pg call (RCB.reuseName ci.cidx n) (n + 1) (fun _ => 0)
      (fun vs => ∃ (ci0 : CtorInfo) (os vs' : List IVal), vs = .ctor ci0 os [] :: vs' ∧
        ci0.size = n ∧ ci0.cidx < 245 ∧ RCVals vs') := by
  rw [reuseFnD_eq] at hfn
  cases hfn
  exact reuseLitD_callSpecV hT8 hT hT16 hTp fi hdec hfree hcall hre hdecl hn hn256 hci hcn hus hss

/-- **The fragment rule of the reuse that releases the old fields over the program of the route
    with `rrd`**: `RCB.rrProg P roots false true` followed by the RC pass, for a reuse shape of the
    pass, when `P` has no declaration of that name. -/
theorem RCFragLV.reuseD_route {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {P : IProg} {roots : List Name} {S : RCB.Sig} {init projB : Bool} {Tx : List Nat}
    {t n fr : Nat}
    (hP : P.decl? (RCB.reuseName t n) = none) (hs : (n, some t) ∈ (RCB.rrProg P roots false true).2)
    (hre : ∀ args m, call (sym (mangle (nameStr (RCB.reuseName t n)))) args m =
      runFuncCFG T call (fr + 4) (reuseLitD t n) args m)
    (hn : 0 < n) (hn256 : n < 256) (ht : t < 245)
    {env : Compiler.Env} {ρ : IEnv} {x : FVarId} {ys O V V' J : List FVarId} {B Bk : Nat}
    {d : LetDecl .impure} {k : Code .impure} {args : Array (Arg .impure)} {ci0 : CtorInfo}
    {os vs : List IVal}
    (hval : d.value = .fap (RCB.reuseName t n) args) (hty : rtyOf d.type = .ok .obj)
    (hargs : args.toList = (x :: ys).map Arg.fvar)
    (hrel : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) (x :: ys) (.ctor ci0 os [] :: vs))
    (hcn0 : ci0.size = n) (hci0 : ci0.cidx < 245)
    (hrc : RCVals vs) (hobj : ∀ y ∈ x :: ys, ∃ q, env.vars[y]? = some (q, .obj))
    (hlen : ys.length = n) (hV' : ∀ y ∈ V', y ∈ O) (hdO : d.fvarId ∉ O) (hdV : d.fvarId ∉ V')
    (hB : Bk ≤ B) (hkeep : KeepOK env ρ J O) (hJ : ∀ x ∈ J, NotIn x k)
    (hk : ∀ r w, IVal.FirstClass w → RCFragLV R (RCB.rcProgB (RCB.rrProg P roots false true).1 S init projB)
      call Tx { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: junkEnv J ρ)
      (d.fvarId :: O) V' Bk k) :
    RCFragLV R (RCB.rcProgB (RCB.rrProg P roots false true).1 S init projB) call Tx env ρ
      ((x :: ys) ++ O) V B (.let d k) := by
  have hd := rrProg_decl_reuseD hP hs
  exact RCFragLV.reuseD (ci := RCB.reuseCI t n) hT8 hT hT16 hTp fi hdec hfree hcall hre
    (sigT_rcProgB_ctorDeclRR hd) (fun v0 vs hvl => callDecl_rcProgB_ctorDeclRR hd rfl v0 vs hvl)
    hn hn256 ht rfl rfl rfl hval hty hargs hrel hcn0 hci0 hrc hobj hlen hV' hdO hdV hB hkeep hJ hk

-- The inline path of `pg_dec` applies to the reuse that releases the old fields for `t < 4`, `n ≤ 8`.
#guard (List.range 4).all fun t => (List.range 9).all fun n => inlOK (reuseLitD t n)

/-- **The reuse that releases the old fields after `inlineDec`**, on a memory with `NLA`. -/
theorem reuseLitD_inl_runSpecV {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (hc : OracleNLA call)
    {R : RtCtx} [NoKinds R] {Pg : IProg} {ci : CtorInfo} {n : Nat} (fr : Nat)
    (hok : inlOK (reuseLitD ci.cidx n) = true)
    (hdecl : ∀ (v0 : IVal) (vs : List IVal), vs.length = n →
      ∃ kn, callDecl Pg kn (RCB.reuseName ci.cidx n) (v0 :: vs) = .ok (.ctor ci vs []))
    (hn : 0 < n) (hn256 : n < 256) (hci : ci.cidx < 245) (hcn : ci.size = n) (hus : ci.usize = 0)
    (hss : ci.ssize = 0)
    (U G : List CEnt) (as Tx : List Nat) (vs : List IVal) (k : Nat) (m m₀ : MemoryState)
    (D : List Nat) (hm : NLA m) (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hvl : vs.length = as.length) (hlen : as.length = n + 1)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (has : ∀ a ∈ as, a < 2 ^ 64) (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx))
    (hbud : total G (as ++ Tx) + ((fun _ => 0) vs + k) < 2 ^ 32)
    (hpre : ∃ (ci0 : CtorInfo) (os vs' : List IVal), vs = .ctor ci0 os [] :: vs' ∧ ci0.size = n ∧
      ci0.cidx < 245 ∧ RCVals vs') :
    OkOrFail (runFuncCFG T call (fr + 4) (inlineDec (reuseLitD ci.cidx n))
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, callDecl Pg kf (RCB.reuseName ci.cidx n) vs = .ok w) ∧ IVal.FirstClass w ∧
        ∃ p, r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ ExtendsV R Tx m₀ m₀' ∧
          RObj R m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32 :=
  inlineDec_okOrFail hok fi hdec hc _ _ hm
    (reuseLitD_runSpecV hT8 hT hT16 hTp fi hdec hfree hcall fr hdecl hn hn256 hci hcn hus hss
      U G as Tx vs k m m₀ D hv hinv hvl hlen hrel has hch hcl hbud hpre)

end PureVeir.Proof
