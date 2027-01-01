module

public import PureVeir.Proof.RcReuse.Mem
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic
import all Veir.ForLean
import all Veir.Data.LLVM.Byte.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Data.Pointer.Basic
import all Veir.IR.Attribute
import all Std.Data.ByteSlice
import all Init.Data.ByteArray.Extra

/-!
# What `pg_apply_1` reads and increments, without leaks

The text of three lemmas of `RCApplyCnt`, over the heap of `RcReuse/Heap.lean`; `incCall_frames`
with a list `X` of exceptions.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## The increment loops of `pg_apply_1` where `pg_inc` fails -/

/-- The address of the captured word `k` in the loops of `pg_apply_1`. -/
theorem capt_addr {c k nf : Nat} (hc : c + 24 + 8 * nf < 2 ^ 64) :
    ({ address := (UInt64.ofInt ↑(ptrAt (c + 24)).address.toNat +
      UInt64.ofInt 8 * UInt64.ofInt ↑k) } : Pointer) = ptrAt (c + 24 + 8 * k) := by
  rw [ptrAt_address (by omega), uint64_ofInt_nat, uint64_ofInt_nat,
    show UInt64.ofInt 8 = 8 from rfl]
  simp only [ptrAt, Pointer.mk.injEq]
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']
  rw [show UInt64.toNat 8 = 8 from rfl]
  omega

/-- `apFl_step` where `pg_inc` fails: the loop fails. -/
theorem apFl_fail {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (f : Nat)
    (regs : Regs) (m : MemoryState) {c k nf w : Nat} (hc : c + 24 + 8 * nf < 2 ^ 64)
    (hk : k < nf) (hnf : nf < 65536)
    (hr : regs "k47" = some (.int 64 (.val (BitVec.ofNat 64 k))))
    (h7 : regs "v7" = some (.int 64 (.val (BitVec.ofNat 64 nf))))
    (h16 : regs "a16" = some (.addr (.val (ptrAt (c + 24)))))
    (hw : PtrAt m (c + 24 + 8 * k) w) {op : Option OperationPtr}
    (hinc : call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat w⟩)] m = .fail op) :
    runFrom T call applyRCLit.blocks (f + 2) apFl.ops.toList apFl.term regs m = .fail op := by
  have hld := llvmLoad_ptr_of_wordAt hw (by omega) hTp
  have hm8 : BitVec.ofNat 64 k * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * k) := ofNat64_mul8' (by omega)
  have hti : (BitVec.ofNat 64 (8 * k)).toInt = ((8 * k : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]
    simp; omega
  rw [← capt_addr (k := k) hc] at hld
  simp (maxSteps := 2000000) [apEntry, apPartial, apPu, apPs, apPl, apPlb, apPdone, apFull, apFu,
    apFs, apFl, apFlb, apFdone, apCall, applyRCLit, runFrom, execOps, execOp, regs_set_apply,
    Regs.int, binopSem, blockOf, bindInto, Id.run, LLVM.Int.icmp, LLVM.IntPred.eval,
    LLVM.IntPred.fromNat, LLVM.Int.mul, hr, h7, h16, ofNat64_ult' (by omega : k < 65536) hnf,
    (show decide (k < nf) = true by simp; omega), hm8, hti, hld, hinc]

/-- `apPl_step` where `pg_inc` fails: the loop fails. -/
theorem apPl_fail {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (f : Nat)
    (regs : Regs) (m : MemoryState) {c k nf w : Nat} (hc : c + 24 + 8 * nf < 2 ^ 64)
    (hk : k < nf) (hnf : nf < 65536)
    (hr : regs "k30" = some (.int 64 (.val (BitVec.ofNat 64 k))))
    (h7 : regs "v7" = some (.int 64 (.val (BitVec.ofNat 64 nf))))
    (h16 : regs "a16" = some (.addr (.val (ptrAt (c + 24)))))
    (hw : PtrAt m (c + 24 + 8 * k) w) {op : Option OperationPtr}
    (hinc : call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat w⟩)] m = .fail op) :
    runFrom T call applyRCLit.blocks (f + 2) apPl.ops.toList apPl.term regs m = .fail op := by
  have hld := llvmLoad_ptr_of_wordAt hw (by omega) hTp
  have hm8 : BitVec.ofNat 64 k * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * k) := ofNat64_mul8' (by omega)
  have hti : (BitVec.ofNat 64 (8 * k)).toInt = ((8 * k : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]
    simp; omega
  rw [← capt_addr (k := k) hc] at hld
  simp (maxSteps := 2000000) [apEntry, apPartial, apPu, apPs, apPl, apPlb, apPdone, apFull, apFu,
    apFs, apFl, apFlb, apFdone, apCall, applyRCLit, runFrom, execOps, execOp, regs_set_apply,
    Regs.int, binopSem, blockOf, bindInto, Id.run, LLVM.Int.icmp, LLVM.IntPred.eval,
    LLVM.IntPred.fromNat, LLVM.Int.mul, hr, h7, h16, ofNat64_ult' (by omega : k < 65536) hnf,
    (show decide (k < nf) = true by simp; omega), hm8, hti, hld, hinc]

end PureVeir.Proof

namespace PureVeir.Proof.RcMain.Live.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle} [LiveB] {X : List Nat} {K : List CEnt}


/-- **The closure facts `pg_apply_1` reads**, for a closure `pap f []` held by the reference `c` at
    the head of the counted heap: `c` is a counted closure `g` of `G` without captured
    arguments, whose arity, number of captured arguments, count and code pointer are in the
    memory; the code pointer names the companion symbol in the view. -/
theorem cloFacts0 {R : RtCtx} {U G : List CEnt} {D : List Nat} {m₀ m : MemoryState} {c : Nat}
    {Tk : List Nat} {f : Name} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hch : CHeap K U m G (c :: Tk))
    (hcl : CClosed G (c :: Tk)) (hrc : RObj R m₀ (.pap f []) c) :
    ∃ g ∈ G, g.a = c ∧ g.ws = [] ∧ CClo m g (refs G (c :: Tk) c) ∧
      HalfAt m (c + 16) (R.arity f) ∧ HalfAt m (c + 18) 0 ∧
      ScalarAt m c 4 (refs G (c :: Tk) c) ∧
      ∃ fp, PtrAt m (c + 8) fp ∧ m₀.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f) := by
  simp only [RObj] at hrc
  obtain ⟨⟨hhdr, ⟨fp, hfp, hgl⟩, har, hnf, -⟩, -, -⟩ := hrc
  have heven : c % 2 = 0 := hhdr.2.2.2
  have hcG : c ∈ G.map CEnt.a := by
    rcases hcl c (List.mem_append_left _ List.mem_cons_self) with h | h
    · omega
    · exact h
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcG
  have hgU := hch.sub g hg
  have hc := hch.obj g hg
  have htag := CAny.tag_of_header hv hch.udisj hgU hc hhdr
  have hcc := hc.cClo_of_tag htag
  have hgs := hcc.size
  have hglt := hcc.lt
  have hhalf : ∀ {b v : Nat}, g.a + 6 ≤ b → b + 2 ≤ g.a + 24 → HalfAt m₀ b v → HalfAt m b v :=
    fun h1 h2 h => hv.scalarAt h (hch.udisj.rcAvoid hgU h1 (by omega))
      (hcc.obj.heapHolds (by omega) (by omega))
  have har' : HalfAt m (g.a + 16) (R.arity f) := hhalf (by omega) (by omega) har
  have hnf' : HalfAt m (g.a + 18) 0 := hhalf (by omega) (by omega) hnf
  have hws : g.ws = [] := by
    have e := BytesVal.unique2 hcc.nfix (BytesVal.of_scalarAt hnf')
    exact List.eq_nil_of_length_eq_zero e
  refine ⟨g, hg, rfl, hws, hcc, har', hnf', hcc.obj.scalarAt (by omega) (by omega) hcc.count, fp,
    hv.ptrAt hfp (hch.udisj.rcAvoid hgU (by omega) (by omega))
      (hcc.obj.heapHolds (by omega) (by omega)), hgl⟩


/-! ## `pg_inc` and the caller's frame -/

/-- **`pg_inc` keeps the caller's frame**: as `incCall_spec`, and the call only pops its own frame
    (objects of frame `m.depth + 1` die) and changes no byte outside the count word at `p`. The
    objects of the caller's frame (a stack array of `pg_apply_1`) stay live. -/
theorem incCall_frames {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (hmx : MaxFails call)
    (fi : Nat) (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {p : Nat} (h : CHeapX K X U m G Tk)
    (hcl : CClosed G Tk) (hp : p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws) (hlt : p < 2 ^ 64) :
    (∃ op, call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat p⟩)] m = .fail op) ∨
    ∃ m', call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat p⟩)] m =
        .ok (m', #[.addr (.val ⟨UInt64.ofNat p⟩)]) ∧ CHeapX K X U m' G (p :: Tk) ∧ DFrame G m m' ∧
      m'.objects = m.objects.map (fun o => if o.frame = some (m.depth + 1) then { o with live := false } else o) ∧
      m'.depth = m.depth ∧
      (∀ b, b < 2 ^ 64 → (p % 2 = 1 ∨ b < p ∨ p + 4 ≤ b) →
        m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)) := by
  rcases incCall_spec hT hmx fi hinc h hcl hp hlt with hf | ⟨⟨m', rs⟩, hrun, hrs, hch', hfr⟩
  · exact .inl hf
  simp only at hrs hch' hfr
  subst hrs
  refine .inr ⟨m', hrun, hch', hfr, ?_⟩
  have hP : (⟨UInt64.ofNat p⟩ : Pointer).address.toNat = p := UInt64.toNat_ofNat_of_lt hlt
  have hodd : p % 2 = 1 ∨ p ∈ G.map CEnt.a := by
    rcases hp with hp | hp
    · exact .inl hp
    · exact hcl p hp
  rcases hodd with hodd | hmem
  · have hr2 := incFnLit_box (T := T) (call := call) ⟨UInt64.ofNat p⟩ m (fi + 2) (by rw [hP]; exact hodd)
    rw [← hinc] at hr2
    rw [hr2] at hrun
    cases hrun
    exact ⟨rfl, rfl, fun _ _ _ => rfl⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmem
    have hc := h.obj g hg
    have hpos : 1 ≤ refs G Tk g.a := by
      rcases hp with hp | hp
      · have := hc.even; omega
      · unfold refs
        rcases List.mem_append.mp hp with hp | hp
        · have := List.count_pos_iff.mpr hp; omega
        · obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp hp
          have := nat_le_sum_of_mem (List.mem_map.mpr ⟨e, he, rfl⟩ : e.ws.count g.a ∈ G.map fun e => e.ws.count g.a)
          have := List.count_pos_iff.mpr hpe; omega
    obtain ⟨k, hk⟩ : ∃ k, refs G Tk g.a = k + 1 := ⟨refs G Tk g.a - 1, by omega⟩
    have hgs := hc.size
    have hcnt : ScalarAt m g.a 4 (k + 1) := hc.obj.scalarAt (by omega) (by omega) (hk ▸ hc.count)
    have hchk := incFnLit_count_chk (T := T) hT hmx ⟨UInt64.ofNat g.a⟩ m fi
      (by rw [hP]; exact hc.even) (by rw [hP]; exact hc.ne0) (by rw [hP]; exact hcnt)
    rw [← hinc, hrun] at hchk
    rcases hchk with ⟨op, hop⟩ | ⟨r, hr, -, m'', hr', -, hso⟩
    · cases hop
    cases hr
    cases hr'
    rw [hP] at hso
    refine ⟨?_, rfl, fun b hb hd => ?_⟩
    · simp only [MemoryState.popFrame, hso.objects]
    · have he := hc.even
      rcases hd with hd | hd
      · omega
      · exact hso.bytes b hb hd

/-! ## The full path with captured arguments -/

/-- **The closure facts with captured arguments**: as `cloFacts0` for `pap f us`; the closure's
    captured words `g.ws` realise `us` in the view, and its fields are live in the view. -/
theorem cloFactsN {R : RtCtx} {U G : List CEnt} {D : List Nat} {m₀ m : MemoryState} {c : Nat}
    {Tk : List Nat} {f : Name} {us : List IVal} (hv : CountViewD (U.map CEnt.a) D m₀ m)
    (hch : CHeap K U m G (c :: Tk)) (hcl : CClosed G (c :: Tk)) (hrc : RObj R m₀ (.pap f us) c) :
    ∃ g ∈ G, g.a = c ∧ g.ws.length = us.length ∧ CClo m g (refs G (c :: Tk) c) ∧
      HalfAt m (c + 16) (R.arity f) ∧ HalfAt m (c + 18) us.length ∧
      ScalarAt m c 4 (refs G (c :: Tk) c) ∧
      (∀ k (h1 : k < us.length) (h2 : k < g.ws.length), RObj R m₀ us[k] g.ws[k]) ∧
      LiveHolds m₀ (c + 24) (8 * us.length) ∧ us.length < R.arity f ∧
      ∃ fp, PtrAt m (c + 8) fp ∧ m₀.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f) := by
  simp only [RObj] at hrc
  obtain ⟨⟨hhdr, ⟨fp, hfp, hgl⟩, har, hnf, hhold⟩, hfs, hlt⟩ := hrc
  have heven : c % 2 = 0 := hhdr.2.2.2
  have hcG : c ∈ G.map CEnt.a := by
    rcases hcl c (List.mem_append_left _ List.mem_cons_self) with h | h
    · omega
    · exact h
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcG
  have hgU := hch.sub g hg
  have hc := hch.obj g hg
  have htag := CAny.tag_of_header hv hch.udisj hgU hc hhdr
  have hcc := hc.cClo_of_tag htag
  have hgs := hcc.size
  have hglt := hcc.lt
  have hhalf : ∀ {b v : Nat}, g.a + 6 ≤ b → b + 2 ≤ g.a + 24 → HalfAt m₀ b v → HalfAt m b v :=
    fun h1 h2 h => hv.scalarAt h (hch.udisj.rcAvoid hgU h1 (by omega))
      (hcc.obj.heapHolds (by omega) (by omega))
  have har' : HalfAt m (g.a + 16) (R.arity f) := hhalf (by omega) (by omega) har
  have hnf' : HalfAt m (g.a + 18) us.length := hhalf (by omega) (by omega) hnf
  have hws : g.ws.length = us.length :=
    BytesVal.unique2 hcc.nfix (BytesVal.of_scalarAt hnf')
  have hfs' := (RFields_iff us _).1 hfs
  refine ⟨g, hg, rfl, hws, hcc, har', hnf', hcc.obj.scalarAt (by omega) (by omega) hcc.count,
    fun k h1 h2 => ?_, ?_, hlt, fp,
    hv.ptrAt hfp (hch.udisj.rcAvoid hgU (by omega) (by omega))
      (hcc.obj.heapHolds (by omega) (by omega)), hgl⟩
  · obtain ⟨q, hq, hrq⟩ := hfs' k h1
    have hfld := hcc.fields k h2
    have hm : PtrAt m (g.a + cloObjOff 0 + 8 * k) g.ws[k] := by
      have := hcc.obj.scalarAt (b := g.a + cloObjOff k) (k := 8) (by unfold cloObjOff; omega)
        (by unfold cloObjOff; omega) hfld
      unfold cloObjOff at this ⊢
      rwa [show g.a + (24 + 8 * 0) + 8 * k = g.a + (24 + 8 * k) by omega]
    have hq' := hv.ptrAt hq (hch.udisj.rcAvoid hgU (by unfold cloObjOff; omega)
      (by unfold cloObjOff; omega)) (hm.2.1)
    rw [hq'.unique hm] at hrq
    exact hrq
  · obtain ⟨o, ho, hl, hf, h1, h2, h3⟩ := hhold
    unfold cloObjOff at h2
    exact ⟨o, ho, hl, by omega, by omega, h3⟩

end PureVeir.Proof.RcMain.Live.Reu
