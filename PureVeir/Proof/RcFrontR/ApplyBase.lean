module

public import PureVeir.Proof.RcFrontR.Mem
public import PureVeir.Proof.RcFront.Apply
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
# What `pg_apply_1` reads and increments, with tokens and number objects

The lemmas of `RcReuse/ApplyBase.lean` over the heap of `RcFrontR/Heap.lean`. `incCall_frames` comes from the lemma
of `RcFree/ApplyBase.lean`, whose heap has a list of exceptions, and the frame of the call.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

attribute [local instance] rankAny

variable {T : MTy → TypeAttr} {call : CallOracle} [NumM] [LiveB] {X : List Nat} {K : List CEnt}

/-- **The closure facts `pg_apply_1` reads**, for a closure `pap f []` held by the reference `c` at
    the head of the counted heap (`Free.cloFacts0` beside the tokens). -/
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

/-- **`pg_inc` keeps the caller's frame** (`Free.incCall_frames` beside the tokens). -/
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
  rcases Free.incCall_frames_chk hT hmx fi hinc h.toCHeapX hcl hp hlt with hf | ⟨m', hrun, hch', hfr, h1⟩
  · exact .inl hf
  exact .inr ⟨m', hrun, h.ofFrame hfr (fun _ he => he) hch', hfr, h1⟩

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

end PureVeir.Proof.RcMain.Free.Reu
