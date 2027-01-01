module

public import PureVeir.Proof.Arena.Gap.Ops
public import PureVeir.Proof.Arena.NumModel
public import PureVeir.Proof.RcFree.Mem
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The memory of a world before an allocation keeps the counted heap with number objects

`padO w m` is `m`, or `m` with one dead object behind all others (`Arena/NumModel.lean`). The texts of
`Arena/Gap/Pad.lean` for the heap of `RcFree/Heap.lean` and for all worlds, and the code of a constructor and
of a partial application (`ctorOps_specW`, `papOps_specW`) for an oracle whose `pg_alloc` allocates in the
memory `padO w m`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Bor

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.Arena (W padMem padO gapQ padMem_get_of padMem_get_cases padObj_dead padObj_cases viewPad
  heapInvPad extendsPad globalsOKPad objAtPad objUniqPad exclPad padObj PadC)

variable {c Q : Nat} {m m₀ : MemoryState} {w : W}

section
variable [NumM]

theorem cNumPad {e : CEnt} {n : Nat} (h : CNum m e n) : CNum (padMem c Q m) e n := by
  obtain ⟨j, b, s, d, l, hw, hji, ho, h16, h24, hdl, hx⟩ := h.arr
  exact ⟨h.even, h.ne0, h.size, objAtPad h.obj, objUniqPad h.uniq, h.count, h.tag, h.mid, exclPad h.obj h.excl,
    ⟨j, b, s, d, l, hw, hji, objAtPad ho, h16, h24, hdl,
      exclPad (e := { a := b, ws := [], i := j, s := s }) ho hx⟩,
    fun hs => (h.start hs).imp fun _ h => h.imp fun _ h => h.imp fun _ h => ⟨h.1, objAtPad h.2.1, h.2.2⟩⟩

omit [NumM] in
theorem cSeqPad {e : CEnt} {n : Nat} (h : CSeq m e n) : CSeq (padMem c Q m) e n :=
  h.move (objAtPad h.obj) (objUniqPad h.uniq) (exclPad h.obj h.excl) h.count fun _ _ _ _ _ hv => hv

theorem cAnyPadF {e : CEnt} {n : Nat} (h : CAny m e n) : CAny (padMem c Q m) e n := by
  rcases h with h | h | ⟨k, h, hk⟩ | ⟨h1, h⟩
  · exact .inl ⟨h.even, h.ne0, h.lt, h.len, h.size, objAtPad h.obj, objUniqPad h.uniq, h.count, h.tag, h.other,
      h.fields, exclPad h.obj h.excl⟩
  · exact .inr (.inl ⟨h.even, h.ne0, h.lt, h.len, h.size, objAtPad h.obj, objUniqPad h.uniq, h.count, h.tag, h.nfix,
      h.fields, exclPad h.obj h.excl⟩)
  · exact .inr (.inr (.inl ⟨k, cNumPad h, hk⟩))
  · exact .inr (.inr (.inr ⟨h1, cSeqPad h⟩))

omit [NumM] in
theorem persOutPadF {U : List CEnt} {p : Nat} (h : PersOut U m p) : PersOut U (padMem c Q m) p := by
  obtain ⟨h1, h2, h3, j, b, s, h4, h5⟩ := h
  exact ⟨h1, h2, h3, j, b, s, objAtPad h4, h5⟩

theorem cHeapPadF [RankM] [LiveB] {X : List Nat} {U G : List CEnt} {T : List Nat} (h : CHeapX X U m G T) :
    CHeapX X U (padMem c Q m) G T := by
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => cAnyPadF (h.obj e he), fun p hp => ?_, fun e he => ?_,
    fun e he i hi => ?_, fun hon => ?_⟩
  · exact (h.valid p hp).imp id (Or.imp id persOutPadF)
  · obtain ⟨o, ho, h1⟩ := h.uobj e he
    exact ⟨o, padMem_get_of ho, h1⟩
  · have := h.uidx e he i hi
    simp only [padMem, Array.size_push]; omega
  · have h1 := h.live hon
    refine ⟨fun i o hi hb hf hl hX => ?_, h1.pos, h1.ord⟩
    rcases padMem_get_cases hi with hi | rfl
    · exact h1.all i o hi hb hf hl hX
    · rw [padObj_dead] at hl; cases hl

/-! ## All worlds -/

theorem viewPadO {C D : List Nat} (hv : CountViewD C D m₀ m) :
    ∃ D', CountViewD C D' (padO w m₀) (padO w m) := by
  cases w with
  | none => exact ⟨D, hv⟩
  | some c => exact ⟨_, viewPad hv⟩

omit [NumM] in
theorem heapInvPadO (h : HeapInv m) : HeapInv (padO w m) := by
  cases w with
  | none => exact h
  | some c => exact heapInvPad h

omit [NumM] in
theorem extendsPadO (h : HeapInv m) : Extends m (padO w m) := by
  cases w with
  | none => exact Extends.refl m
  | some c => exact extendsPad h

omit [NumM] in
theorem globalsOKPadO (h : GlobalsOK m) : GlobalsOK (padO w m) := by
  cases w with
  | none => exact h
  | some c => exact globalsOKPad h

theorem cHeapPadO [RankM] [LiveB] {X : List Nat} {U G : List CEnt} {T : List Nat} (h : CHeapX X U m G T) :
    CHeapX X U (padO w m) G T := by
  cases w with
  | none => exact h
  | some c => exact cHeapPadF h
end

/-! ## The code of an allocation -/

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- `ctorOps_spec` for an oracle that allocates in the memory `padO w m`. -/
theorem ctorOps_specW (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a (padO w m))
    {env : Compiler.Env} {i : CtorInfo} {args : Array (Arg .impure)} {n₀ : Nat} {regs₀ : Regs}
    {m₁ : MemoryState} {qs : List Pointer} (hO : ∀ k (hk : k < args.size), ObjArg env args[k])
    (hsz : args.size = i.size) (hb : ctorBytes i.size i.usize i.ssize < 2 ^ 64)
    (hne : (i.size == 0 && i.usize == 0 && i.ssize == 0) = false) :
    Triple ctx T call (genLet env (.ctor i args) .obj)
      (fun n regs m => n = n₀ ∧ regs = regs₀ ∧ padO w m = m₁ ∧ ArgsRegs env n₀ regs₀ args qs)
      (fun r n regs m => n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
        ∃ P, regs r = some (.addr (.val P)) ∧ PureVeir.Proof.allocCtor m₁ i qs = .ok (m, P)) := by
  cases w with
  | none => exact ctorOps_spec hcall hO hsz hb hne
  | some c =>
    letI : PadC := ⟨c, gapQ⟩
    exact Arena.Gap.ctorOps_spec hcall hO hsz hb hne

/-- `papOps_spec` for an oracle that allocates in the memory `padO w m`. -/
theorem papOps_specW (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a (padO w m))
    {Pg : IProg} (hprog : ctx.prog = Pg) {env : Compiler.Env} {f : Name} {fd : Decl .impure}
    {ps : List RTy} {rt : RTy} (hsig : SigT Pg f fd ps rt) {args : Array (Arg .impure)}
    {n₀ : Nat} {regs₀ : Regs} {m₁ : MemoryState} {qs : List Pointer}
    (hO : ∀ k (hk : k < args.size), ObjArg env args[k]) (hlt : args.size < ps.length)
    (hnf : args.size < 65536) :
    Triple ctx T call (genLet env (.pap f args) .obj)
      (fun n regs m => n = n₀ ∧ regs = regs₀ ∧ padO w m = m₁ ∧ ArgsRegs env n₀ regs₀ args qs)
      (fun r n regs m => n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
        ∃ P, regs r = some (.addr (.val P)) ∧
          allocPap m₁ (sym (mangle (nameStr f) ++ "._clo")) ps.length qs = .ok (m, P)) := by
  cases w with
  | none => exact papOps_spec hcall hprog hsig hO hlt hnf
  | some c =>
    letI : PadC := ⟨c, gapQ⟩
    exact Arena.Gap.papOps_spec hcall hprog hsig hO hlt hnf

end PureVeir.Proof.RcMain.Free.Bor
