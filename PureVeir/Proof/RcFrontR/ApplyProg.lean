module

public import PureVeir.Proof.RcFrontR.ApplyFull
public import PureVeir.Proof.RcFrontR.ApplyPap
public import PureVeir.Proof.RcFrontR.Fill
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
import all Init.Data.Repr

/-!
# The closures of a program at one level, in a world, with tokens and number objects

The text of `RcReuse/ApplyProg.lean` over the heap of `RcFrontR/Heap.lean`, and the entry of the worlds
(`RcFront/Apply.lean`): in a world with a gap the first argument is a closure at an address that is a multiple of 16
(`NumM.al`), and a gap is made.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.Arena (W padO padMem gapQ viewPad heapInvPad extendsPad globalsOKPad gapApp gapAppN tagOK
  alOK wEnt NumB)

attribute [local instance] rankAny

variable {T : MTy → TypeAttr} {call : CallOracle} [NumM] [LiveB] [CntBound]

/-- **`CloSpecNC` for `n` words from the companion and the declaration**: an oracle whose
    companion symbol of `f` runs `cloLitN` with the runtime of `call` satisfies `CloSpecNC … n`
    when `call` satisfies `CallSpecC` of `f` with `n` parameters. -/
theorem cloSpecNC_of_callSpecC {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    {R : RtCtx} {Pg : IProg} {f : Name} {n : Nat} {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    {call' : CallOracle} {Fw : Nat} (hn : 0 < n)
    (hw : ∀ a m, call' (R.cloSym f) a m = runFuncCFG T call Fw (cloLitN (mangle (nameStr f)) n) a m)
    (hcs : CallSpecC R Pg call f n Bf Pre) : CloSpecNC R Pg call' f n Bf Pre := by
  refine ⟨fun K U G Ap as Tx vs k m m₀ D hv hinv hgl hlv hlen hlive hbytes hrel has hch hcl hbud hpre => ?_⟩
  rw [hw]
  subst hlen
  cases Fw with
  | zero => exact .inl ⟨none, by simp [runFuncCFG, cloLitN, cloBlockN, bindArgs, runFrom]⟩
  | succ fw =>
    have ha := hv.live_ne0 hinv hlive (by omega)
    rw [cloLitN_run hTp _ fw m has hlive hbytes ha]
    have hv1 := hv.depth (m.depth + 1)
    have hch1 : CHeap K U ({ m with depth := m.depth + 1 } : MemoryState) G (as ++ Tx) :=
      hch.frame (DFrame.depth [] m _) (by simp) (by simp)
    rcases hcs.spec K U G as Tx vs k _ m₀ D hv1 hinv hgl hlv rfl hrel has hch1 hcl hbud hpre with
      ⟨op, hop⟩ | ⟨⟨m4, rs⟩, hr, w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext', hrw,
        hch', hcl', hb'⟩
    · refine .inl ⟨op, ?_⟩
      rw [hop]; rfl
    · simp only at hr2 hv' hch'
      subst hr2
      rw [hr]
      exact OkOrFail.ok ⟨w, hcd, hfc, p, rfl, hplt, U', m₀'.popFrame m.depth, D', G', hv'.popFrame _,
        heapInv_popFrame hinv' _, hext'.ext hv' (fun e he => ⟨_, hch'.obj e he⟩) (extends_popFrame _ _),
        RObj_mono_ext (extends_popFrame _ _) w p hrw,
        hch'.frame (DFrame.popFrame [] _ _) (by simp) (by simp), hcl', hb'⟩

/-- **`ApplySpecC` of an oracle that fails at `pg_apply_1`** (partial correctness: a run that calls
    it fails). -/
theorem applySpecC_of_fail {R : RtCtx} {Pg : IProg} {Bf : IVal → IVal → Nat}
    {Pre : IVal → IVal → Prop} (h : ∀ a m, ∃ op, call (sym "pg_apply_1") a m = .fail op) :
    ApplySpecC R Pg call Bf Pre :=
  ⟨fun _ _ _ c x _ _ _ _ m _ _ _ _ _ _ _ _ _ _ _ _ _ => .inl (h _ m)⟩

/-- **`ApplySpecC` from specifications by cases**: when every closure and argument satisfying `P`
    satisfy the precondition of some specification whose budget is at most `Bf` there. -/
theorem ApplySpecC.of_local {R : RtCtx} {Pg : IProg} {Bf : IVal → IVal → Nat}
    {P : IVal → IVal → Prop}
    (h : ∀ vc vx, P vc vx → ∃ (Bf₀ : IVal → IVal → Nat) (Pre₀ : IVal → IVal → Prop),
      ApplySpecC R Pg call Bf₀ Pre₀ ∧ Pre₀ vc vx ∧ Bf₀ vc vx ≤ Bf vc vx) :
    ApplySpecC R Pg call Bf P := by
  refine ⟨fun K U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre => ?_⟩
  obtain ⟨Bf₀, Pre₀, hs, hp, hle⟩ := h vc vx hpre
  refine (hs.spec K U G c x Tx vc vx (k + (Bf vc vx - Bf₀ vc vx)) m m₀ D hv hinv hgl hrc hrx hc hx hch
    hcl (by omega) hp).mono ?_
  rintro r ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'⟩
  exact ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', by omega⟩

/-- The one-word case of `CloSpecNC` is `CloSpec1C`. -/
theorem cloSpec1C_of_NC {R : RtCtx} {Pg : IProg} {f : Name} {Bf : List IVal → Nat}
    {Pre : List IVal → Prop} (h : CloSpecNC R Pg call f 1 Bf Pre) :
    CloSpec1C R Pg call f (fun vx => Bf [vx]) (fun vx => Pre [vx]) :=
  ⟨fun K U G Ap x Tx vx k m m₀ D hv hinv hgl hlive hbytes hrx hx hch hcl hbud hpre =>
    h.spec K U G Ap [x] Tx [vx] k m m₀ D hv hinv hgl rfl rfl (by simpa using hlive)
      (fun i hi j hj => by
        have : i = 0 := by simp at hi; omega
        subst this; simpa using hbytes j hj)
      (fun j h1 h2 => by
        have : j = 0 := by simp at h1; omega
        subst this; simpa using hrx)
      (by simpa using hx) hch hcl hbud hpre⟩

/-- **`ApplySpecC` for the closures of a program, at one level**, for an allocation in the memory of the world. -/
theorem applySpecC_prog0 {wo : W} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decM args m)
    (hfree : FreeOK call)
    (halloc : ∀ args m, call (sym "pg_alloc") args m = pgAlloc args (padO wo m))
    {call' : CallOracle} {F : Nat}
    (happ : ∀ args m, call' (sym "pg_apply_1") args m = runFuncCFG T call F applyRCLit args m)
    {R : RtCtx} {Pg : IProg} {Cs : List Name} {ar : Name → Nat} {Bf : Name → List IVal → Nat}
    {Pre : Name → List IVal → Prop}
    (har : ∀ g ∈ Cs, R.arity g = ar g) (hPar : ∀ g ∈ Cs, Pg.arity? g = some (ar g))
    (hbig : ∀ g ∈ Cs, ar g < 8190)
    (hclo : ∀ g ∈ Cs, CloSpecNC R Pg call g (ar g) (Bf g) (Pre g)) :
    ApplySpecC R Pg call' (PapBudget ar Bf) (PapPre Cs ar Pre) := by
  refine ApplySpecC.of_local fun vc vx hp => ?_
  obtain ⟨g, hg, us, rfl, hlt, hsat⟩ := hp
  by_cases hpart : us.length + 1 < ar g
  · refine ⟨fun _ _ => us.length, fun vc _ => ∃ us', vc = .pap g us' ∧ us'.length = us.length,
      applySpecC_pap hT8 hT hT16 hTp fi hinc hdec hfree halloc happ
        (by have := hbig g hg; omega) (har g hg) (hPar g hg) hpart, ⟨us, rfl, rfl⟩, ?_⟩
    simp [PapBudget, hpart]
  · have hs : us.length + 1 = ar g := by omega
    have hpre := hsat hs
    have hle : PapBudget ar Bf (.pap g us) vx = Bf g (us ++ [vx]) + us.length := by
      simp [PapBudget, hpart]
    cases hus : us with
    | nil =>
      subst hus
      have h1 : ar g = 1 := by simpa using hs.symm
      have hspec := hclo g hg
      rw [h1] at hspec
      refine ⟨fun _ vx => Bf g [vx], fun vc vx => vc = .pap g [] ∧ Pre g [vx],
        applySpecC_clo1 hT8 hT hT16 hTp fi hdec hfree happ (by rw [har g hg, h1])
          (by rw [hPar g hg, h1]) (cloSpec1C_of_NC hspec), ⟨rfl, by simpa using hpre⟩, ?_⟩
      rw [hle]; simp
    | cons u us' =>
      subst hus
      have hspec := hclo g hg
      rw [← hs] at hspec
      refine ⟨cloBudget (Bf g), fun vc vx => ∃ us'', vc = .pap g us'' ∧ us''.length = (u :: us').length ∧
          Pre g (us'' ++ [vx]),
        applySpecC_cloN hT8 hT hT16 hTp
          (fun m => by rw [halloc]; exact pgAlloc_max_fail _ rfl) fi hinc hdec hfree happ (by simp)
          (by have := hbig g hg; omega) (by rw [har g hg, hs]) (by rw [hPar g hg, hs]) hspec,
        ⟨u :: us', rfl, rfl, hpre⟩, ?_⟩
      rw [hle]; simp [cloBudget]

/-- **`pg_apply_1` with the entry of a world with a gap.** If an oracle satisfies the specification, so does the
    oracle that first tests the address and the tag of the closure and makes a gap. -/
theorem applySpecC_gap [NumB] (hal : NumM.al) (c : Nat)
    {g₀ : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)} {call' : CallOracle}
    {R : RtCtx} {Pg : IProg} {Bf : IVal → IVal → Nat}
    {Pre : IVal → IVal → Prop} (h : ApplySpecC R Pg (fun _ => g₀) Bf Pre)
    (happ : ∀ a m, call' (sym "pg_apply_1") a m = gapAppN c g₀ a m)
    (hpap : ∀ vc vx, Pre vc vx → ∃ f us, vc = .pap f us) : ApplySpecC R Pg call' Bf Pre := by
  refine ⟨fun K U G c' x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre => ?_⟩
  obtain ⟨f, us, hvc⟩ := hpap vc vx hpre
  have htag : tagOK #[.addr (.val ⟨UInt64.ofNat c'⟩), .addr (.val ⟨UInt64.ofNat x⟩)] m = true ∧
      alOK #[.addr (.val ⟨UInt64.ofNat c'⟩), .addr (.val ⟨UInt64.ofNat x⟩)] = true := by
    subst hvc
    obtain ⟨g, hg, rfl, -, hcc, -⟩ := cloFactsN hv hch hcl hrc
    have h0 : BytesVal m (g.a + 7) 1 245 := hcc.tag
    have h1 := h0.2 0 Nat.zero_lt_one
    have h2 : (UInt64.ofNat g.a).toNat = g.a := UInt64.toNat_ofNat_of_lt' hc
    have h3 : g.a % 16 = 0 := hch.udisj.al hal g (hch.sub g hg) (cClo_arrI hcc)
    simp only [Nat.add_zero] at h1
    constructor
    · simp only [tagOK, h2, h1]
      rfl
    · unfold alOK
      split
      · rfl
      · simp [h2, h3]
  rw [happ, gapAppN, if_pos htag.2, gapApp, htag.1, if_pos rfl]
  have he := extendsPad (c := c) (Q := gapQ) hinv
  refine (h.spec K U G c' x Tx vc vx k (padMem c gapQ m) (padMem c gapQ m₀) _ (viewPad hv) (heapInvPad hinv)
    (globalsOKPad hgl) (RObj_mono_ext he _ _ hrc) (RObj_mono_ext he _ _ hrx) hc hx (cHeapPadO (w := some c) hch) hcl hbud
    hpre).mono ?_
  rintro r ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'⟩
  exact ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv',
    (keepPad (w := some c) hinv).trans hext (fun _ h => h), hrw, hch', hcl', hbud'⟩

/-- **`pg_apply_1` of a world for the closures of a program.** -/
theorem applySpecC_prog [NumB] {wo : W} (hal : wo ≠ none → NumM.al) {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decM args m)
    (hfree : FreeOK call)
    (halloc : ∀ args m, call (sym "pg_alloc") args m = pgAlloc args (padO wo m))
    {call' : CallOracle} {F : Nat}
    (happ : ∀ args m, call' (sym "pg_apply_1") args m =
      wEnt wo (sym "pg_apply_1") (runFuncCFG T call F applyRCLit) args m)
    {R : RtCtx} {Pg : IProg} {Cs : List Name} {ar : Name → Nat} {Bf : Name → List IVal → Nat}
    {Pre : Name → List IVal → Prop}
    (har : ∀ g ∈ Cs, R.arity g = ar g) (hPar : ∀ g ∈ Cs, Pg.arity? g = some (ar g))
    (hbig : ∀ g ∈ Cs, ar g < 8190)
    (hclo : ∀ g ∈ Cs, CloSpecNC R Pg call g (ar g) (Bf g) (Pre g)) :
    ApplySpecC R Pg call' (PapBudget ar Bf) (PapPre Cs ar Pre) := by
  cases wo with
  | none => exact applySpecC_prog0 (wo := none) hT8 hT hT16 hTp fi hinc hdec hfree halloc happ har hPar hbig hclo
  | some c =>
    refine applySpecC_gap (hal nofun) c (g₀ := runFuncCFG T call F applyRCLit)
      (applySpecC_prog0 (wo := some c) hT8 hT hT16 hTp fi hinc hdec hfree halloc (F := F) (fun _ _ => rfl) har hPar
        hbig hclo) (fun a m => by rw [happ]; simp only [wEnt, ite_true]) ?_
    rintro vc vx ⟨g, -, us, hu, -⟩
    exact ⟨g, us, hu⟩

end PureVeir.Proof.RcMain.Free.Reu
