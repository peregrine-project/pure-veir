module

public import PureVeir.Proof.DirApply.Run
public import PureVeir.Proof.RcFront.Apply
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# `pg_apply_1` with calls on registers satisfies the present specification

`ApplySpecC` of `RcFree/Mem.lean` for an oracle that runs `applyDir applyRCLit`:

* `CloSpecDC`: what a companion on registers does, as `CloSpecNC` without the array;
  `cloSpecDC_of_callSpecC`: it follows from the specification of the declaration;
* `applySpecC_dir`: a saturated application of a closure of arity `≤ dirMax`;
* `applySpecC_lit`: every other application, from a proof for `applyRCLit`;
* `applySpecC_dirProg`: the closures of a program, in every world.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.Dir

variable {T : MTy → TypeAttr} {call : CallOracle} {pd : Nat → Nat} [NumM] [LiveB]

/-- **The specification of the code of the closures of `f`, on `c` registers**: `CloSpecNC` without the array. -/
structure CloSpecDC (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (n c : Nat)
    (Bf : List IVal → Nat) (Pre : List IVal → Prop) : Prop where
  spec : ∀ (U G : List CEnt) (as Tx : List Nat) (vs : List IVal) (k : Nat) (m m₀ : MemoryState) (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ → vs.length = as.length →
    as.length = n →
    (∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j]) →
    (∀ a ∈ as, a < 2 ^ 64) → CHeap U m G (as ++ Tx) → CClosed G (as ++ Tx) →
    total G (as ++ Tx) + (Bf vs + k) < 2 ^ 32 → Pre vs →
    OkOrFail (call (R.cloSym f) (dirVals c as).toArray m)
      fun r => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧ RObj R m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32

/-- **`CloSpecDC` from the companion and the declaration.** -/
theorem cloSpecDC_of_callSpecC {R : RtCtx} {Pg : IProg} {f : Name} {n c : Nat} {Bf : List IVal → Nat}
    {Pre : List IVal → Prop} {call' : CallOracle} {Fw : Nat}
    (hw : ∀ a m, call' (R.cloSym f) a m = runFuncCFG T call Fw (dirCloN (mangle (nameStr f)) n c) a m)
    (hcs : CallSpecC R Pg call f n Bf Pre) : CloSpecDC R Pg call' f n c Bf Pre := by
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv hgl hlv hlen hrel has hch hcl hbud hpre => ?_⟩
  rw [hw]
  subst hlen
  cases Fw with
  | zero =>
    refine .inl ⟨none, ?_⟩
    simp only [runFuncCFG, dirCloN]
    cases bindArgs (dirPs c (cloArgs as.length)) (dirVals c as) <;> rfl
  | succ fw =>
    rw [dirCloN_run _ fw c m as]
    have hv1 := hv.depth (m.depth + 1)
    have hch1 : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G (as ++ Tx) :=
      hch.frame (DFrame.depth [] m _) (by simp) (by simp)
    rcases hcs.spec U G as Tx vs k _ m₀ D hv1 hinv hgl hlv rfl hrel has hch1 hcl hbud hpre with
      ⟨op, hop⟩ | ⟨⟨m4, rs⟩, hr, w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext', hrw,
        hch', hcl', hb'⟩
    · refine .inl ⟨op, ?_⟩
      rw [hop]; rfl
    · simp only at hr2 hv' hch'
      subst hr2
      rw [hr]
      exact OkOrFail.ok ⟨w, hcd, hfc, p, rfl, hplt, U', m₀'.popFrame m.depth, D', G', hv'.popFrame _,
        heapInv_popFrame hinv' _, hext'.trans (extends_popFrame _ _),
        RObj_mono_ext (extends_popFrame _ _) w p hrw,
        hch'.frame (DFrame.popFrame [] _ _) (by simp) (by simp), hcl', hb'⟩

/-- The entry of `pg_apply_1` with calls on registers. -/
theorem applyDir_entry (f : Nat) (v0 v1 : RuntimeValue) (m : MemoryState) :
    runFuncCFG T call f (applyDir pd applyRCLit) #[v0, v1] m =
      (runFrom T call (dirBs pd) f apEntry.ops.toList apEntry.term
        (Regs.set (Regs.set (fun _ => none) "x1" v1) "x0" v0) { m with depth := m.depth + 1 }) >>=
        fun p => .ok (p.2.popFrame m.depth, #[p.1]) := rfl

/-! ## A saturated application of small arity -/

/-- **`ApplySpecC` for the closures of arity `k ≤ dirMax` that the application saturates.** -/
theorem applySpecC_dir {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decM args m)
    (hfree : FreeOK call)
    {call' : CallOracle} {F : Nat}
    (happ : ∀ args m, call' (sym "pg_apply_1") args m = runFuncCFG T call F (applyDir pd applyRCLit) args m)
    {R : RtCtx} {Pg : IProg} {f : Name} {ar : Nat} (hk : ar ∈ dirAr)
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (har : R.arity f = ar) (hPar : Pg.arity? f = some ar)
    (hpd : ar ≤ pd ar) (hspec : CloSpecDC R Pg call f ar (pd ar) Bf Pre) :
    ApplySpecC R Pg call' (cloBudget Bf)
      (fun vc vx => ∃ us, vc = .pap f us ∧ us.length + 1 = ar ∧ Pre (us ++ [vx])) := by
  refine ⟨fun U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre => ?_⟩
  obtain ⟨us, rfl, hus, hpre⟩ := hpre
  simp only [cloBudget] at hbud
  have hk8 := (lt_of_dirAr hk).2
  -- the callee's frame
  have hfM : DFrame ([] : List CEnt) m ({ m with depth := m.depth + 1 } : MemoryState) := DFrame.depth [] m _
  have hchM : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G (c :: x :: Tx) :=
    hch.frame hfM (by simp) (by simp)
  have hvM := hv.depth (m.depth + 1)
  obtain ⟨g, hg, rfl, hws, hcc, har', hnf', hcnt, hrus, -, -, fp, hfp, hglob⟩ := cloFactsN hvM hchM hcl hrc
  rw [har] at har'
  have hgs := hcc.size
  have hglt := hcc.lt
  have hc0 := hcc.ne0
  have hlen : g.ws.length + 1 = ar := by omega
  have hwlt : ∀ i (hi : i < g.ws.length), g.ws[i] < 2 ^ 64 := fun i hi => by
    have := (hcc.fields i hi).1; simpa using this
  have hw : ∀ i (h : i < g.ws.length), PtrAt ({ m with depth := m.depth + 1 } : MemoryState)
      (g.a + 24 + 8 * i) g.ws[i] := fun i hi => by
    have hfld := hcc.fields i hi
    exact hcc.obj.scalarAt (b := g.a + 24 + 8 * i) (k := 8) (by omega) (by omega)
      (by unfold cloObjOff at hfld; rwa [show g.a + (24 + 8 * i) = g.a + 24 + 8 * i by omega] at hfld)
  have hrel : ∀ m₀', Extends m₀ m₀' → ∀ j (h1 : j < (us ++ [vx]).length) (h2 : j < (g.ws ++ [x]).length),
      RObj R m₀' (us ++ [vx])[j] (g.ws ++ [x])[j] := by
    intro m₀' he j h1 h2
    rw [getElem_append_single h1, getElem_append_single h2]
    by_cases hj : j < us.length
    · simp only [hj, show j < g.ws.length by omega, ↓reduceDIte]
      exact RObj_mono_ext he _ _ (hrus j (by omega) (by omega))
    · simp only [hj, show ¬ j < g.ws.length by omega, ↓reduceDIte]
      exact RObj_mono_ext he _ _ hrx
  have has : ∀ a ∈ g.ws ++ [x], a < 2 ^ 64 := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact hwlt i hi
    · rw [List.mem_singleton.mp ha]; exact hx
  -- the call and the return, from the memory after the release of the closure
  have tail : ∀ {G₁ : List CEnt} {D₁ : List Nat} {m₀₁ m₁ : MemoryState} {r : Regs} (fu : Nat),
      CountViewD (U.map CEnt.a) D₁ m₀₁ m₁ → HeapInv m₀₁ → GlobalsOK m₀₁ → Extends m₀ m₀₁ →
      CHeap U m₁ G₁ (g.ws ++ x :: Tx) → CClosed G₁ (g.ws ++ x :: Tx) →
      total G₁ (g.ws ++ x :: Tx) + (Bf (us ++ [vx]) + k) < 2 ^ 32 → DirRegs ar g.a x fp g.ws r →
      OkOrFail (runFrom T call (dirBs pd) (fu + 1) (dirBc pd ar).ops.toList (dirBc pd ar).term r m₁)
        fun a => ∃ w, (∃ n, applyVal Pg n (.pap f us) [vx] = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
          (#[a.1] : Array RuntimeValue) = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
          ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
            CountViewD (U'.map CEnt.a) D' m₀' (a.2.popFrame m.depth) ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧
            RObj R m₀' w p ∧ CHeap U' (a.2.popFrame m.depth) G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧
            total G' (p :: Tx) + k < 2 ^ 32 := by
    intro G₁ D₁ m₀₁ m₁ r fu h1 h2 h3 h4 h5 h6 h7 h8
    have hga : m₁.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f) := by
      rw [h1.globalAt h2.1]; exact h4.globalAt _ _ hglob
    have hs := hspec.spec U G₁ (g.ws ++ [x]) Tx (us ++ [vx]) k m₁ m₀₁ D₁ h1 h2 h3 (by simp; omega)
      (by simp; omega) (hrel _ h4) has (by simpa using h5) (by simpa using h6) (by simpa using h7) hpre
    refine (dirBc_run hlen hpd h8 hga hs (fun a ⟨_, _, _, p, h, _⟩ => ⟨_, h⟩) fu).mono ?_
    rintro ⟨rv, m4⟩ ⟨w, ⟨n, hn⟩, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext', hrw, hch', hcl', hb'⟩
    cases n with
    | zero => rw [callDecl_zero] at hn; cases hn
    | succ n =>
      refine ⟨w, ⟨n + 2, ?_⟩, hfc, p, hr2, hplt, U', m₀'.popFrame m.depth, D', G',
        hv'.popFrame _, heapInv_popFrame hinv' _, h4.trans (hext'.trans (extends_popFrame _ _)),
        RObj_mono_ext (extends_popFrame _ _) w p hrw,
        hch'.frame (DFrame.popFrame [] _ _) (by simp) (by simp), hcl', hb'⟩
      rw [applyVal_pap_exact (P := Pg) (n := n) f us [vx] ar (by simp) hPar (by simp [hus])]
      exact hn
  -- the run up to the case
  rw [happ, applyDir_entry]
  refine OkOrFail.bind ?_ (fun a ha => OkOrFail.ok ha)
  refine okOrFail_runFrom 5 (fun fu => ?_) F
  obtain ⟨r1, e0, e1, e6, e11, ⟨b, e15, hb⟩, hops⟩ :=
    apEntry_ops (T := T) (call := call) hT16 hT g.a (by omega) hc0 ({ m with depth := m.depth + 1 })
      (Regs.set (Regs.set (fun _ => none) "x1" (wv x)) "x0" (wv g.a)) (by simp [Regs.set]) har' hnf' hcnt (by omega)
  have hnp : ¬ us.length + 1 < ar := by omega
  rw [show fu + 5 = (fu + 4) + 1 from rfl,
    apEntry_step (b := dirSwitch) (by rw [ite_eq_right hnp]; rfl) rfl hops e11]
  rw [show fu + 4 = (fu + 3) + 1 from rfl,
    dirSwitch_run (b := dirB0 ar) (by omega) e6 (by rw [ite_eq_left hk]; exact (dirB_of hk).1) rfl]
  obtain ⟨r2, hr2, hrun2⟩ := dirB0_run (x := x) (call := call) hTp hk hlen (by omega) hw hfp
    (by rw [e0]; simp [Regs.set]) (by rw [e1]; simp [Regs.set]) e15 (fu + 2)
  rw [show fu + 3 = (fu + 2) + 1 from rfl, hrun2]
  have hN := refs_cons_self G (x :: Tx) g.a
  by_cases h1 : refs G (g.a :: x :: Tx) g.a = 1
  · -- a unique closure: its captured references move into the registers
    have hgU := hchM.sub g hg
    rw [ite_eq_left (hb.mpr h1)]
    have hpf := pgFree_at hcc.obj (by omega) hcc.uniq
    have hfr := hpf
    rw [← hfree.free (by omega) fun ha => hchM.udisj.al ha g hgU (cClo_arrI hcc)] at hfr
    obtain ⟨r3, hr3, hrun3⟩ := dirBu_run (T := T) hk hlen hr2 hfr (fu + 1)
    rw [show fu + 2 = (fu + 1) + 1 from rfl, hrun3]
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hg
    obtain ⟨hchd, hT0, hwsd, hne⟩ := hchM.detach h1 (cClo_arrI hcc)
    obtain ⟨D3, hv3⟩ := hvM.free hpf
    refine tail fu hv3 hinv hgl (Extends.refl _) (hchd.kill hgU hne) (hcl.detach hT0 hwsd) ?_ hr3
    simp only [total, List.length_cons, List.length_append, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons] at hbud ⊢
    omega
  · -- a shared closure: `pg_inc` on the captured words, then `pg_dec`
    rw [ite_eq_right fun h => h1 (hb.mp h)]
    let P : MemoryState → Prop := fun m₀' => GlobalsOK m₀' ∧ Extends m₀ m₀'
    let I : Nat → MemoryState → Prop := fun i m' =>
      CMem U P ((g.ws.take i).reverse ++ g.a :: x :: Tx) g.ws ((g.ws.length - i) + (Bf (us ++ [vx]) + k)) m'
    have hI : ∀ i (h : i < g.ws.length) m', I i m' →
        ∃ m'' v, call (sym "pg_inc") #[wv g.ws[i]] m' = .ok (m'', #[v]) ∧ I (i + 1) m'' := by
      intro i hi m' h
      have h' : CMem U P ((g.ws.take i).reverse ++ g.a :: x :: Tx) g.ws
          ((g.ws.length - (i + 1) + (Bf (us ++ [vx]) + k)) + 1) m' := by
        have e : g.ws.length - i + (Bf (us ++ [vx]) + k) =
          (g.ws.length - (i + 1) + (Bf (us ++ [vx]) + k)) + 1 := by omega
        rw [← e]; exact h
      obtain ⟨m'', h2, h3⟩ := CMem.inc hT fi hinc h' (.inr (List.getElem_mem hi)) (hwlt i hi)
      refine ⟨m'', _, h2, ?_⟩
      show CMem U P ((g.ws.take (i + 1)).reverse ++ g.a :: x :: Tx) _ _ _
      rw [take_succ_reverse hi]; exact h3
    have hperm : (g.ws.reverse ++ g.a :: x :: Tx).Perm (g.a :: (g.ws.reverse ++ x :: Tx)) := List.perm_middle
    have hD : ∀ m', I g.ws.length m' → OkOrFail (call (sym "pg_dec") #[wv g.a] m') fun r =>
        r.2 = #[wv g.a] ∧ CMem U P (g.ws.reverse ++ x :: Tx) [] (Bf (us ++ [vx]) + k + 1) r.1 := by
      intro m' h
      have h' : CMem U P (g.ws.reverse ++ g.a :: x :: Tx) g.ws (Bf (us ++ [vx]) + k) m' := by
        have h2 : CMem U P ((g.ws.take g.ws.length).reverse ++ g.a :: x :: Tx) g.ws
          ((g.ws.length - g.ws.length) + (Bf (us ++ [vx]) + k)) m' := h
        rwa [List.take_length, Nat.sub_self, Nat.zero_add] at h2
      obtain ⟨m₀', D', G', h1, h2, h3, h4, h5, h6, -⟩ := h'
      have h'' : CMem U P (g.a :: (g.ws.reverse ++ x :: Tx)) [] (Bf (us ++ [vx]) + k) m' := by
        refine ⟨m₀', D', G', h1, h2, h3, h4.perm hperm, h5.perm hperm, ?_, fun _ h => by cases h⟩
        have := hperm.length_eq
        simp only [total] at h6 ⊢; omega
      exact CMem.dec hT8 hT hT16 hTp fi hdec hfree h'' (by omega)
    have h0 : I 0 ({ m with depth := m.depth + 1 } : MemoryState) := by
      refine ⟨m₀, D, G, hvM, hinv, ⟨hgl, Extends.refl _⟩, by simpa using hchM, by simpa using hcl, ?_, fun p hp =>
        .inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, hp⟩))⟩
      simp only [List.take_zero, List.reverse_nil, List.nil_append]
      omega
    rw [show fu + 2 = (fu + 1) + 1 from rfl]
    rcases dirBs_run (T := T) hk hlen hI hD hr2 h0 (fu + 1) with ⟨op, hop⟩ | ⟨r3, m3, hr3, hQ, hrun3⟩
    · exact .inl ⟨op, hop⟩
    rw [hrun3]
    obtain ⟨m₀3, D3, G3, hv3, hinv3, ⟨hgl3, hext3⟩, hch3, hcl3, hb3, -⟩ := hQ
    have hpermB : (g.ws.reverse ++ x :: Tx).Perm (g.ws ++ x :: Tx) :=
      (List.reverse_perm g.ws).append_right _
    exact tail fu hv3 hinv3 hgl3 hext3 (hch3.perm hpermB) (hcl3.perm hpermB)
      (by have := hpermB.length_eq; simp only [total] at hb3 ⊢; omega) hr3

/-! ## Every other application -/

/-- **Where `applyDir` runs as `applyRCLit`**, at one closure of arity `ar` with `nf` captured words. -/
theorem applyDir_lit {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {call' : CallOracle} {F : Nat}
    (happ : ∀ args m, call' (sym "pg_apply_1") args m = runFuncCFG T call F (applyDir pd applyRCLit) args m)
    {a x ar nf n : Nat} {m : MemoryState} (ha : a + 24 < 2 ^ 64) (hc0 : a ≠ 0)
    (har' : HalfAt ({ m with depth := m.depth + 1 } : MemoryState) (a + 16) ar)
    (hnf' : HalfAt ({ m with depth := m.depth + 1 } : MemoryState) (a + 18) nf)
    (hcnt : ScalarAt ({ m with depth := m.depth + 1 } : MemoryState) a 4 n) (hul : nf < 65535)
    (hor : nf + 1 < ar ∨ ar ∉ dirAr) {Q : MemoryState × Array RuntimeValue → Prop}
    (hs : ∀ F, OkOrFail (runFuncCFG T call F applyRCLit #[wv a, wv x] m) Q) :
    OkOrFail (call' (sym "pg_apply_1") #[wv a, wv x] m) Q := by
  obtain ⟨r1, -, -, e6, e11, -, hops⟩ :=
    apEntry_ops (T := T) (call := call) hT16 hT a (by omega) hc0 ({ m with depth := m.depth + 1 })
      (Regs.set (Regs.set (fun _ => none) "x1" (wv x)) "x0" (wv a)) (by simp [Regs.set]) har' hnf' hcnt (by omega)
  have harl : ar < 65536 := by have := har'.1; simpa using this
  rw [happ, applyDir_entry]
  -- the run with one more step than the run of `applyRCLit`
  suffices hfu : ∀ fu, ∃ F', runFrom T call (dirBs pd) (fu + 2) apEntry.ops.toList apEntry.term
      (Regs.set (Regs.set (fun _ => none) "x1" (wv x)) "x0" (wv a)) { m with depth := m.depth + 1 } =
      runFrom T call applyRCLit.blocks F' apEntry.ops.toList apEntry.term
      (Regs.set (Regs.set (fun _ => none) "x1" (wv x)) "x0" (wv a)) { m with depth := m.depth + 1 } by
    rcases runFrom_fuel T call (dirBs pd) F 2 apEntry.ops.toList apEntry.term
      (Regs.set (Regs.set (fun _ => none) "x1" (wv x)) "x0" (wv a)) { m with depth := m.depth + 1 } with h1 | h1
    · refine .inl ⟨none, ?_⟩
      show runFrom T call (dirBs pd) F _ _ (Regs.set (Regs.set (fun _ => none) "x1" (wv x)) "x0" (wv a)) _ >>= _ = _
      rw [h1]; rfl
    · obtain ⟨F', hF⟩ := hfu F
      have h2 := hs F'
      simp only [applyRCLit_entry] at h2
      show OkOrFail (runFrom T call (dirBs pd) F _ _ (Regs.set (Regs.set (fun _ => none) "x1" (wv x)) "x0" (wv a)) _ >>= _) _
      rw [h1, hF]; exact h2
  intro fu
  by_cases hpart : nf + 1 < ar
  · refine ⟨fu + 2, ?_⟩
    rw [apEntry_step (b := apPartial) (by rw [ite_eq_left hpart]; rfl) rfl hops e11,
      apEntry_step (b := apPartial) (by rw [ite_eq_left hpart]; rfl) rfl hops e11]
    exact runFrom_blocks partL_ok _ _ _ _ _ (by decide)
  · refine ⟨fu + 1, ?_⟩
    rw [apEntry_step (b := dirSwitch) (by rw [ite_eq_right hpart]; rfl) rfl hops e11,
      apEntry_step (b := apFull) (by rw [ite_eq_right hpart]; rfl) rfl hops e11,
      dirSwitch_run (b := apArr) harl e6 (by rw [ite_eq_right (hor.resolve_left hpart)]; rfl) rfl]
    exact runFrom_blocks arrL_ok _ _ _ _ _ (by decide)

/-- **Where `applyDir` runs as `applyRCLit`.** A specification of the oracle that runs `applyRCLit`, on closures that
    the application leaves unsaturated or whose arity is above `dirMax`, holds for the one that runs `applyDir`. -/
theorem applySpecC_lit {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {call' : CallOracle} {F : Nat}
    (happ : ∀ args m, call' (sym "pg_apply_1") args m = runFuncCFG T call F (applyDir pd applyRCLit) args m)
    {R : RtCtx} {Pg : IProg} {Bf : IVal → IVal → Nat} {Pre : IVal → IVal → Prop}
    (hp : ∀ vc vx, Pre vc vx → ∃ f us, vc = .pap f us ∧ us.length < 65535 ∧
      (us.length + 1 < R.arity f ∨ R.arity f ∉ dirAr))
    (h : ∀ F, ApplySpecC R Pg (fun _ => runFuncCFG T call F applyRCLit) Bf Pre) : ApplySpecC R Pg call' Bf Pre := by
  refine ⟨fun U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre => ?_⟩
  obtain ⟨f, us, rfl, hul, hor⟩ := hp vc vx hpre
  have hs := fun F => (h F).spec U G c x Tx _ vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre
  have hvM := hv.depth (m.depth + 1)
  have hchM : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G (c :: x :: Tx) :=
    hch.frame (DFrame.depth [] m _) (by simp) (by simp)
  obtain ⟨g, hg, rfl, hws, hcc, har', hnf', hcnt, -⟩ := cloFactsN hvM hchM hcl hrc
  exact applyDir_lit hT hT16 happ (by have := hcc.size; have := hcc.lt; omega) hcc.ne0 har' hnf' hcnt hul hor hs

/-! ## The closures of a program -/

/-- The specification of the companion of `f`: on `pd n` registers up to `dirMax`, on an array above. -/
def CloSpecD (pd : Nat → Nat) (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (n : Nat) (Bf : List IVal → Nat)
    (Pre : List IVal → Prop) : Prop :=
  if n ∈ dirAr then CloSpecDC R Pg call f n (pd n) Bf Pre else CloSpecNC R Pg call f n Bf Pre

open PureVeir.Proof.Arena (W padO gapAppN wEnt NumB)

/-- **`ApplySpecC` for the closures of a program, with calls on registers**: `Bor.applySpecC_prog0`. -/
theorem applySpecC_dirProg0 {wo : W} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decM args m)
    (hfree : FreeOK call)
    (halloc : ∀ args m, call (sym "pg_alloc") args m = pgAlloc args (padO wo m))
    {call' : CallOracle} {F : Nat}
    (happ : ∀ args m, call' (sym "pg_apply_1") args m = runFuncCFG T call F (applyDir pd applyRCLit) args m)
    {R : RtCtx} {Pg : IProg} {Cs : List Name} {ar : Name → Nat} {Bf : Name → List IVal → Nat}
    {Pre : Name → List IVal → Prop}
    (har : ∀ g ∈ Cs, R.arity g = ar g) (hPar : ∀ g ∈ Cs, Pg.arity? g = some (ar g))
    (hbig : ∀ g ∈ Cs, ar g < 8190)
    (hpd : ∀ k, k ≤ pd k) (hclo : ∀ g ∈ Cs, CloSpecD pd R Pg call g (ar g) (Bf g) (Pre g)) :
    ApplySpecC R Pg call' (PapBudget ar Bf) (PapPre Cs ar Pre) := by
  refine ApplySpecC.of_local fun vc vx hp => ?_
  obtain ⟨g, hg, us, rfl, hlt, hsat⟩ := hp
  have hb := hbig g hg
  by_cases hpart : us.length + 1 < ar g
  · refine ⟨fun _ _ => us.length, fun vc _ => ∃ us', vc = .pap g us' ∧ us'.length = us.length,
      applySpecC_lit hT hT16 happ ?_ (fun F => Bor.applySpecC_pap hT8 hT hT16 hTp fi hinc hdec hfree halloc
        (F := F) (fun _ _ => rfl) (by omega) (har g hg) (hPar g hg) hpart), ⟨us, rfl, rfl⟩, ?_⟩
    · rintro vc vx ⟨us', rfl, hl⟩
      exact ⟨g, us', rfl, by omega, .inl (by rw [har g hg]; omega)⟩
    · simp [PapBudget, hpart]
  · have hs : us.length + 1 = ar g := by omega
    have hpre := hsat hs
    have hle : PapBudget ar Bf (.pap g us) vx = Bf g (us ++ [vx]) + us.length := by
      simp [PapBudget, hpart]
    have hc := hclo g hg
    unfold CloSpecD at hc
    by_cases hd : ar g ∈ dirAr
    · rw [ite_eq_left hd] at hc
      exact ⟨cloBudget (Bf g), _, applySpecC_dir hT8 hT hT16 hTp fi hinc hdec hfree happ hd (har g hg) (hPar g hg)
          (hpd _) hc, ⟨us, rfl, hs, hpre⟩, by rw [hle]; simp [cloBudget]⟩
    · rw [ite_eq_right hd, ← hs] at hc
      have h0 : 0 < us.length := by
        rcases Nat.eq_zero_or_pos us.length with h | h
        · exact absurd (by rw [← hs, h]; decide) hd
        · exact h
      refine ⟨cloBudget (Bf g), fun vc vx => ∃ us', vc = .pap g us' ∧ us'.length = us.length ∧ Pre g (us' ++ [vx]),
        applySpecC_lit hT hT16 happ ?_ (fun F => applySpecC_cloN hT8 hT hT16 hTp fi hinc hdec hfree (F := F)
          (fun _ _ => rfl) h0 (by omega) (by rw [har g hg, hs]) (by rw [hPar g hg, hs]) hc),
        ⟨us, rfl, rfl, hpre⟩, by rw [hle]; simp [cloBudget]⟩
      rintro vc vx ⟨us', rfl, hl, -⟩
      exact ⟨g, us', rfl, by omega, .inr (by rw [har g hg]; exact hd)⟩

/-- **`pg_apply_1` with calls on registers for the closures of a program, in every world.** -/
theorem applySpecC_dirProg [NumB] (hal : NumM.al) {wo : W} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decM args m)
    (hfree : FreeOK call)
    (halloc : ∀ args m, call (sym "pg_alloc") args m = pgAlloc args (padO wo m))
    {call' : CallOracle} {F : Nat}
    (happ : ∀ args m, call' (sym "pg_apply_1") args m =
      wEnt wo (sym "pg_apply_1") (runFuncCFG T call F (applyDir pd applyRCLit)) args m)
    {R : RtCtx} {Pg : IProg} {Cs : List Name} {ar : Name → Nat} {Bf : Name → List IVal → Nat}
    {Pre : Name → List IVal → Prop}
    (har : ∀ g ∈ Cs, R.arity g = ar g) (hPar : ∀ g ∈ Cs, Pg.arity? g = some (ar g))
    (hbig : ∀ g ∈ Cs, ar g < 8190)
    (hpd : ∀ k, k ≤ pd k) (hclo : ∀ g ∈ Cs, CloSpecD pd R Pg call g (ar g) (Bf g) (Pre g)) :
    ApplySpecC R Pg call' (PapBudget ar Bf) (PapPre Cs ar Pre) := by
  cases wo with
  | none =>
    exact applySpecC_dirProg0 (wo := none) hT8 hT hT16 hTp fi hinc hdec hfree halloc happ har hPar hbig hpd hclo
  | some c =>
    refine Bor.applySpecC_gap hal c (g₀ := runFuncCFG T call F (applyDir pd applyRCLit))
      (applySpecC_dirProg0 (wo := some c) hT8 hT hT16 hTp fi hinc hdec hfree halloc (F := F) (fun _ _ => rfl) har
        hPar hbig hpd hclo) (fun a m => by rw [happ]; simp only [wEnt, ite_true]) ?_
    rintro vc vx ⟨g, -, us, hu, -⟩
    exact ⟨g, us, hu⟩

end PureVeir.Proof.RcMain.Free
