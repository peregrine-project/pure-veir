module

public import PureVeir.Proof.Prim.StubPrim
public import PureVeir.Proof.RcFront.KnotB
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The call rule for a primitive that needs `NLA`

The stub of a kernel meets its contract on the memories with `NLA` (no live object of a frame that has ended,
`PrimSpecN`). The rule for a whole program (`callSpecCB_knot_progS`) asks the contract of each builtin on every
memory. `callSpecCB_knot_progN` is that rule with both the contracts of the builtins and the conclusion at
`guardOracle (knotB …)`, that is on the memories with `NLA`. The one new premise is that the runtime keeps `NLA`.

The proof goes through the knot `knotN`, whose runtime and table are guarded. `knotN_eq`: at every symbol but the
four of the counted runtime it is `guardOracle (knotB …)`. The transport is that of `Prim/Guarded.lean`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Bor

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Live.Bor (BorB)
open PureVeir.Proof.Mpn (guardExt guardOracle guardExt_eq guardExt_not okOrFail_guard EqNLA runFuncCFG_eqNLA)
open PureVeir.Proof.Arena (W padO padMem padObj gapQ wAl wFree wEnt gapApp gapAppN NumB knotR extR tabR rcGR
  rcGR_mono knotR_eq knotR_fix symdi symfd symfi symad symai symaf)
open PureVeir.Proof.Prim (PrimSpecN StubSig)
open PureVeir.Proof.Ren (chainF limF limF_eq)

variable {T : MTy → TypeAttr} {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray} [NumB]
  {rt : CallOracle} {w : W}

/-! ## The knots of the worlds keep `NLA` -/

omit [NumB] in
theorem padMem_nla {c Q : Nat} {m : MemoryState} (h : NLA m) : NLA (padMem c Q m) := by
  intro o ho k hk hlt
  simp only [padMem, Array.mem_push] at ho
  rcases ho with ho | rfl
  · exact h o ho k hk hlt
  · unfold padObj; split <;> rfl

theorem wFree_nla {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : wFree a m = .ok r) (hm : NLA m) : NLA r.1 ∧ r.1.depth = m.depth := by
  unfold wFree at h
  split at h
  · exact pgFreeModel_nla h hm
  · split at h
    · exact pgFreeModel_nla h hm
    · cases h

omit [NumB] in
theorem wAl_nla {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : wAl w a m = .ok r) (hm : NLA m) : NLA r.1 ∧ r.1.depth = m.depth := by
  cases w with
  | none => exact pgAlloc_nla h hm
  | some c => exact pgAlloc_nla (m := padMem c gapQ m) h (padMem_nla hm)

/-- The change of a world keeps `NLA`. -/
theorem wEnt_nla {g : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)}
    (hg : ∀ a m r, g a m = .ok r → NLA m → NLA r.1 ∧ r.1.depth = m.depth) {a : Array RuntimeValue}
    {m : MemoryState} {r : MemoryState × Array RuntimeValue} (h : wEnt w s g a m = .ok r) (hm : NLA m) :
    NLA r.1 ∧ r.1.depth = m.depth := by
  cases w with
  | none => exact hg a m r h hm
  | some c =>
    simp only [wEnt] at h
    split at h
    · simp only [gapAppN, gapApp] at h
      split at h
      · split at h
        · exact hg a (padMem c gapQ m) r h (padMem_nla hm)
        · cases h
      · cases h
    · exact hg a m r h hm

/-- The change of a world respects equality on the memories with `NLA`. -/
theorem wEnt_eqNLA {g g' : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)}
    (hg : ∀ a m, NLA m → g a m = g' a m) (a : Array RuntimeValue) {m : MemoryState} (hm : NLA m) :
    wEnt w s g a m = wEnt w s g' a m := by
  cases w with
  | none => exact hg a m hm
  | some c =>
    simp only [wEnt]
    split
    · simp only [gapAppN, gapApp, hg a _ (padMem_nla hm)]
    · exact hg a m hm

theorem rcGRw_nla {E c : CallOracle} (hE : OracleNLA E) (hc : OracleNLA c) :
    OracleNLA (rcGR (wAl w) wFree T fi E c) := by
  intro s a m r h hm
  unfold rcGR at h
  split at h
  · exact runFuncCFG_nla hc h hm
  split at h
  · exact runFuncCFG_nla hc h hm
  split at h
  · exact wFree_nla h hm
  split at h
  · exact wAl_nla h hm
  · exact hE _ _ _ _ h hm

theorem chainRw_nla {E : CallOracle} (hE : OracleNLA E) : ∀ k, OracleNLA (chainF (rcGR (wAl w) wFree T fi E) k)
  | 0 => fun _ _ _ _ h => by cases h
  | k + 1 => rcGRw_nla hE (chainRw_nla hE k)

theorem limRw_nla {E : CallOracle} (hE : OracleNLA E) : OracleNLA (limF (rcGR (wAl w) wFree T fi E)) := by
  intro s a m r h hm
  unfold limF at h
  split at h
  · exact chainRw_nla hE _ s a m r h hm
  · cases h

/-- **Every level of the knot of a world keeps the depth and `NLA`**, if the runtime does. -/
theorem knotBw_nla (hr : OracleNLA rt) : ∀ n, OracleNLA (knotB rt w T fi fns n)
  | 0 => limRw_nla fun _ _ _ _ h => by cases h
  | n + 1 => limRw_nla fun s a m r h hm => by
    unfold tabR at h
    split at h
    · exact wEnt_nla (fun _ _ _ h hm => runFuncCFG_nla (knotBw_nla hr n) h hm) h hm
    · exact hr _ _ _ _ h hm

/-! ## The guarded knot -/

/-- The knot of the world `w` with the runtime and the functions of the table on the memories with `NLA`. -/
noncomputable def knotN (rt : CallOracle) (w : W) (T : MTy → TypeAttr) (fi : Nat)
    (fns : List (ByteArray × Nat × MFunc)) (n : Nat) : CallOracle :=
  knotR (wAl w) wFree (guardOracle rt) (fun s g => guardExt (wEnt w s g)) T fi fns n

theorem chainRw_eqNLA {E E' : CallOracle} (h : EqNLA E E') (hE : OracleNLA E) :
    ∀ k, EqNLA (chainF (rcGR (wAl w) wFree T fi E) k) (chainF (rcGR (wAl w) wFree T fi E') k)
  | 0 => fun _ _ _ _ => rfl
  | k + 1 => fun s a m hm => by
    have ih := chainRw_eqNLA h hE k
    have hn := chainRw_nla (w := w) (T := T) (fi := fi) hE k
    show rcGR _ _ T fi E (chainF (rcGR (wAl w) wFree T fi E) k) s a m =
      rcGR _ _ T fi E' (chainF (rcGR (wAl w) wFree T fi E') k) s a m
    simp only [rcGR, runFuncCFG_eqNLA ih hn _ _ _ hm, h s a m hm]

theorem limRw_eqNLA {E E' : CallOracle} (h : EqNLA E E') (hE : OracleNLA E) :
    EqNLA (limF (rcGR (wAl w) wFree T fi E)) (limF (rcGR (wAl w) wFree T fi E')) := by
  intro s a m hm
  have hc := fun n => chainRw_eqNLA (w := w) (T := T) (fi := fi) h hE n s a m hm
  by_cases hex : ∃ n, chainF (rcGR (wAl w) wFree T fi E) n s a m ≠ .fail none
  · obtain ⟨n, hn⟩ := hex
    have hn' := hn
    rw [hc n] at hn'
    rw [limF_eq rcGR_mono hn, limF_eq rcGR_mono hn', hc n]
  · have hex' : ¬ ∃ n, chainF (rcGR (wAl w) wFree T fi E') n s a m ≠ .fail none :=
      fun ⟨n, hn⟩ => hex ⟨n, by rw [hc n]; exact hn⟩
    unfold limF
    rw [dite_eq_right hex, dite_eq_right hex']

/-- **The knot over guarded levels is the knot, on the memories with `NLA`.** -/
theorem knotB_guard (hr : OracleNLA rt) : ∀ n, EqNLA (knotB rt w T fi fns n) (knotN rt w T fi fns n)
  | 0 => fun _ _ _ _ => rfl
  | n + 1 => by
    have ih := knotB_guard hr n
    have hn := knotBw_nla (w := w) (T := T) (fi := fi) (fns := fns) hr n
    refine limRw_eqNLA (fun s a m hm => ?_) fun s a m r h hm => ?_
    · unfold tabR
      split
      · refine Eq.trans ?_ (guardExt_eq hm).symm
        exact wEnt_eqNLA (fun a m hm => runFuncCFG_eqNLA ih hn _ _ a hm) a hm
      · rw [guardOracle, guardExt_eq hm]
    · unfold tabR at h
      split at h
      · exact wEnt_nla (fun _ _ _ h hm => runFuncCFG_nla hn h hm) h hm
      · exact hr _ _ _ _ h hm

theorem knotN_ext (n : Nat) (hs1 : s ≠ sym "pg_inc") (hs2 : s ≠ sym "pg_dec") (hs3 : s ≠ sym "pg_free")
    (hs4 : s ≠ sym "pg_alloc") (a : Array RuntimeValue) (m : MemoryState) :
    knotN rt w T fi fns n s a m =
      extR (wAl w) wFree (guardOracle rt) (fun s g => guardExt (wEnt w s g)) T fi fns n s a m := by
  rw [knotN, knotR_fix]
  simp only [rcGR, ite_eq_right hs1, ite_eq_right hs2, ite_eq_right hs3, ite_eq_right hs4]

theorem knotN_zero_fn (hs1 : s ≠ sym "pg_inc") (hs2 : s ≠ sym "pg_dec") (hs3 : s ≠ sym "pg_free")
    (hs4 : s ≠ sym "pg_alloc") (a : Array RuntimeValue) (m : MemoryState) :
    knotN rt w T fi fns 0 s a m = .fail none := knotN_ext 0 hs1 hs2 hs3 hs4 a m

theorem knotN_succ_none {n : Nat} (hs1 : s ≠ sym "pg_inc") (hs2 : s ≠ sym "pg_dec") (hs3 : s ≠ sym "pg_free")
    (hs4 : s ≠ sym "pg_alloc") (hq : fns.find? (fun q => q.1 == s) = none)
    (a : Array RuntimeValue) (m : MemoryState) :
    knotN rt w T fi fns (n + 1) s a m = guardExt (rt s) a m := by
  refine (knotN_ext (n + 1) hs1 hs2 hs3 hs4 a m).trans ?_
  simp only [extR, tabR, hq]
  rfl

theorem knotN_succ_some {n : Nat} {q : ByteArray × Nat × MFunc} (hs1 : s ≠ sym "pg_inc") (hs2 : s ≠ sym "pg_dec")
    (hs3 : s ≠ sym "pg_free") (hs4 : s ≠ sym "pg_alloc") (hq : fns.find? (fun q => q.1 == s) = some q)
    (a : Array RuntimeValue) (m : MemoryState) : knotN rt w T fi fns (n + 1) s a m =
      guardExt (wEnt w s (runFuncCFG T (knotN rt w T fi fns n) q.2.1 q.2.2)) a m := by
  refine (knotN_ext (n + 1) hs1 hs2 hs3 hs4 a m).trans ?_
  simp only [extR, tabR, hq]
  rfl

theorem wEnt_other (hs5 : s ≠ sym "pg_apply_1")
    (g : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)) : wEnt w s g = g := by
  cases w with
  | none => rfl
  | some c => simp only [wEnt, ite_eq_right hs5]

/-- **At every symbol but the four of the counted runtime the guarded knot is the knot on the memories with
    `NLA`.** -/
theorem knotN_eq (hr : OracleNLA rt) (n : Nat) (hs1 : s ≠ sym "pg_inc") (hs2 : s ≠ sym "pg_dec")
    (hs3 : s ≠ sym "pg_free") (hs4 : s ≠ sym "pg_alloc") :
    knotN rt w T fi fns n s = guardOracle (knotB rt w T fi fns n) s := by
  funext a m
  by_cases hm : NLA m
  · rw [guardOracle, guardExt_eq hm, knotB_guard hr n s a m hm]
  · rw [guardOracle, guardExt_not hm]
    cases n with
    | zero => exact knotN_zero_fn hs1 hs2 hs3 hs4 a m
    | succ n =>
      cases hq : fns.find? (fun q => q.1 == s) with
      | none => rw [knotN_succ_none hs1 hs2 hs3 hs4 hq, guardExt_not hm]
      | some q => rw [knotN_succ_some hs1 hs2 hs3 hs4 hq, guardExt_not hm]

/-- The runtime symbols at every level of the guarded knot. -/
theorem knotN_rt [NumM] [NoArr] (ho : NumM.old = false) (hal : NumM.al) (hF : FreeBigOK (rt (sym "pg_free_big")))
    (hb : fns.find? (fun q => q.1 == sym "pg_free_big") = none) (n : Nat) :
    (∀ args m, knotN rt w T fi fns n (sym "pg_inc") args m =
      runFuncCFG T (knotN rt w T fi fns n) (fi + 4) incFnLit args m) ∧
    (∀ args m, knotN rt w T fi fns n (sym "pg_dec") args m =
      runFuncCFG T (knotN rt w T fi fns n) (fi + 6) decM args m) ∧
    FreeOK (knotN rt w T fi fns n) ∧
    (∀ args m, knotN rt w T fi fns n (sym "pg_alloc") args m = pgAlloc args (padO w m)) := by
  refine ⟨fun a m => ?_, fun a m => ?_, ⟨fun a m h => ?_, fun _ => ?_⟩, fun a m => ?_⟩
  · refine (knotR_fix n _ a m).trans ?_
    simp only [rcGR, ite_eq_right symdi.symm, ite_true]
    rfl
  · refine (knotR_fix n _ a m).trans ?_
    simp [rcGR, decM_new ho, knotN]
    rfl
  · refine (knotR_fix n _ a m).trans ?_
    simp only [rcGR, ite_eq_right symfd, ite_eq_right symfi, ite_true]
    exact wFree_eq hal h m
  · have h1 : sym "pg_free_big" ≠ sym "pg_inc" := sym_ne (by decide)
    have h2 : sym "pg_free_big" ≠ sym "pg_dec" := sym_ne (by decide)
    have h3 : sym "pg_free_big" ≠ sym "pg_free" := sym_ne (by decide)
    have h4 : sym "pg_free_big" ≠ sym "pg_alloc" := sym_ne (by decide)
    intro m e k he
    cases n with
    | zero => rw [knotN_zero_fn h1 h2 h3 h4]; exact .inl ⟨none, rfl⟩
    | succ n => rw [knotN_succ_none h1 h2 h3 h4 hb]; exact okOrFail_guard.mpr fun _ => hF m e k he
  · refine (knotR_fix n _ a m).trans ?_
    simp only [rcGR, ite_eq_right symad, ite_eq_right symai, ite_eq_right symaf, ite_true]
    exact wAl_eq a m

/-! ## The specifications at a guarded oracle -/

section
variable [NumM] [LiveB] {R : RtCtx} {Pg : IProg} {c c' : CallOracle}

omit [NumB] in
theorem CallSpecCB.guard {f : Name} {fl : List Bool} {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (h : CallSpecCB R Pg c f fl Bf Pre)
    (hc : ∀ a m, c' (sym (mangle (nameStr f))) a m = guardExt (c (sym (mangle (nameStr f)))) a m) :
    CallSpecCB R Pg c' f fl Bf Pre :=
  ⟨fun U G as Tx vs k m m₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => by
    rw [hc]; exact okOrFail_guard.mpr fun _ => h.spec U G as Tx vs k m m₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12⟩

omit [NumB] in
theorem _root_.PureVeir.Proof.RcMain.Free.CloSpecNC.guard {f : Name} {n : Nat} {Bf : List IVal → Nat}
    {Pre : List IVal → Prop} (h : CloSpecNC R Pg c f n Bf Pre)
    (hc : ∀ a m, c' (R.cloSym f) a m = guardExt (c (R.cloSym f)) a m) : CloSpecNC R Pg c' f n Bf Pre :=
  ⟨fun U G Ap as Tx vs k m m₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 => by
    rw [hc]
    exact okOrFail_guard.mpr fun _ => h.spec U G Ap as Tx vs k m m₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13⟩

omit [NumB] in
theorem _root_.PureVeir.Proof.RcMain.Free.ApplySpecC.guard {Bf : IVal → IVal → Nat} {Pre : IVal → IVal → Prop}
    (h : ApplySpecC R Pg c Bf Pre)
    (hc : ∀ a m, c' (sym "pg_apply_1") a m = guardExt (c (sym "pg_apply_1")) a m) : ApplySpecC R Pg c' Bf Pre :=
  ⟨fun U G x y Tx vc vx k m m₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => by
    rw [hc]; exact okOrFail_guard.mpr fun _ => h.spec U G x y Tx vc vx k m m₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11⟩

omit [NumB] in
/-- **A contract on the memories with `NLA` is the contract of the call rule at the guarded oracle.** -/
theorem _root_.PureVeir.Proof.Prim.PrimSpecN.guard {f : Name} {ps : List RTy} {ty : RTy}
    (h : PrimSpecN R Pg c f ps ty) : PrimSpecC R Pg (guardOracle c) f ps ty := by
  intro U G Tk D m m₀ vs args w h1 h2 h3 h4 h5 h6 h7 h8
  exact okOrFail_guard.mpr fun hm =>
    (h U G Tk D m m₀ vs args w hm h1 h2 h3 h4 h5 h6 h7 h8).mono fun _ hr => hr.2

omit [NumB] in
theorem _root_.PureVeir.Proof.RcMain.Free.PrimSpecC.guard {f : Name} {ps : List RTy} {ty : RTy}
    (h : PrimSpecC R Pg c f ps ty) : PrimSpecC R Pg (guardOracle c) f ps ty := by
  intro U G Tk D m m₀ vs args w h1 h2 h3 h4 h5 h6 h7 h8
  exact okOrFail_guard.mpr fun _ => h U G Tk D m m₀ vs args w h1 h2 h3 h4 h5 h6 h7 h8

omit [NumB] in
/-- The contract of a builtin reads the oracle at its symbol only. -/
theorem _root_.PureVeir.Proof.RcMain.Free.PrimSpecC.congr {f : Name} {ps : List RTy} {ty : RTy}
    (h : PrimSpecC R Pg c f ps ty) (hc : c' (sym (mangle (nameStr f))) = c (sym (mangle (nameStr f)))) :
    PrimSpecC R Pg c' f ps ty := by
  intro U G Tk D m m₀ vs args w h1 h2 h3 h4 h5 h6 h7 h8
  rw [hc]; exact h U G Tk D m m₀ vs args w h1 h2 h3 h4 h5 h6 h7 h8

end

/-! ## The rule for a whole program -/

variable [NumM] [LiveB]

/-- **The knot for a whole program with closures and borrowed parameters, on the memories with `NLA`**: the
    statement of `callSpecCB_knot_progS` with the contracts of the builtins `Bs` and the conclusion at
    `guardOracle (knotB …)`. New premises: the runtime keeps `NLA` (`hr`), and no builtin of `Bs` has a symbol
    of the counted runtime (`hBs`). -/
theorem callSpecCB_knot_progN (hr : OracleNLA rt) [NoArr] (ho : NumM.old = false) (hal : NumM.al)
    (hFB : FreeBigOK (rt (sym "pg_free_big"))) {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg}
    (fns : List (ByteArray × Nat × MFunc)) (gs Cs Bs : List Name)
    (ar : Name → Nat) (fl : Name → List Bool) (Bf : Name → List IVal → Nat)
    (Pre : Name → List IVal → Prop) (hN : N = false)
    (hnb : fns.find? (fun q => q.1 == sym "pg_free_big") = none)
    (hap : ∀ g ∈ gs, sym (mangle (nameStr g)) ≠ sym "pg_apply_1")
    (hK : ∀ g ∈ gs, KnotDeclB R Pg N fns gs ar fl Bf Pre (ProgAx R Pg Cs Bs ar Bf Pre) g)
    (hCs : ∀ g ∈ Cs, g ∈ gs) (hCfl : ∀ g ∈ Cs, fl g = List.replicate (ar g) true)
    (hBs : ∀ f ∈ Bs, sym (mangle (nameStr f)) ≠ sym "pg_inc" ∧ sym (mangle (nameStr f)) ≠ sym "pg_dec" ∧
      sym (mangle (nameStr f)) ≠ sym "pg_free" ∧ sym (mangle (nameStr f)) ≠ sym "pg_alloc")
    (hprim : ∀ n, ∀ f ∈ Bs, ∀ ps ty, PrimSig Pg f ps ty →
      PrimSpecC R Pg (guardOracle (knotB rt w T fi fns n)) f ps ty)
    (hfa : Cs ≠ [] → ∃ s F, fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit))
    (hclo : ∀ g ∈ Cs, ∃ s' Fw, fns.find? (fun q => q.1 == R.cloSym g) =
      some (s', Fw, cloLitN (mangle (nameStr g)) (ar g)))
    (hpos : ∀ g ∈ Cs, 0 < ar g) (hcs5 : ∀ g ∈ Cs, R.cloSym g ≠ sym "pg_apply_1")
    (hcs : ∀ g ∈ Cs, R.cloSym g ≠ sym "pg_inc" ∧ R.cloSym g ≠ sym "pg_dec" ∧
      R.cloSym g ≠ sym "pg_free" ∧ R.cloSym g ≠ sym "pg_alloc")
    (har : ∀ g ∈ Cs, R.arity g = ar g) (hbig : ∀ g ∈ Cs, ar g < 8190) :
    ∀ n, ∀ g ∈ gs, CallSpecCB R Pg (guardOracle (knotB rt w T fi fns n)) g (fl g) (Bf g) (Pre g) := by
  have hs1 : sym "pg_apply_1" ≠ sym "pg_inc" := sym_ne (by decide)
  have hs2 : sym "pg_apply_1" ≠ sym "pg_dec" := sym_ne (by decide)
  have hs3 : sym "pg_apply_1" ≠ sym "pg_free" := sym_ne (by decide)
  have hs4 : sym "pg_apply_1" ≠ sym "pg_alloc" := sym_ne (by decide)
  have hPar : ∀ g ∈ Cs, Pg.arity? g = some (ar g) := by
    intro g hg
    obtain ⟨fd, -, -, -, -, -, -, -, hd, -, -, -, -, -, -, -, -, -, -, -, -, har', -⟩ := hK g (hCs g hg)
    simp [IProg.arity?, hd, har']
  -- the application at level `n` from the levels below
  have hA : ∀ n, (∀ m < n, ∀ g ∈ gs, CallSpecCB R Pg (knotN rt w T fi fns m) g (fl g) (Bf g) (Pre g)) →
      ApplySpecC R Pg (knotN rt w T fi fns n) (PapBudget ar Bf) (PapPre Cs ar Pre) := by
    intro n hP
    by_cases hC0 : Cs = []
    · exact ApplySpecC.of_local fun vc vx ⟨g, hg, _⟩ => by rw [hC0] at hg; cases hg
    obtain ⟨s, F, hfa⟩ := hfa hC0
    cases n with
    | zero => exact applySpecC_of_fail fun a m => ⟨none, knotN_zero_fn hs1 hs2 hs3 hs4 a m⟩
    | succ n =>
      obtain ⟨hi, hde, hfr, hall⟩ := knotN_rt (T := T) (fi := fi) (w := w) ho hal hFB hnb n
      refine ApplySpecC.guard (applySpecC_prog hal hT8 hT hT16 hTp fi hi hde hfr hall (F := F)
        (call' := fun s => wEnt w s (runFuncCFG T (knotN rt w T fi fns n) F applyRCLit))
        (fun a m => rfl) har hPar hbig fun g hg => ?_) fun a m => knotN_succ_some hs1 hs2 hs3 hs4 hfa a m
      obtain ⟨h1, h2, h3, h4⟩ := hcs g hg
      cases n with
      | zero =>
        exact ⟨fun _ _ _ _ _ _ _ m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨none, knotN_zero_fn h1 h2 h3 h4 _ m⟩⟩
      | succ k =>
        haveI : BorB := ⟨[], [], []⟩
        obtain ⟨s', Fw, hfw⟩ := hclo g hg
        refine CloSpecNC.guard (cloSpecNC_of_callSpecC hTp (Fw := Fw) (hpos g hg)
          (call' := fun _ => runFuncCFG T (knotN rt w T fi fns k) Fw (cloLitN (mangle (nameStr g)) (ar g)))
          (fun a m => rfl) (CallSpecCB.toC ?_)) fun a m => ?_
        · rw [← hCfl g hg]; exact hP k (by omega) g (hCs g hg)
        · rw [knotN_succ_some h1 h2 h3 h4 hfw, wEnt_other (hcs5 g hg)]
  have key : ∀ n, ∀ g ∈ gs, CallSpecCB R Pg (knotN rt w T fi fns n) g (fl g) (Bf g) (Pre g) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero =>
        intro g hg
        obtain ⟨fd, fn, body, tys, ms, ms', fuel, Y, -, -, -, -, -, -, -, -, -, hn1, hn2, hn3, hn4, -, -⟩ :=
          hK g hg
        exact ⟨fun U G as Tx vs k m m₀ D _ _ _ _ _ _ _ _ _ _ _ _ => by
          rw [knotN_zero_fn hn1 hn2 hn3 hn4]; exact .inl ⟨none, rfl⟩⟩
      | succ n =>
        intro g hg
        obtain ⟨fd, fn, body, tys, ms, ms', fuel, Y, hd, hbody, htys, hobj, hrt, hself, hnd, hc, hf, hn1, hn2,
          hn3, hn4, har, hfl, hY, hF⟩ := hK g hg
        obtain ⟨hi, hde, hfr, hall⟩ := knotN_rt (T := T) (fi := fi) (w := w) ho hal hFB hnb n
        refine CallSpecCB.guard (callSpecCB_of_declJ (call := knotN rt w T fi fns n)
          (call' := fun _ => runFuncCFG T (knotN rt w T fi fns n) fuel fn) hT8 hT hT16 hTp fi hi hde hfr hall hd
          hbody htys hobj hrt hself hnd hc hN (fun a m => rfl) hfl hY
          (hF _ (ih n (Nat.lt_succ_self n)) ⟨hA n fun m hm => ih m (by omega), fun f hf ps ty hs => ?_⟩))
          fun a m => ?_
        · obtain ⟨h1, h2, h3, h4⟩ := hBs f hf
          exact (hprim n f hf ps ty hs).congr (knotN_eq hr n h1 h2 h3 h4)
        · rw [knotN_succ_some hn1 hn2 hn3 hn4 hf, wEnt_other (hap g hg)]
  intro n g hg
  obtain ⟨fd, fn, body, tys, ms, ms', fuel, Y, -, -, -, -, -, -, -, -, -, h1, h2, h3, h4, -, -⟩ := hK g hg
  exact ⟨by rw [← knotN_eq hr n h1 h2 h3 h4]; exact (key n g hg).spec⟩

/-- **A stub in the table meets the contract of the rule at every level**, in the world without a gap and without
    the test of `pg_free` (`NumB.k = none`): what `primSpecC_stub` needs is given by the knot, and the contract of
    the kernel is asked at the level where the stub calls it. -/
theorem primSpecC_stub_knot (hkB : NumB.k = none) {S : StubSig} {name k : String}
    {dom : Prim.StubArgs S.args → Prop} {f : Prim.StubArgs S.args → S.res.repr.α}
    {R : RtCtx} [NoKinds R] {Pg : IProg} {g : Name} (hS : S.okB = true) (hrc : S.rc = true) (hw : S.Widths R)
    (hT : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (h1 : sym (mangle (nameStr g)) ≠ sym "pg_inc") (h2 : sym (mangle (nameStr g)) ≠ sym "pg_dec")
    (h3 : sym (mangle (nameStr g)) ≠ sym "pg_free") (h4 : sym (mangle (nameStr g)) ≠ sym "pg_alloc")
    (h5 : sym (mangle (nameStr g)) ≠ sym "pg_apply_1") {s' : ByteArray} {F : Nat}
    (hq : fns.find? (fun q => q.1 == sym (mangle (nameStr g))) = some (s', F, S.fn name k))
    (hk : ∀ n, S.KernelSpec k dom f (guardOracle (knotB rt none T fi fns n)))
    (hsem : ∀ n vs w, callDecl Pg n g vs = .ok w → ∃ x : Prim.StubArgs S.args, vs = Prim.Args.vals _ x ∧
      dom (Prim.clampArgs S.args x) ∧ w = S.res.repr.val (f (Prim.clampArgs S.args x))) (n : Nat) :
    PrimSpecC R Pg (guardOracle (knotB rt none T fi fns n)) g ((S.args.map Prim.WTy.repr).map (·.rt))
      S.res.repr.rt := by
  cases n with
  | zero =>
    intro U G Tk D m m₀ vs args w _ _ _ _ _ _ _ _
    exact okOrFail_guard.mpr fun _ => .inl ⟨none, knotB_zero_fn h1 h2 h3 h4 _ m⟩
  | succ n =>
    refine PrimSpecN.guard (Prim.primSpecC_stub (call := knotB rt none T fi fns n) hS hrc hw hT (fun a m => ?_)
      (fun a m => ?_) (hk n) (fun a m => ⟨F, knotB_succ_fn h1 h2 h3 h4 h5 hq a m⟩) hsem)
    · refine (knotR_fix n _ a m).trans ?_
      simp only [rcGR, ite_eq_right symad, ite_eq_right symai, ite_eq_right symaf, ite_true]
      rfl
    · refine (knotR_fix n _ a m).trans ?_
      simp only [rcGR, ite_eq_right symfd, ite_eq_right symfi, ite_true]
      unfold wFree; rw [hkB]

end PureVeir.Proof.RcMain.Free.Bor
