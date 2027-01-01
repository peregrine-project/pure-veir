module

public import PureVeir.Proof.RcFrontR.Inv
public import PureVeir.Proof.RcRet.Mem
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The memory part of the invariant with tokens, for runs that return

The text of `RcFrontR/Mem.lean` with the budget `Bud` of references and bytes and with `OkOrFail` of `RcRet/Base.lean`: the
run returns. The heap, the views and the tokens are those of `RcFrontR`; they do not speak of runs.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet.Tok

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free

export PureVeir.Proof.RcMain.Free.Reu (CHeapX CHeap TokOK rankAny CntR Keep SubOK Keep.subOK total_sublist CClosed.after
  Held EntryOK SVal SVals SVals_iff eq_of_nodup_a RObj_keep RFields_keep cntRep_keep Keep.refl Keep.trans Keep.mono
  Keep.mono_T Keep.ext Keep.sub Keep.write
  BorB BorB.Y BorB.G0 BorB.T0 BorB.K0 Acc VarState rv_mem varState_letY varState_let TokVar TokRel listRel_rvA listRel_addrs
  VS VS.gl VS.papMem VS.setRegs VS.sub VS.congr VS.acc VS.subOK VS.heldY VS.ext VS.letY VS.let VS.mvV VS.dropO VS.keep)

attribute [local instance] rankAny

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} [NumM] [LiveB]

section
variable {K : List CEnt} {X : List Nat} {U G : List CEnt} {m : MemoryState} {Tk : List Nat}

/-- **`pg_dec` releases one reference and frees at zero**, beside the tokens. -/
theorem decCall_spec [NoArr] (ho : NumM.old = false) {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (hdec : RunsAt T call "pg_dec" decM)
    (hfree : FreeOK call) {a : Nat} (h : CHeapX K X U m G (a :: Tk)) (ha : a < 2 ^ 64) :
    OkOrFail (call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat a⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat a⟩)] ∧ r.1.depth = m.depth ∧
        ∃ G', G'.Sublist G ∧ CHeapX K X U r.1 G' Tk ∧ DFrame G m r.1) := by
  refine (RcRet.decCall_spec ho hT8 hT hT16 hTp hdec hfree h.toCHeapX ha).mono ?_
  rintro r ⟨hr, hd, G', hs, hch, hf⟩
  exact ⟨hr, hd, G', hs, h.ofFrame hf.base (fun e he => hs.subset he) hch, hf⟩

/-- **One emitted `pg_inc`**, beside the tokens. -/
theorem incCall_spec {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (hinc : RunsAt T call "pg_inc" incFnLit) {p : Nat} (h : CHeapX K X U m G Tk)
    (hcl : CClosed G Tk) (hp : p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws) (hb : total G Tk + 1 < 2 ^ 32)
    (hlt : p < 2 ^ 64) :
    ∃ m', call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat p⟩)] m =
        .ok (m', #[.addr (.val ⟨UInt64.ofNat p⟩)]) ∧ CHeapX K X U m' G (p :: Tk) ∧ DFrame G m m' ∧
        m'.depth = m.depth := by
  obtain ⟨m', hr, hch, hf, hd⟩ := RcRet.incCall_spec hT hinc h.toCHeapX hcl hp hb hlt
  exact ⟨m', hr, h.ofFrame hf.base (fun _ he => he) hch, hf, hd⟩
end

variable [LimB]

/-- **The memory part of the invariant**, as `RcFrontR`'s `CMem`, with a budget of references and bytes. -/
def CMem (U : List CEnt) (P : List CEnt → List CEnt → MemoryState → Prop) (Tk Bw : List Nat) (B : Bud)
    (m : MemoryState) : Prop :=
  ∃ m₀ D G K, CountViewD (U.map CEnt.a) D m₀ m ∧ HeapInv m₀ ∧ P K G m₀ ∧ CHeap K U m G Tk ∧ CClosed G Tk ∧
    Fits G Tk B m ∧ ∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws

section
variable {U : List CEnt} {P P' : List CEnt → List CEnt → MemoryState → Prop} {Tk Tk' Bw : List Nat} {B B' : Bud}
  {m : MemoryState}

theorem CMem.imp (h : CMem U P Tk Bw B m) (hP : ∀ K G m₀, P K G m₀ → P' K G m₀) : CMem U P' Tk Bw B m := by
  obtain ⟨m₀, D, G, K, h1, h2, h3, h4⟩ := h
  exact ⟨m₀, D, G, K, h1, h2, hP K G m₀ h3, h4⟩

theorem CMem.setBw (h : CMem U P Tk Bw B m) {Bw' : List Nat} (hB : ∀ p ∈ Bw', p ∈ Tk) : CMem U P Tk Bw' B m := by
  obtain ⟨m₀, D, G, K, h1, h2, h3, h4, h5, h6, -⟩ := h
  exact ⟨m₀, D, G, K, h1, h2, h3, h4, h5, h6, fun p hp => .inr (List.mem_append_left _ (hB p hp))⟩

/-- **One `pg_inc` under the memory invariant.** -/
theorem CMem.inc {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (hinc : RunsAt T call "pg_inc" incFnLit) {p : Nat}
    (h : CMem U P Tk Bw (B + 1) m) (hp : p ∈ Tk ∨ p ∈ Bw) (hlt : p < 2 ^ 64) :
    ∃ m', call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat p⟩)] m =
      .ok (m', #[.addr (.val ⟨UInt64.ofNat p⟩)]) ∧ CMem U P (p :: Tk) Bw B m' := by
  obtain ⟨m₀, D, G, K, hv, hinv, hP, hch, hcl, hb, hBw⟩ := h
  have hpr : p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws := by
    rcases hp with hp | hp
    · exact .inr (List.mem_append_left _ hp)
    · exact hBw p hp
  obtain ⟨m', hrun, hch', hfr, hdp⟩ := incCall_spec hT hinc hch hcl hpr
    (by have := hb.1; simp only [Bud.add_r, Bud.ofNat_r] at this; omega) hlt
  obtain ⟨D', hv'⟩ := hfr.base.view hv hch.sub
  refine ⟨m', hrun, m₀, D', G, K, hv', hinv, hP, hch', fun q hq => ?_, ?_, fun q hq => ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · rcases hpr with h1 | h1
        · exact .inl h1
        · exact hcl q h1
      · exact hcl q (List.mem_append_left _ hq)
    · exact hcl q (List.mem_append_right _ hq)
  · exact hb.of hfr (hdp ▸ hb.arena.depth) (by simp only [total, List.length_cons, Bud.add_r, Bud.ofNat_r]; omega)
      (Nat.le_refl _)
  · rcases hBw q hq with h1 | h1
    · exact .inl h1
    · rcases List.mem_append.mp h1 with h1 | h1
      · exact .inr (List.mem_append_left _ (List.mem_cons_of_mem _ h1))
      · exact .inr (List.mem_append_right _ h1)

/-- **One `pg_dec` under the memory invariant.** `P` has to pass to the objects that are left. -/
theorem CMem.dec {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) [NoArr] (ho : NumM.old = false) (hdec : RunsAt T call "pg_dec" decM)
    (hfree : FreeOK call) {p : Nat} (hPs : ∀ K G G' m₀, SubOK Tk G G' → P K G m₀ → P K G' m₀)
    (h : CMem U P (p :: Tk) Bw B m) (hlt : p < 2 ^ 64) :
    OkOrFail (call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat p⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ CMem U P Tk [] (B + 1) r.1) := by
  obtain ⟨m₀, D, G, K, hv, hinv, hP, hch, hcl, hb, -⟩ := h
  refine (decCall_spec ho hT8 hT hT16 hTp hdec hfree hch hlt).mono ?_
  rintro r ⟨hr, hdp, G', hsub, hch', hfr⟩
  obtain ⟨D', hv'⟩ := hfr.base.view hv hch.sub
  have hcl' := CClosed.after hcl hsub hch' hch.sub
  refine ⟨hr, m₀, D', G', K, hv', hinv, hPs K G G' m₀ ⟨fun e he => hsub.subset he, hch.nodup,
    fun e he => (hch.obj e he).even, hcl'⟩ hP, hch', hcl', ?_, fun q hq => by cases hq⟩
  have := total_sublist hsub Tk
  exact hb.of hfr (hdp ▸ hb.arena.depth)
    (by simp only [total, List.length_cons, Bud.add_r, Bud.ofNat_r] at this ⊢; omega) (Nat.le_refl _)

theorem CMem.budget (h : CMem U P Tk Bw B m) (hB : B' ≤ B) : CMem U P Tk Bw B' m := by
  obtain ⟨m₀, D, G, K, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨m₀, D, G, K, h1, h2, h3, h4, h5, h6.budget hB, h7⟩

theorem CMem.perm (h : CMem U P Tk Bw B m) (hp : Tk.Perm Tk') : CMem U P Tk' Bw B m := by
  obtain ⟨m₀, D, G, K, hv, hinv, hP, hch, hcl, hb, hBw⟩ := h
  have hmem : ∀ p, p ∈ Tk' ++ G.flatMap CEnt.ws → p ∈ Tk ++ G.flatMap CEnt.ws := fun p hq => by
    rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_append_left _ (hp.mem_iff.mpr hq)
    · exact List.mem_append_right _ hq
  refine ⟨m₀, D, G, K, hv, hinv, hP, hch.perm hp, fun p hq => hcl p (hmem p hq), ?_, fun p hq => ?_⟩
  · exact hb.same (by simp only [total, hp.length_eq]; omega) (Nat.le_refl _)
  · rcases hBw p hq with h1 | h1
    · exact .inl h1
    · rcases List.mem_append.mp h1 with h1 | h1
      · exact .inr (List.mem_append_left _ (hp.mem_iff.mp h1))
      · exact .inr (List.mem_append_right _ h1)
end

/-- The post-condition of code with λpure result `w` (`RcFrontR`'s `CntPost`). -/
def CntPost (R : RtCtx) (K₀ G₀ : List CEnt) (T₀ : List Nat) (M : MemoryState) (U : List CEnt) (Tx : List Nat)
    (Bk : Bud) (w : IVal) : RuntimeValue → MemoryState → Prop :=
  fun rv m => ∃ p, rv = .addr (.val ⟨UInt64.ofNat p⟩) ∧ p < 2 ^ 64 ∧
    CMem U (fun K G m₀ => Rv R m₀ .obj w rv ∧ Keep G₀ T₀ M G m₀ ∧ K = K₀) (p :: Tx) [] Bk m

theorem CntPost.budget {R : RtCtx} {K₀ G₀ : List CEnt} {T₀ : List Nat} {M : MemoryState} {U : List CEnt}
    {Tx : List Nat} {B B' : Bud} {w : IVal} {rv : RuntimeValue} {m : MemoryState}
    (h : CntPost R K₀ G₀ T₀ M U Tx B w rv m) (hB : B' ≤ B) : CntPost R K₀ G₀ T₀ M U Tx B' w rv m := by
  obtain ⟨p, h1, h2, h3⟩ := h
  exact ⟨p, h1, h2, h3.budget hB⟩

/-- The post-condition with the universe of counted objects existential. -/
def CntPostE (R : RtCtx) (K₀ G₀ : List CEnt) (T₀ : List Nat) (M : MemoryState) (Tx : List Nat) (Bk : Bud)
    (w : IVal) : RuntimeValue → MemoryState → Prop :=
  fun rv m => ∃ U, CntPost R K₀ G₀ T₀ M U Tx Bk w rv m

/-! ## The specifications of callees -/

/-- The result `r` of a call with λpure result `w` (`RcFrontR`'s `RetOK`); the budget `k` is left. -/
def RetOK (R : RtCtx) (K G : List CEnt) (Tx : List Nat) (m₀ : MemoryState) (k : Bud) (w : IVal)
    (r : MemoryState × Array RuntimeValue) : Prop :=
  ∃ p, r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
    ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
      CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ Keep G Tx m₀ G' m₀' ∧ RObj R m₀' w p ∧
      CHeap K U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ Fits G' (p :: Tx) k r.1

/-- **The specification of the callee `f` with the parameter flags `fl`** (`true`: owned): each borrowed
    argument is held by the caller; the call returns. -/
structure CallSpecCB (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (fl : List Bool)
    (Bf : List IVal → Bud) (Pre : List IVal → Prop) : Prop where
  spec : ∀ (K U G : List CEnt) (as Tx : List Nat) (vs : List IVal) (k : Bud) (m m₀ : MemoryState)
      (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ → vs.length = as.length →
    as.length = fl.length →
    (∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j]) →
    (∀ a ∈ as, a < 2 ^ 64) → (∀ a ∈ selF fl as, Held G Tx a) →
    CHeap K U m G (selT fl as ++ Tx) → CClosed G (selT fl as ++ Tx) →
    Fits G (selT fl as ++ Tx) (Bf vs + k) m → Pre vs →
    OkOrFail (call (sym (mangle (nameStr f)))
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ IVal.FirstClass w ∧ RetOK R K G Tx m₀ k w r

theorem RetOK.budget {R : RtCtx} {K G : List CEnt} {Tx : List Nat} {m₀ : MemoryState} {k k' : Bud} {w : IVal}
    {r : MemoryState × Array RuntimeValue} (h : RetOK R K G Tx m₀ k w r) (hk : k' ≤ k) :
    RetOK R K G Tx m₀ k' w r := by
  obtain ⟨p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'⟩ := h
  exact ⟨p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'.budget hk⟩

end PureVeir.Proof.RcRet.Tok
