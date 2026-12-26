module

public import PureVeir.Proof.RcRlink.KnotR
public import PureVeir.Proof.RcRlink.FwdB
public import PureVeir.Proof.StartMem
import all PureVeir.Compiler.RC

/-!
# One theorem for the emitter with reset and reuse

`rcFrontR_interp` is `rcFrontB_interp` for `compileProgRCBR` (reset and reuse, for the kinds `br`, `brn`
and `brd`): from one computed check `rcCheckR` of the λpure program and of the counted program `X`, one
successful run of the emitter, and the computed checks of its output and of the parsed module, **VeIR's
interpreter returns the box of the λpure number and every heap object that the run allocated is freed,
or the model fails at every fuel and level**.

The run of the counted program is no hypothesis: it follows from a run of the source by the evaluator
with sizes, which also gives the bound of the references.
-/

@[expose] public section

namespace PureVeir.Proof.RcRlink

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Live.Bor PureVeir.Proof.RcMain.Live.Reu
open PureVeir.Proof.Ren PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink

/-- The source of the passes: the reached declarations after `subD e`. -/
abbrev srcD (e : FVarId) (root : Name) (ds : List (Decl .impure)) : List (Decl .impure) :=
  dsOf e (reachD root ds) ds

/-- The check of the λpure program: the reached names are closed, `subD e` applies, and the builtins are
    those of the fragment. -/
def srcB (e : FVarId) (root : Name) (ds : List (Decl .impure)) : Bool :=
  let R := reachD root ds
  closedB root R ds && (keep R ds).all (okD e) && (bsOf R ds).all (fun f => decide (f ∈ natPrimsC)) &&
  decide (root ∈ (dsOf e R ds).map (·.name))

/-- **The one gate**: the λpure program `ds`, the counted program `X`, and that `X` follows `ds`. -/
def rcCheckR (fuel : Nat) (e : FVarId) (root : Name) (ds : List (Decl .impure)) (X : Cnt) : Bool :=
  srcB e root ds && cntGate root X && fwdB fuel (srcD e root ds) X.dr X.ss

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {e : FVarId}
  {root : Name} {ds : List (Decl .impure)} {K : Kd} {X : Cnt} {fc : Nat}

/-- The facts of `srcB`. -/
theorem srcB_sound (h : srcB e root ds = true) :
    root ∈ reachD root ds ∧ (keep (reachD root ds) ds).all (okD e) = true ∧
    (∀ f, f ∈ reachD root ds → (progC ds).decl? f = none → f ∈ natPrimsC) ∧
    root ∈ (srcD e root ds).map (·.name) ∧
    ∀ f d b, f ∈ reachD root ds → (progC ds).decl? f = some d → d.value = .code b →
      CodeIn (· ∈ reachD root ds) b := by
  simp only [srcB, closedB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨by simpa using h1, List.all_eq_true.2 h3,
    fun f hf hn => h4 f (List.mem_filter.2 ⟨hf, by rw [hn]; rfl⟩), h5, fun f d b hf hd hv g hg => ?_⟩
  have := h2 f hf g (by unfold refsN; rw [hd]; exact (mem_refsD hv).2 hg)
  simpa using this

/-- A run of the program with all builtins is a run of the source of the passes. -/
theorem callDecl_srcD (h : srcB e root ds = true) {n k : Nat}
    (hr : callDecl (progFull ds) n root [] = .ok (.num k)) :
    callDecl (progC (srcD e root ds)) (2 * n) root [] = .ok (.num k) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := srcB_sound h
  exact callDecl_subD h2 (callDecl_agree (S := (· ∈ reachD root ds))
    (agree_progC (fun f hf => (keep_decl hf).symm) h5 h3) h1 hr)

/-- The run of the front (`evalDecl` with the builtins of the never-freeing route) is the run that
    `rcFrontR_interp` asks for. -/
theorem callDecl_of_evalR (h : srcB e root ds = true) {n k : Nat}
    (hr : evalDecl (IProg.ofDeclsP ds) n root = .ok (.num k)) :
    callDecl (progFull ds) (n + 1) root [] = .ok (.num k) := by
  obtain ⟨h1, -, h3, -, h5⟩ := srcB_sound h
  have hA : Agree (· ∈ reachD root ds) (progFull ds) (progC ds) := agree_progC (fun _ _ => rfl) h5 h3
  have hp : ∀ f, f ∈ reachD root ds → (progC ds).decl? f = none →
      (IProg.ofDeclsP ds).prim? f = (progFull ds).prim? f := fun f hf hn => by
    simp only [IProg.ofDeclsP, primsP, natPrimsC_spec f (h3 f hf hn), ite_true, progFull]
  refine callDecl_agree (S := (· ∈ reachD root ds)) (P := IProg.ofDeclsP ds) (Q := progFull ds)
    { decl := fun _ _ => rfl, prim := hp, closed := hA.closed,
      res := fun f hf hn ar g hg vs w hw =>
        hA.res f hf hn ar g (by rw [← hp f hf hn]; exact hg) vs w hw } h1
    (RcFront.callDecl_of_evalDecl hr)

/-- **The counted program returns the number of the source.** -/
theorem counted_run (h : rcCheckR fc e root ds X = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) {n₁ : Nat} {r : IVal × Nat}
    (hsz : callDeclS (progC (srcD e root ds)) n₁ root [] = .ok r) :
    (∃ m, callDecl (progR X.dr X.ss) m root [] = .ok (.num k)) ∧
      costF (progR X.dr X.ss) root [] ≤ r.2 := by
  simp only [rcCheckR, Bool.and_eq_true] at h
  obtain ⟨⟨h1, -⟩, h3⟩ := h
  obtain ⟨v, b⟩ := r
  obtain rfl := callDecl_det (callDeclS_sound hsz) (callDecl_srcD h1 hrun)
  exact ret_of_source (fwdB_sound h3) (srcB_sound h1).2.2.2.1 hsz

/-- One level: a run of the knot fails, or it is the interpreter's run, returns the number and frees
    its memory. -/
theorem rcFrontR_level (hT : TOK T) (hM : RcHandlers M) (hX : cntOf e root ds K = X)
    (h : rcCheckR fc e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hO : rcOutR root X = true) (hP : rcParsedR M T root X C = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) {n₁ : Nat} {r : IVal × Nat}
    (hsz : callDeclS (progC (srcD e root ds)) n₁ root [] = .ok r) (hcost : r.2 < 2 ^ 32)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) (fi fuel n : Nat) :
    OkOrFail (@knotRCN (ovfOf M) T fi (fueled (fuel + 4) (tableIR root X)) n (sym (mangle (nameStr root))) #[] m)
      fun r => interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed k m r := by
  obtain ⟨⟨m₁, h1⟩, h2⟩ := counted_run h hrun hsz
  simp only [rcCheckR, Bool.and_eq_true] at h
  exact knotR_level hT hM hX h.1.2 hC hO hP h1 (Nat.lt_of_le_of_lt h2 hcost) hinv hgl hnla fi fuel n

/-- **The program theorem of the emitter with reset and reuse.** `ds` is a λpure program, `root` its main
    function, `X` the counted program of the passes, `C` the emitter's output, `M` the parsed module. If
    the checks hold and `root` returns the number `k` in λpure (with the full table of builtins), then
    VeIR's run of `root` returns the box of `k` and every heap object that it allocated is freed, or the
    model fails at every fuel and level. The model `@knotRCN (ovfOf M)` fails also where the module's
    `lean_nat_overflow_mul` does not return the box of a product below `2^63` with only dead new objects.

    `hsz`: the evaluator with sizes returns too: each object has the size that the alternative taken for
    it states. `hcost`: its budget is below `2^32` (the counters are 32-bit words). -/
theorem rcFrontR_interp (hT : TOK T) (hM : RcHandlers M) (hX : cntOf e root ds K = X)
    (h : rcCheckR fc e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hO : rcOutR root X = true) (hP : rcParsedR M T root X C = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) {n₁ : Nat} {r : IVal × Nat}
    (hsz : callDeclS (progC (srcD e root ds)) n₁ root [] = .ok r) (hcost : r.2 < 2 ^ 32)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed k m r) ∨
    ∀ fi fuel n, ∃ op, @knotRCN (ovfOf M) T fi (fueled (fuel + 4) (tableIR root X)) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  by_cases hex : ∃ fi fuel n r, @knotRCN (ovfOf M) T fi (fueled (fuel + 4) (tableIR root X)) n
      (sym (mangle (nameStr root))) #[] m = .ok r
  · obtain ⟨fi, fuel, n, r, hr⟩ := hex
    rcases rcFrontR_level hT hM hX h hC hO hP hrun hsz hcost hinv hgl hnla fi fuel n with
      ⟨op, hf⟩ | ⟨a, ha, hq⟩
    · rw [hr] at hf; cases hf
    · exact .inl ⟨a, hq⟩
  · refine .inr fun fi fuel n => ?_
    rcases rcFrontR_level hT hM hX h hC hO hP hrun hsz hcost hinv hgl hnla fi fuel n with hf | ⟨a, ha, -⟩
    · exact hf
    · exact absurd ⟨fi, fuel, n, a, ha⟩ hex

/-- **`rcFrontR_interp` from VeIR's start memory**, with the run in the form that a front gives. -/
theorem rcFrontR_start (hT : TOK T) (hM : RcHandlers M) (hX : cntOf e root ds K = X)
    (h : rcCheckR fc e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hO : rcOutR root X = true) (hP : rcParsedR M T root X C = true) {n₀ k : Nat}
    (hrun : evalDecl (IProg.ofDeclsP ds) n₀ root = .ok (.num k)) {n₁ : Nat} {r : IVal × Nat}
    (hsz : callDeclS (progC (srcD e root ds)) n₁ root [] = .ok r) (hcost : r.2 < 2 ^ 32)
    (l : Nat) (hb : (MemoryState.ofModule M l).nextBase < 2 ^ 64) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M l) = .ok r ∧
      RunFreed k (MemoryState.ofModule M l) r) ∨
    ∀ fi fuel n, ∃ op, @knotRCN (ovfOf M) T fi (fueled (fuel + 4) (tableIR root X)) n
      (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M l) = .fail op := by
  have h1 := h
  simp only [rcCheckR, Bool.and_eq_true] at h1
  exact rcFrontR_interp hT hM hX h hC hO hP (callDecl_of_evalR h1.1.1 hrun) hsz hcost
    (ofModule_ok M l hb).1 (ofModule_ok M l hb).2 (nla_ofModule M l)

end PureVeir.Proof.RcRlink
