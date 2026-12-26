module

public import PureVeir.Proof.RcMain.GateP
public import PureVeir.Proof.RcBorrow.RunN
public import PureVeir.Compiler.AllocInline
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all Lean.Compiler.LCNF.Basic
import all Init.Prelude
import all Init.Core
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Basic
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.ByteArray.Basic
import all Init.Data.Array.Basic

/-!
# The module of `compileProgRCB`

The emitter-link link (`emit_link`) for the emitter with borrowed parameters and the inline fast path of
`pg_dec`.

* `incFn_eq`, `decFnN_eq`: the emitted `pg_inc` and `pg_dec` are the literals of the knot `knotRCN`.
* `rcCheckBB e root ds projB`: the gate: `rcCheckB`, the ownership check `ownProgB` with the inferred
  signature, and that no function has the name `pg_free_big`.
* `emitRCB0`: `compileProgRCB` on the declarations that `root` reaches, after `subD e`.
* `emit_linkB`: if the gate holds and `emitRCB0` succeeds with the module `C`, then the emitter
  accepts every declaration (`compBB`), and the function of `C` at each symbol of the knot's table is
  `inlineDec` of the table's function; `C` has the two literals.
-/

@[expose] public section

namespace PureVeir.Proof.RcBlink

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof.RcMain
open PureVeir.Proof.RcMain.Live.Bor PureVeir.Proof.Ren

/-! ## The literals -/

theorem incFn_eq (P : IProg) : incFn P = .ok incFnLit := by kernel_refl
theorem decFnN_eq (P : IProg) : decFnN P = .ok decFnNLit := by kernel_refl

theorem inlineDec_name (f : MFunc) : (inlineDec f).name = f.name := by
  unfold inlineDec; split <;> rfl

/-! ## The gate and the emitter -/

/-- The borrow signature that the emitter infers. -/
def sigB (root : Name) (projB : Bool) (ds : List (Decl .impure)) : RCB.Sig :=
  RCB.inferBorrow (progC ds) [root] projB

/-- **The computed check of a program for the emitter with borrowed parameters.** -/
def rcCheckBB (e : FVarId) (root : Name) (ds : List (Decl .impure)) (projB : Bool) : Bool :=
  let R := reachD root ds
  rcCheckB e root ds &&
  ownProgB (dsOf e R ds) (sigB root projB (dsOf e R ds)) projB (csOf R ds) (bsOf R ds) &&
  (namesC (dsOf e R ds) (csOf R ds) (bsOf R ds)).all (fun s => s != "pg_free_big")

/-- **The emitter of the gate**: `compileProgRCB` on the reached declarations after `subD e`. -/
def emitRCB0 (e : FVarId) (root : Name) (ds : List (Decl .impure)) (projB : Bool) :
    Except CompileError Compiled :=
  compileProgRCB (progC (dsOf e (reachD root ds) ds)) [root] projB

/-! ## The declarations after the pass -/

variable {e : FVarId} {root : Name} {ds : List (Decl .impure)} {R : List Name} {S : RCB.Sig}
  {projB : Bool}

/-- The program the emitter sees. -/
abbrev progEB (e : FVarId) (R : List Name) (ds : List (Decl .impure)) (S : RCB.Sig) (projB : Bool) :
    IProg := RCB.rcProgB (progC (dsOf e R ds)) S true projB

/-- The body of a declaration after the pass with borrowed parameters. -/
structure AtB (e : FVarId) (ds : List (Decl .impure)) (R : List Name) (S : RCB.Sig) (projB : Bool)
    (d₀ : Decl .impure) (b₀ b' : Code .impure) : Prop where
  value : (RCB.rcDeclB (progC (dsOf e R ds)) S (subD e d₀) true projB).value = .code b'
  self : hasSelfTail (RCB.rcDeclB (progC (dsOf e R ds)) S (subD e d₀) true projB).name b' = false
  eff : effC b' = effC b₀
  dist : distC b' = true

theorem progEB_decl (f : Name) : (progEB e R ds S projB).decl? f =
    ((progC (dsOf e R ds)).decl? f).map (RCB.rcDeclB (progC (dsOf e R ds)) S · true projB) := rfl

theorem progEB_some {f : Name} {d : Decl .impure} (h : (progEB e R ds S projB).decl? f = some d) :
    ∃ d₀, (progC (keep R ds)).decl? f = some d₀ ∧
      d = RCB.rcDeclB (progC (dsOf e R ds)) S (subD e d₀) true projB := by
  rw [progEB_decl, dsOf_decl] at h
  cases hd : (progC (keep R ds)).decl? f with
  | none => rw [hd] at h; cases h
  | some d₀ => rw [hd] at h; cases h; exact ⟨d₀, rfl, rfl⟩

theorem atB (G : Gate e root ds R)
    (hown : ownProgB (dsOf e R ds) S projB (csOf R ds) (bsOf R ds) = true) {f : Name}
    {d₀ : Decl .impure} (hd : (progC (keep R ds)).decl? f = some d₀) :
    ∃ b₀ b₁ b', At e ds R f d₀ b₀ b₁ ∧ AtB e ds R S projB d₀ b₀ b' := by
  obtain ⟨b₀, b₁, A⟩ := G.at hd
  simp only [ownProgB, Bool.and_eq_true, List.all_eq_true] at hown
  have h2 := hown.1 _ A.mem
  rw [A.name, A.decl] at h2
  have hv : (subD e d₀).value = .code (subB e b₀) := by unfold subD; rw [A.value₀]
  have hD := G.dist _ A.mem₀
  simp only [distD, A.value₀] at hD
  simp only [ownDeclB, hv] at h2
  split at h2
  · rename_i b b' hb hb'
    cases hb
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
    obtain ⟨⟨⟨-, hs⟩, -⟩, -⟩ := h2
    have he : RC.eraseRC b' = RC.eraseRC (subB e b₀) := by
      have := congrArg Decl.value (RCBorrowPass.eraseDecl_rcDeclB (progC (dsOf e R ds)) S (subD e d₀)
        true projB)
      simp only [RCPass.eraseDecl, hb', hv, DeclValue.code.injEq] at this
      exact this
    refine ⟨b₀, b₁, b', A, hb', by rw [(rcDeclB_params _ _ _).2.2]; exact hs, ?_, ?_⟩
    · rw [← effC_eraseRC, he, effC_eraseRC, effC_subB]
    · rw [← distC_eraseRC, he, distC_eraseRC, distC_subB, hD]
  · cases h2

/-- **The emitted program meets the hypothesis of the worklist.** -/
theorem progE_B (G : Gate e root ds R)
    (hown : ownProgB (dsOf e R ds) S projB (csOf R ds) (bsOf R ds) = true) :
    ProgE (· ∈ R) (progEB e R ds S projB) where
  code f d hf hd := by
    obtain ⟨d₀, hd₀, rfl⟩ := progEB_some hd
    obtain ⟨b₀, b₁, b', A, B⟩ := atB G hown hd₀
    refine ⟨b', B.value, B.self, B.dist, fun g hg => ?_⟩
    rw [B.eff] at hg
    exact G.closed f hf g (by rw [refsN_keep hf hd₀]; exact (mem_refsD A.value₀).2 hg)

/-! ## The run of `compileProgRCB` -/

/-- What a successful run of `compileProgRCB` gives; `cs` are the names whose companions the module has. -/
theorem compileProgRCB_run {P : IProg} {roots : List Name} {Q : Name → Prop} {C : Compiled}
    (hP : ProgE Q (RCB.rcProgB P (RCB.inferBorrow P roots projB) true projB)) (hS : ∀ r ∈ roots, Q r)
    (hn : roots.Nodup) (h : compileProgRCB P roots projB = .ok C) :
    ∃ (ap : MFunc) (fs : List MFunc) (cs : List Name), ap.name = "pg_apply_1" ∧
      RunC (RCB.rcProgB P (RCB.inferBorrow P roots projB) true projB) roots Q ap fs cs ∧
      C.module.funcs = ((fs.map fun f => if f.name == "pg_apply_1" then applyRCLit else f) ++
        [incFnLit, decFnNLit, freeExtern, freeBigExtern]).map inlineDec ∧
      C.clos.map (·.1) = cs.map fun g => mangle (nameStr g) ++ "._clo" := by
  unfold compileProgRCB at h
  obtain ⟨C0, h0, h⟩ := ex_bind_ok h
  rw [applyFnRC_eq, incFn_eq, decFnN_eq] at h
  cases h
  obtain ⟨ap, cs, hap, hr, hcl⟩ := compileProg_runC hP hS hn h0
  obtain ⟨ap', h1, h2⟩ := okName_sound (applyFn_name (RCB.rcProgB P (RCB.inferBorrow P roots projB) true projB))
  rw [hap] at h1; cases h1
  exact ⟨ap, C0.module.funcs, cs, h2, hr, rfl, hcl⟩

end PureVeir.Proof.RcBlink
