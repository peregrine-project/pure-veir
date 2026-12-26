import PureVeir
import PureVeirTest.RCMapEx

/-!
# The knot for a whole program: an instance

`callSpecC_knot_prog` on the program `PM` of `RCMapEx` (`map`, `k1`, `main`, `k2`, `main2`): the
group is the whole program, the declarations whose closures it builds are `k1` and `k2`, the
knot holds the five compiled declarations, the companions `cloLitN` of `k1` (one word) and `k2`
(two words) and the emitted `pg_apply_1`. `callSpecC_knot_PM`: every declaration satisfies its
specification at every level of the knot. The hypotheses are the compilations (checked by
`#guard` in `RCMapEx` and below for the empty module state) and the knot's entries; the
derivations of the bodies are those of `RCMapEx`, used once, under the program's `ApplySpecC`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeirTest.RCKnotAdd PureVeirTest.RCJoinEx PureVeirTest.RCMapEx

namespace PureVeirTest.RCProgKnotEx

/-- The closures of the program: `pap k1 []` and `pap k2 [u]`. -/
def PC (v : IVal) : Prop := v = .pap k1N [] ∨ ∃ u, v = .pap k2N [u]

/-- The group: the whole program. -/
def gsP : List Name := [mapN, k1N, mainN, k2N, main2N]

/-- The declarations whose closures the program builds. -/
def CsP : List Name := [k1N, k2N]

/-- The arities of the program. -/
def arP (g : Name) : Nat := (PgM.arity? g).getD 0

/-- The budgets: `map` at closure budget `A + 1`, `main` and `main2` with it, `k1`, `k2` at `A`. -/
def BfP (A : Nat) (g : Name) : List IVal → Nat :=
  if g = mapN then BfM (A + 1) else if g = mainN then BfMain (A + 1)
  else if g = main2N then BfMain2 (A + 1) else fun _ => A

/-- The preconditions: `map` on the program's closures and a list, `main` on a list, `main2` on a
    value and a list, `k1` and `k2` on anything. -/
def PreP (g : Name) : List IVal → Prop :=
  if g = mapN then PreM PC
  else if g = mainN then fun vs => ∃ xs, vs = [xs] ∧ IsList xs
  else if g = main2N then fun vs => ∃ y xs, vs = [y, xs] ∧ IVal.FirstClass y ∧ IsList xs
  else fun _ => True

theorem k1_ne : (k1N = mapN) = False ∧ (k1N = mainN) = False ∧ (k1N = main2N) = False := by
  refine ⟨eq_false ?_, eq_false ?_, eq_false ?_⟩ <;> decide
theorem k2_ne : (k2N = mapN) = False ∧ (k2N = mainN) = False ∧ (k2N = main2N) = False := by
  refine ⟨eq_false ?_, eq_false ?_, eq_false ?_⟩ <;> decide
theorem main_ne : (mainN = mapN) = False := eq_false (by decide)
theorem main2_ne : (main2N = mapN) = False ∧ (main2N = mainN) = False :=
  ⟨eq_false (by decide), eq_false (by decide)⟩

theorem bf_map (A : Nat) : BfP A mapN = BfM (A + 1) := by simp [BfP]
theorem bf_main (A : Nat) : BfP A mainN = BfMain (A + 1) := by simp [BfP, main_ne]
theorem bf_main2 (A : Nat) : BfP A main2N = BfMain2 (A + 1) := by simp [BfP, main2_ne]
theorem bf_k1 (A : Nat) : BfP A k1N = fun _ => A := by simp [BfP, k1_ne]
theorem bf_k2 (A : Nat) : BfP A k2N = fun _ => A := by simp [BfP, k2_ne]
theorem pre_map : PreP mapN = PreM PC := by simp [PreP]
theorem pre_main : PreP mainN = fun vs => ∃ xs, vs = [xs] ∧ IsList xs := by simp [PreP, main_ne]
theorem pre_main2 : PreP main2N = fun vs => ∃ y xs, vs = [y, xs] ∧ IVal.FirstClass y ∧ IsList xs := by
  simp [PreP, main2_ne]
theorem pre_k1 : PreP k1N = fun _ => True := by simp [PreP, k1_ne]
theorem pre_k2 : PreP k2N = fun _ => True := by simp [PreP, k2_ne]

theorem ar_map : arP mapN = 2 := by decide +kernel
theorem ar_k1 : arP k1N = 1 := by decide +kernel
theorem ar_main : arP mainN = 1 := by decide +kernel
theorem ar_k2 : arP k2N = 2 := by decide +kernel
theorem ar_main2 : arP main2N = 2 := by decide +kernel

theorem main_syms : sym (mangle (nameStr mainN)) ≠ sym "pg_inc" ∧
    sym (mangle (nameStr mainN)) ≠ sym "pg_dec" ∧ sym (mangle (nameStr mainN)) ≠ sym "pg_free" ∧
    sym (mangle (nameStr mainN)) ≠ sym "pg_alloc" := by
  have e : mangle (nameStr mainN) = "PureVeirTest.RCMapEx.main" := by decide +kernel
  rw [e]
  exact ⟨sym_ne (by decide), sym_ne (by decide), sym_ne (by decide), sym_ne (by decide)⟩

theorem main2_syms : sym (mangle (nameStr main2N)) ≠ sym "pg_inc" ∧
    sym (mangle (nameStr main2N)) ≠ sym "pg_dec" ∧ sym (mangle (nameStr main2N)) ≠ sym "pg_free" ∧
    sym (mangle (nameStr main2N)) ≠ sym "pg_alloc" := by
  have e : mangle (nameStr main2N) = "PureVeirTest.RCMapEx.main2" := by decide +kernel
  rw [e]
  exact ⟨sym_ne (by decide), sym_ne (by decide), sym_ne (by decide), sym_ne (by decide)⟩

-- `compileClo` emits the companions `cloLitN` for `k1` (one word) and `k2` (two words).
#guard match PureVeir.Compiler.compileClo PgM {} k1N with
  | .ok (fn, _) => decide (fn = cloLitN (mangle (nameStr k1N)) 1)
  | .error _ => false
#guard match PureVeir.Compiler.compileClo PgM {} k2N with
  | .ok (fn, _) => decide (fn = cloLitN (mangle (nameStr k2N)) 2)
  | .error _ => false

theorem objSig_k1 : ObjSig PgM k1N (RC.rcDecl PM k1Src true) := by
  refine ⟨rfl, ⟨_, rfl⟩, fun p hp => ?_, rfl⟩
  have e : (RC.rcDecl PM k1Src true).params = k1Src.params := rfl
  rw [e] at hp
  simp [k1Src] at hp
  subst hp; rfl

theorem objSig_k2 : ObjSig PgM k2N (RC.rcDecl PM k2Src true) := by
  refine ⟨rfl, ⟨_, rfl⟩, fun p hp => ?_, rfl⟩
  have e : (RC.rcDecl PM k2Src true).params = k2Src.params := rfl
  rw [e] at hp
  simp [k2Src] at hp
  rcases hp with rfl | rfl <;> rfl

/-- `CallSpecC` is antitone in the precondition. -/
theorem CallSpecC.mono_pre' {R : RtCtx} {Pg : IProg} {c : Veir.CallOracle} {f : Name} {n : Nat}
    {Bf : List IVal → Nat} {Pre Pre' : List IVal → Prop} (h : CallSpecC R Pg c f n Bf Pre)
    (hle : ∀ vs, Pre' vs → Pre vs) : CallSpecC R Pg c f n Bf Pre' :=
  ⟨fun U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hch hcl hbud hpre =>
    h.spec U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hch hcl hbud (hle vs hpre)⟩

/-- The closures of the program satisfy the program's precondition of `pg_apply_1`, within the
    budget `A + 1`. -/
theorem applySpec_PC {c : Veir.CallOracle} {A : Nat}
    (h : ApplySpecC RM PgM c (PapBudget arP (BfP A)) (PapPre CsP arP PreP)) :
    ApplySpecC RM PgM c (fun _ _ => A + 1) (fun vc _ => PC vc) := by
  refine (h.mono_pre fun vc vx hp => ?_).mono_budget_pre fun vc vx hp => ?_
  · rcases hp with rfl | ⟨u, rfl⟩
    · exact ⟨k1N, by simp [CsP], [], rfl, by simp [ar_k1], fun _ => by simp [pre_k1]⟩
    · exact ⟨k2N, by simp [CsP], [u], rfl, by simp [ar_k2], fun _ => by simp [pre_k2]⟩
  · rcases hp with rfl | ⟨u, rfl⟩
    · simp [PapBudget, ar_k1, bf_k1]
    · simp [PapBudget, ar_k2, bf_k2]

open Veir in
/-- **The group hypothesis for `PM`**: each of the five declarations, from the pass, with its
    derivation of `RCMapEx` under the group's specifications and the program's `ApplySpecC`. -/
theorem knotDecl_PM {T : MTy → TypeAttr} (A : Nat) {N : Bool} (fns : List (ByteArray × Nat × MFunc))
    {ms₁ ms₁' ms₂ ms₂' ms₃ ms₃' ms₄ ms₄' ms₅ ms₅' : ModState} {fn₁ fn₂ fn₃ fn₄ fn₅ : MFunc}
    {u₁ u₂ u₃ u₄ u₅ : Nat}
    (hc₁ : PureVeir.Compiler.compileDecl PgM ms₁ (RC.rcDecl PM mapSrc true) N = .ok (fn₁, ms₁'))
    (hf₁ : fns.find? (fun q => q.1 == sym (mangle (nameStr mapN))) = some (sym (mangle (nameStr mapN)), u₁, fn₁))
    (hc₂ : PureVeir.Compiler.compileDecl PgM ms₂ (RC.rcDecl PM k1Src true) N = .ok (fn₂, ms₂'))
    (hf₂ : fns.find? (fun q => q.1 == sym (mangle (nameStr k1N))) = some (sym (mangle (nameStr k1N)), u₂, fn₂))
    (hc₃ : PureVeir.Compiler.compileDecl PgM ms₃ (RC.rcDecl PM mainSrc true) N = .ok (fn₃, ms₃'))
    (hf₃ : fns.find? (fun q => q.1 == sym (mangle (nameStr mainN))) = some (sym (mangle (nameStr mainN)), u₃, fn₃))
    (hc₄ : PureVeir.Compiler.compileDecl PgM ms₄ (RC.rcDecl PM k2Src true) N = .ok (fn₄, ms₄'))
    (hf₄ : fns.find? (fun q => q.1 == sym (mangle (nameStr k2N))) = some (sym (mangle (nameStr k2N)), u₄, fn₄))
    (hc₅ : PureVeir.Compiler.compileDecl PgM ms₅ (RC.rcDecl PM main2Src true) N = .ok (fn₅, ms₅'))
    (hf₅ : fns.find? (fun q => q.1 == sym (mangle (nameStr main2N))) = some (sym (mangle (nameStr main2N)), u₅, fn₅))
    : ∀ g ∈ gsP, KnotDeclJA T RM PgM N fns gsP arP (BfP A) PreP
      (fun c => ApplySpecC RM PgM c (PapBudget arP (BfP A)) (PapPre CsP arP PreP)) g := by
  intro g hg
  simp only [gsP, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · -- `map`
    refine knotDeclJA_of_src (P := PM) (d := mapSrc) (b := .cases csM) (tys := [.obj, .obj]) rfl rfl rfl
      (by simp) rfl nodupM hCm hfvm mapdS_self hc₁ hf₁ map_syms.1 map_syms.2.1 map_syms.2.2.1
      map_syms.2.2.2 (by rw [ar_map]; rfl) fun c hspecs hA vs hlen hfc hpre k => ?_
    have hs := hspecs mapN (by simp [gsP])
    rw [ar_map, bf_map, pre_map] at hs
    rw [bf_map]
    rw [pre_map] at hpre
    exact mapSrc_hS (R := RM) (c := c) (A := A + 1) (P := PC) hs (applySpec_PC hA) vs hlen hfc hpre k
  · -- `k1`
    refine knotDeclJA_of_src (P := PM) (d := k1Src) (b := .return aK1) (tys := [.obj]) rfl rfl rfl
      (by simp) rfl nodupK1 hCk1 hfvk1 k1dS_self hc₂ hf₂ k1_syms.1 k1_syms.2.1 k1_syms.2.2.1
      k1_syms.2.2.2 (by rw [ar_k1]; rfl) fun c hspecs hA vs hlen hfc hpre k => ?_
    have hs := hspecs k1N (by simp [gsP])
    rw [ar_k1, bf_k1, pre_k1] at hs
    rw [bf_k1]
    exact k1Src_hS (A := A) c hs vs hlen hfc trivial k
  · -- `main`
    refine knotDeclJA_of_src (P := PM) (d := mainSrc) (b := mainBody) (tys := [.obj]) rfl rfl rfl
      (by simp) rfl nodupMain hCmain hfvmain maindS_self hc₃ hf₃ main_syms.1 main_syms.2.1
      main_syms.2.2.1 main_syms.2.2.2 (by rw [ar_main]; rfl) fun c hspecs hA vs hlen hfc hpre k => ?_
    have hs := hspecs mapN (by simp [gsP])
    rw [ar_map, bf_map, pre_map] at hs
    rw [pre_main] at hpre
    obtain ⟨xs, rfl, hxs⟩ := hpre
    rw [bf_main]
    exact mainSrc_hS (A := A + 1) (CallSpecC.mono_pre' hs fun vs ⟨f, xs, h1, h2, h3, h4⟩ =>
      ⟨f, xs, h1, .inl h2, h3, h4⟩) hxs k
  · -- `k2`
    refine knotDeclJA_of_src (P := PM) (d := k2Src) (b := .return aK2) (tys := [.obj, .obj]) rfl rfl rfl
      (by simp) rfl nodupK2 hCk2 hfvk2 k2dS_self hc₄ hf₄ k2_syms.1 k2_syms.2.1 k2_syms.2.2.1
      k2_syms.2.2.2 (by rw [ar_k2]; rfl) fun c hspecs hA vs hlen hfc hpre k => ?_
    have hs := hspecs k2N (by simp [gsP])
    rw [ar_k2, bf_k2, pre_k2] at hs
    rw [bf_k2]
    exact k2Src_hS (A := A) c hs vs hlen hfc trivial k
  · -- `main2`
    refine knotDeclJA_of_src (P := PM) (d := main2Src) (b := main2Body) (tys := [.obj, .obj]) rfl rfl
      rfl (by simp) rfl nodupMain2 hCmain2 hfvmain2 main2dS_self hc₅ hf₅ main2_syms.1 main2_syms.2.1
      main2_syms.2.2.1 main2_syms.2.2.2 (by rw [ar_main2]; rfl) fun c hspecs hA vs hlen hfc hpre k => ?_
    have hs := hspecs mapN (by simp [gsP])
    rw [ar_map, bf_map, pre_map] at hs
    rw [pre_main2] at hpre
    obtain ⟨y, xs, rfl, hy, hxs⟩ := hpre
    rw [bf_main2]
    exact main2Src_hS (A := A + 1) (CallSpecC.mono_pre' hs fun vs ⟨f, xs, h1, h2, h3, h4⟩ =>
      ⟨f, xs, h1, .inr h2, h3, h4⟩) hy hxs k

open Veir in
/-- **The whole program through the knot**: every declaration of `PM` (after the pass)
    satisfies its specification at every level of the knot holding the five compiled
    declarations, the companions of `k1` and `k2` and the emitted `pg_apply_1`
    (`callSpecC_knot_prog`). The hypotheses are the compilations and the knot's entries. -/
theorem callSpecC_knot_PM [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat) (A : Nat)
    {N : Bool} (hN : N = false) (fns : List (ByteArray × Nat × MFunc))
    {ms₁ ms₁' ms₂ ms₂' ms₃ ms₃' ms₄ ms₄' ms₅ ms₅' : ModState} {fn₁ fn₂ fn₃ fn₄ fn₅ : MFunc}
    {u₁ u₂ u₃ u₄ u₅ : Nat}
    (hc₁ : PureVeir.Compiler.compileDecl PgM ms₁ (RC.rcDecl PM mapSrc true) N = .ok (fn₁, ms₁'))
    (hf₁ : fns.find? (fun q => q.1 == sym (mangle (nameStr mapN))) = some (sym (mangle (nameStr mapN)), u₁, fn₁))
    (hc₂ : PureVeir.Compiler.compileDecl PgM ms₂ (RC.rcDecl PM k1Src true) N = .ok (fn₂, ms₂'))
    (hf₂ : fns.find? (fun q => q.1 == sym (mangle (nameStr k1N))) = some (sym (mangle (nameStr k1N)), u₂, fn₂))
    (hc₃ : PureVeir.Compiler.compileDecl PgM ms₃ (RC.rcDecl PM mainSrc true) N = .ok (fn₃, ms₃'))
    (hf₃ : fns.find? (fun q => q.1 == sym (mangle (nameStr mainN))) = some (sym (mangle (nameStr mainN)), u₃, fn₃))
    (hc₄ : PureVeir.Compiler.compileDecl PgM ms₄ (RC.rcDecl PM k2Src true) N = .ok (fn₄, ms₄'))
    (hf₄ : fns.find? (fun q => q.1 == sym (mangle (nameStr k2N))) = some (sym (mangle (nameStr k2N)), u₄, fn₄))
    (hc₅ : PureVeir.Compiler.compileDecl PgM ms₅ (RC.rcDecl PM main2Src true) N = .ok (fn₅, ms₅'))
    (hf₅ : fns.find? (fun q => q.1 == sym (mangle (nameStr main2N))) = some (sym (mangle (nameStr main2N)), u₅, fn₅))
    {s₁ s₂ : ByteArray} {w₁ w₂ : Nat}
    (hw₁ : fns.find? (fun q => q.1 == RM.cloSym k1N) = some (s₁, w₁, cloLitN (mangle (nameStr k1N)) 1))
    (hw₂ : fns.find? (fun q => q.1 == RM.cloSym k2N) = some (s₂, w₂, cloLitN (mangle (nameStr k2N)) 2))
    {s : ByteArray} {F : Nat}
    (hfa : fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit)) :
    ∀ n, ∀ g ∈ gsP, CallSpecC RM PgM (knotRC T fi fns n) g (arP g) (BfP A g) (PreP g) := by
  refine callSpecC_knot_prog hT8 hT hT16 hT64 hTp fi fns gsP CsP arP (BfP A) PreP hN
    (knotDecl_PM (T := T) A fns hc₁ hf₁ hc₂ hf₂ hc₃ hf₃ hc₄ hf₄ hc₅ hf₅) (by simp [CsP, gsP]) hfa ?_ ?_ ?_ ?_ ?_
  · intro g hg
    simp only [CsP, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨s₁, w₁, by rw [ar_k1]; exact hw₁⟩
    · exact ⟨s₂, w₂, by rw [ar_k2]; exact hw₂⟩
  · intro g hg
    simp only [CsP, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact k1clo_syms
    · exact k2clo_syms
  · intro g hg
    simp only [CsP, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> rfl
  · intro g hg
    simp only [CsP, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · rw [ar_k1]; decide
    · rw [ar_k2]; decide
  · intro g hg
    simp only [CsP, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · rw [ar_k1]; decide
    · rw [ar_k2]; decide

open Veir in
/-- **The whole program through the knot, from the compilation runs**: as `callSpecC_knot_PM`,
    with the companions of `k1` and `k2` given by their compilation runs (`callSpecC_knot_progC`). -/
theorem callSpecC_knot_PMC [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat) (A : Nat)
    {N : Bool} (hN : N = false) (fns : List (ByteArray × Nat × MFunc))
    {ms₁ ms₁' ms₂ ms₂' ms₃ ms₃' ms₄ ms₄' ms₅ ms₅' : ModState} {fn₁ fn₂ fn₃ fn₄ fn₅ : MFunc}
    {u₁ u₂ u₃ u₄ u₅ : Nat}
    (hc₁ : PureVeir.Compiler.compileDecl PgM ms₁ (RC.rcDecl PM mapSrc true) N = .ok (fn₁, ms₁'))
    (hf₁ : fns.find? (fun q => q.1 == sym (mangle (nameStr mapN))) = some (sym (mangle (nameStr mapN)), u₁, fn₁))
    (hc₂ : PureVeir.Compiler.compileDecl PgM ms₂ (RC.rcDecl PM k1Src true) N = .ok (fn₂, ms₂'))
    (hf₂ : fns.find? (fun q => q.1 == sym (mangle (nameStr k1N))) = some (sym (mangle (nameStr k1N)), u₂, fn₂))
    (hc₃ : PureVeir.Compiler.compileDecl PgM ms₃ (RC.rcDecl PM mainSrc true) N = .ok (fn₃, ms₃'))
    (hf₃ : fns.find? (fun q => q.1 == sym (mangle (nameStr mainN))) = some (sym (mangle (nameStr mainN)), u₃, fn₃))
    (hc₄ : PureVeir.Compiler.compileDecl PgM ms₄ (RC.rcDecl PM k2Src true) N = .ok (fn₄, ms₄'))
    (hf₄ : fns.find? (fun q => q.1 == sym (mangle (nameStr k2N))) = some (sym (mangle (nameStr k2N)), u₄, fn₄))
    (hc₅ : PureVeir.Compiler.compileDecl PgM ms₅ (RC.rcDecl PM main2Src true) N = .ok (fn₅, ms₅'))
    (hf₅ : fns.find? (fun q => q.1 == sym (mangle (nameStr main2N))) = some (sym (mangle (nameStr main2N)), u₅, fn₅))
    {s₁ s₂ : ByteArray} {w₁ w₂ : Nat} {ms₆ ms₆' ms₇ ms₇' : ModState} {fc₁ fc₂ : MFunc}
    (hk₁ : PureVeir.Compiler.compileClo PgM ms₆ k1N = .ok (fc₁, ms₆'))
    (hw₁ : fns.find? (fun q => q.1 == RM.cloSym k1N) = some (s₁, w₁, fc₁))
    (hk₂ : PureVeir.Compiler.compileClo PgM ms₇ k2N = .ok (fc₂, ms₇'))
    (hw₂ : fns.find? (fun q => q.1 == RM.cloSym k2N) = some (s₂, w₂, fc₂))
    {s : ByteArray} {F : Nat}
    (hfa : fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit)) :
    ∀ n, ∀ g ∈ gsP, CallSpecC RM PgM (knotRC T fi fns n) g (arP g) (BfP A g) (PreP g) := by
  refine (callSpecC_knot_progC hT8 hT hT16 hT64 hTp fi fns gsP CsP arP (BfP A) PreP hN
    (knotDecl_PM (T := T) A fns hc₁ hf₁ hc₂ hf₂ hc₃ hf₃ hc₄ hf₄ hc₅ hf₅) (by simp [CsP, gsP]) hfa ?_ ?_ ?_ ?_).1
  · intro g hg
    simp only [CsP, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨_, ms₆, ms₆', fc₁, s₁, w₁, objSig_k1, by rw [ar_k1]; rfl, hk₁, hw₁⟩
    · exact ⟨_, ms₇, ms₇', fc₂, s₂, w₂, objSig_k2, by rw [ar_k2]; rfl, hk₂, hw₂⟩
  · intro g hg
    simp only [CsP, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact k1clo_syms
    · exact k2clo_syms
  · intro g hg
    simp only [CsP, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> rfl
  · intro g hg
    simp only [CsP, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · rw [ar_k1]; decide
    · rw [ar_k2]; decide

end PureVeirTest.RCProgKnotEx
