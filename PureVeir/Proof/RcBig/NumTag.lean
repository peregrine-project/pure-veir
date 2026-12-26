module

public import PureVeir.Proof.RcMain.PrimRule
public import PureVeir.Proof.RcMain.PrimKnot
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The tag of a number, and the arguments of a builtin

Facts on the builtins that do not depend on the counted heap: `numTag` and `tagAt_numG` (the tag that the
emitted `cases` reads from a number of any size), `regs_mapM_mem` (the registers of the arguments),
`primRes_args` (the builtins of `natPrimsC` take numbers), `rvList_nums` (their arguments are pointers to numbers). The rules that use them are in `RcFree`.
-/

@[expose] public section

namespace PureVeir.Proof.RcBig.RcMain

open PureVeir.Proof.RcMain
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- An argument value is in the register of an argument variable. -/
theorem regs_mapM_mem {env : Compiler.Env} {ρ : IEnv} {regs : Regs} :
    ∀ {xs : List FVarId} {ps : List RTy} {names : List MArg} {vs : List IVal} {rvs : List RuntimeValue},
      xs.length = ps.length →
      ListRel (fun (z : FVarId × RTy) (a : MArg) => env.vars[z.1]? = some (a.1, z.2)) (xs.zip ps) names →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      names.mapM (fun a => regs a.1) = some rvs →
      ∀ rv ∈ rvs, ∃ x ∈ xs, ∃ q t v, env.vars[x]? = some (q, t) ∧ regs q = some rv ∧
        ρ.find? x = some v ∧ IVal.FirstClass v
  | [], [], [], [], rvs, _, .nil, .nil, h, rv, hrv => by
    simp only [List.mapM_nil] at h; cases h; cases hrv
  | x :: xs, t :: ps, a :: names, v :: vs, rvs, hl, .cons hq hqs, .cons hv hvs', h, rv, hrv => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r0, h0, rs, hrs, rfl⟩ := h
    rcases List.mem_cons.mp hrv with rfl | hrv
    · exact ⟨x, List.mem_cons_self, a.1, t, v, hq, h0, hv.1, hv.2⟩
    · obtain ⟨y, hy, hr⟩ := regs_mapM_mem (by simpa using hl) hqs hvs' hrs rv hrv
      exact ⟨y, List.mem_cons_of_mem _ hy, hr⟩

/-- The tag of a number: the number for a box, 250 for a number object. -/
def numTag (n : Nat) : Nat := if n < 2 ^ 63 then n else 250

theorem tagAt_numG {R : RtCtx} {n : Nat} (m₀ : MemoryState) (p : Pointer) (hinv : HeapInv m₀)
    (h : Rv R m₀ .obj (.num n) (.addr (.val p))) : TagAt m₀ p.address.toNat (numTag n) := by
  simp only [Rv, RObj] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h⟩
  · rw [numTag, if_pos h1]; exact .inl ⟨h1, h2⟩
  · obtain ⟨h2, h3, h4⟩ := R.nat.tag h
    rw [numTag, if_neg (by omega)]
    refine .inr ⟨h3, fun h0 => ?_, h4⟩
    obtain ⟨o, ho, -, -, h5, h6, -⟩ := h2
    have := (hinv.2 o ho).2 (by omega)
    omega

/-- The builtins of `natPrimsC` take numbers, as objects. -/
theorem primRes_args {f : Name} (hf : f ∈ natPrimsC) {ps : List RTy} {rt : RTy}
    (hs : builtinSig f = some (ps, rt)) {vs : List IVal} {w : IVal} (h : primRes f vs = some w) :
    ∃ ns : List Nat, ps = ns.map (fun _ => RTy.obj) ∧ vs = ns.map IVal.num := by
  revert f
  simp only [natPrimsC, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros
  all_goals
    intro hs h
    simp only [builtinSig, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    first
      | (obtain ⟨a, b, h, -⟩ := primRes_natPrims rfl rfl h; exact ⟨[a, b], rfl, h⟩)
      | (obtain ⟨a, h, -⟩ := primRes_log2 h; exact ⟨[a], rfl, h⟩)

/-- Arguments related to numbers: each is a pointer to a number, and they stay related in a memory in which each of them
    has its number. -/
theorem rvList_nums {R : RtCtx} {m : MemoryState} {ns : List Nat} {args : List RuntimeValue}
    (h : RvListT R m (ns.map fun _ => RTy.obj) (ns.map IVal.num) args) :
    (∀ v ∈ args, ∃ (p : Pointer) (a : Nat), v = .addr (.val p) ∧ NatObj R.nat m p.address.toNat a) ∧
      ∀ m', (∀ (p : Pointer) (a : Nat), .addr (.val p) ∈ args → NatObj R.nat m p.address.toNat a →
        NatObj R.nat m' p.address.toNat a) → RvListT R m' (ns.map fun _ => RTy.obj) (ns.map IVal.num) args := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun v hv => ?_, fun m' hm => ⟨h1, h2, fun i a b c => ?_⟩⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have := h3 i (by simp at h1 h2 ⊢; omega) (by simp at h1 h2 ⊢; omega) (by simp at h1 h2 ⊢; omega)
    simp only [List.getElem_map] at this
    obtain ⟨p, e, hp⟩ := rv_obj_num this
    exact ⟨p, _, e, hp⟩
  · have := h3 i a b c
    simp only [List.getElem_map] at this ⊢
    obtain ⟨p, e, hp⟩ := rv_obj_num this
    have hmem : args[i] ∈ args := List.getElem_mem _
    rw [e] at hmem ⊢
    simp only [Rv, RObj]
    exact hm p _ hmem hp

end PureVeir.Proof.RcBig.RcMain
