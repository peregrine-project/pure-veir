module

public import PureVeir.Proof.RcReuse.RulesT
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The values of the fragment, without the bound on numbers

`RCVal` asks for numbers below `2^63`; an evaluation does not give this, the relation with the memory
does, because every number of the fragment is a box (`R.nat = NatRep.none`). `SVal` is `RCVal` without the
bound; `RCVal.of_rel` adds the bound for a value related to an address.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

mutual
/-- The values of the fragments: `RCVal` without the bound on numbers. -/
def SVal : IVal → Prop
  | .erased => True
  | .num _ => True
  | .str _ => False
  | .ctor i os sc => i.cidx < 245 ∧ i.usize = 0 ∧ i.ssize = 0 ∧ sc = [] ∧ SVals os
  | .pap _ us => SVals us
  | .jp .. => False
/-- `SVal` of every element. -/
def SVals : List IVal → Prop
  | [] => True
  | v :: vs => SVal v ∧ SVals vs
end

theorem SVals_iff : ∀ (vs : List IVal), SVals vs ↔ ∀ v ∈ vs, SVal v
  | [] => by simp [SVals]
  | v :: vs => by rw [SVals, SVals_iff vs]; simp

mutual
/-- **A value related to an address is in the fragment with the bound**, when numbers are boxes. -/
theorem RCVal.of_rel {R : RtCtx} [NoKinds R] (hnat : R.nat = NatRep.none) {m : MemoryState} :
    ∀ (v : IVal) (a : Nat), SVal v → RObj R m v a → RCVal v
  | .erased, _, _, _ => trivial
  | .num n, a, _, h => by
    rw [RObj, hnat] at h
    rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · simpa only [RCVal] using h
    · exact h.elim
  | .str _, _, hs, _ => by simp [SVal] at hs
  | .ctor i os sc, a, hs, h => by
    simp only [SVal] at hs
    obtain ⟨h1, h2, h3, h4, h5⟩ := hs
    simp only [RCVal]
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [RObj_ctorN] at h
    rcases h with ⟨-, -, -, h, -⟩ | ⟨-, -, -, h, -⟩
    · rw [h]; trivial
    · exact RCVals.of_rel hnat os _ h5 h
  | .pap f us, a, hs, h => by
    simp only [SVal] at hs
    simp only [RCVal]
    rw [RObj] at h
    exact RCVals.of_rel hnat us _ hs h.2.1
  | .jp .., _, hs, _ => by simp [SVal] at hs

theorem RCVals.of_rel {R : RtCtx} [NoKinds R] (hnat : R.nat = NatRep.none) {m : MemoryState} :
    ∀ (vs : List IVal) (a : Nat), SVals vs → RFields R m vs a → RCVals vs
  | [], _, _, _ => trivial
  | v :: vs, a, hs, h => by
    simp only [SVals] at hs
    rw [RFields] at h
    obtain ⟨⟨q, -, hq⟩, h⟩ := h
    exact ⟨RCVal.of_rel hnat v q hs.1 hq, RCVals.of_rel hnat vs _ hs.2 h⟩
end

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {Φ : List MBlock → Prop} [LiveB] [BorB] [CntBound]

/-- The variables that the code can read have values in the fragment with the bound. -/
theorem CntPre.rcval {R : RtCtx} [NoKinds R] (hnat : R.nat = NatRep.none) {M : MemoryState} {U : List CEnt}
    {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {W : List (FVarId × Nat)} {Tx : List Nat} {B : Nat}
    {bs : List MBlock} {n : Nat} {regs : Regs} {m : MemoryState}
    (hS : ∀ z v, ρ.find? z = some v → IVal.FirstClass v → SVal v)
    (hYo : ∀ y ∈ BorB.Y, ∀ s t, env.vars[y]? = some (s, t) → t = .obj)
    (h : CntPre R M U env ρ O V W Tx B bs n regs m) :
    ∀ z v, (z ∈ O ∨ z ∈ V ∨ z ∈ BorB.Y) → ρ.find? z = some v → IVal.FirstClass v → RCVal v := by
  intro z v hz hf hfc
  obtain ⟨-, L, Bw, hO, hV, m₀, D, G, K, -, -, hvs, -⟩ := h
  have hacc : Acc (O ++ V) env z := by
    rcases hz with h | h | h
    · exact .inl (List.mem_append_left _ h)
    · exact .inl (List.mem_append_right _ h)
    · exact .inr (.inl h)
  have hobj : ∃ q, env.vars[z]? = some (q, .obj) := by
    rcases hz with h | h | h
    · obtain ⟨a, -, q, hq, -⟩ := forall₂_mem hO h; exact ⟨q, hq⟩
    · obtain ⟨a, -, q, hq, -⟩ := forall₂_mem hV h; exact ⟨q, hq⟩
    · obtain ⟨s, t, rv, h1, -, -⟩ := hvs.1.old z v hacc hf hfc
      rw [hYo z h s t h1] at h1; exact ⟨s, h1⟩
  obtain ⟨q, hq⟩ := hobj
  obtain ⟨a, hza⟩ := hvs.1.addr hacc hq hf hfc
  exact RCVal.of_rel hnat v a (hS z v hf hfc) (hvs.1.robj hacc hza hf hfc)

omit [CntBound] in
/-- A fact that every start state gives. -/
theorem CTripleJ.static {F : Prop} {g : GenM Unit} {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {Q : RuntimeValue → MemoryState → Prop} (h0 : CTripleJ ctx T call Φ g (fun _ _ _ _ => False) Q)
    (hF : ∀ bs n r m, P bs n r m → F) (h : F → CTripleJ ctx T call Φ g P Q) :
    CTripleJ ctx T call Φ g P Q :=
  CTripleJ.of_forall_struct (ι := PLift F) (Pi := fun _ => P) (Q := fun _ => Q) h0 (fun i => h i.down)
    fun bs n r m hp => ⟨⟨hF bs n r m hp⟩, hp, fun _ _ h => h⟩

end PureVeir.Proof.RcMain.Live.Reu
