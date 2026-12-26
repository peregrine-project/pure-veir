module

public import PureVeir.Proof.SimCfgCases.CasesBit
public import PureVeir.Proof.RCBorrowJYRules2
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The `cases` rules of the counted chain for the flag `bitTag`

`sim_cases_cntB`, `sim_cases_cntJB`, `sim_cases_cntYB`, `sim_cases_cntYJB`: the rules
`sim_cases_cnt`, `sim_cases_cntJ`, `sim_cases_cntY`, `sim_cases_cntYJ` for
`genCode env (.cases cs) bit`, both values of the flag. When the bit form is generated
(`bitPlanIf bit .obj cs ≠ none`) they need `WellTagged` of the scrutinee
(`PureVeir.Proof.SimCfgCases.CasesBit`). The bit form reads no byte of the counted
object, so it adds no read obligation.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {Φ : List MBlock → Prop}

/-- The scrutinee under the counted invariant: its register, the tag at its address in the memory,
    and its value relation in the view (the part of `sim_cases_cnt` before the selection). -/
theorem CntPre.scrut {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv}
    {O V : List FVarId} {Tx : List Nat} {B : Nat} {bs : List MBlock} {n : Nat} {regs : Regs}
    {m : MemoryState} {x : FVarId} {q : String} {ci : CtorInfo} {os : List IVal}
    {sc : List (Nat × Nat)} (hq : env.vars[x]? = some (q, .obj))
    (hx : ρ.find? x = some (.ctor ci os sc)) (hacc : x ∈ O ∨ x ∈ V)
    (hpre : CntPre R M U env ρ O V Tx B bs n regs m) :
    ∃ (P : Pointer) (m₀ : MemoryState), regs q = some (.addr (.val P)) ∧
      TagAt m P.address.toNat ci.cidx ∧ RObj R m₀ (.ctor ci os sc) P.address.toNat := by
  obtain ⟨hnb, hinvC⟩ := id hpre
  obtain ⟨L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hb, hBw⟩ := id hinvC
  obtain ⟨a, hpref, hpx⟩ : ∃ a, (a ∈ L ++ Tx ∨ a ∈ Bw) ∧ VarAddr env regs x a := by
    rcases hacc with hxa | hxa
    · obtain ⟨p, hp, hr⟩ := forall₂_mem hO hxa; exact ⟨p, .inl (List.mem_append_left _ hp), hr⟩
    · obtain ⟨p, hp, hr⟩ := forall₂_mem hV hxa; exact ⟨p, .inr hp, hr⟩
  obtain ⟨q', hq', hrq, halt'⟩ := hpx
  rw [hq] at hq'; cases hq'
  obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvs.1 x _ hx trivial
  rw [hq] at hs; cases hs
  rw [hrq] at hr; cases hr
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 from halt')
  have htag₀ := tagAt_of_rv hinv hrel
  rw [hP] at htag₀
  have htag : TagAt m a ci.cidx := by
    rcases htag₀ with h | ⟨h2, h0, hs⟩
    · exact .inl h
    · have haG : a ∈ G.map CEnt.a := by
        have h1 : a % 2 = 1 ∨ a ∈ (L ++ Tx) ++ G.flatMap CEnt.ws := by
          rcases hpref with h | h
          · exact .inr (List.mem_append_left _ h)
          · exact hBw a h
        rcases h1 with h | h
        · omega
        · rcases hcl a h with h' | h'
          · omega
          · exact h'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp haG
      have hc := hch.obj g hg
      have hgs := hc.size
      obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := hc.obj
      refine .inr ⟨h2, h0, hv.scalarAt hs (hch.udisj.rcAvoid (hch.sub g hg) (by omega) (by omega))
        ⟨o, Array.mem_of_getElem? hoi, hl, hf, by omega, by omega, by omega⟩⟩
  exact ⟨⟨UInt64.ofNat a⟩, m₀, hrq, by rw [hP]; exact htag, hrel⟩

/-- **The counted `cases` rule for both values of the flag, over any precondition `Pre`** that
    implies the counted invariant and is stable under fresh registers. The four rules below are
    instances. -/
theorem sim_cases_cntGen {sg8 : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) {bit : Bool}
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv}
    {O V : List FVarId} {Tx : List Nat} {B : Nat} {cs : Cases .impure} {q : String}
    {ci : CtorInfo} {os : List IVal} {sc : List (Nat × Nat)} {code₀ : Code .impure}
    {Pre : List MBlock → Nat → Regs → MemoryState → Prop}
    (hPre : ∀ bs n regs m, Pre bs n regs m → CntPre R M U env ρ O V Tx B bs n regs m)
    (hmono : ∀ bs n regs m n' regs', Pre bs n regs m → n ≤ n' → AgreeBelow n regs regs' →
      Pre bs n' regs' m)
    (hq : env.vars[cs.discr]? = some (q, .obj)) (hx : ρ.find? cs.discr = some (.ctor ci os sc))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (halt : altForTag cs.alts.toList ci.cidx = some code₀) (hacc : cs.discr ∈ O ∨ cs.discr ∈ V)
    (hwt : bitPlanIf bit .obj cs ≠ none → WellTagged cs (.ctor ci os sc))
    {Q : RuntimeValue → MemoryState → Prop}
    (halts : ∀ (j : Nat) (h : j < cs.alts.size),
      CTriple ctx T call (genCode env cs.alts[j].getCode bit)
        (fun bs n regs m => Pre bs n regs m ∧ cs.alts[j].getCode = code₀) Q) :
    CTriple ctx T call (genCode env (.cases cs) bit) Pre Q := by
  rw [genCode_casesB]
  refine CTriple.bind_var fun st hst => ?_
  obtain ⟨p, t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = p ∧ RTy.obj = t := by simpa using hst
  refine CTriple.conseq (objCasesB_spec (fun c => genCode env c bit) cs q bit hw
    (fun code bs n regs m => Pre bs n regs m ∧ code = code₀) Q halts hT8) ?_ (fun _ _ h => h)
  intro bs n regs m hpre
  obtain ⟨P, m₀, hr, htag, hrel⟩ := (hPre _ _ _ _ hpre).scrut hq hx hacc
  exact ⟨P, hr, (hPre _ _ _ _ hpre).1 _ _ _ hq, ci.cidx, htag,
    fun hb => shapeAt_of_ctor hrel (hwt hb), code₀, halt,
    fun n' regs' hn' hag => ⟨hmono _ _ _ _ _ _ hpre hn' hag, rfl⟩⟩

/-- `sim_cases_cnt` for both values of the flag. -/
theorem sim_cases_cntB {sg8 : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) {bit : Bool}
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv}
    {O V : List FVarId} {Tx : List Nat} {B : Nat} {cs : Cases .impure} {q : String}
    {ci : CtorInfo} {os : List IVal} {sc : List (Nat × Nat)} {code₀ : Code .impure}
    (hq : env.vars[cs.discr]? = some (q, .obj)) (hx : ρ.find? cs.discr = some (.ctor ci os sc))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (halt : altForTag cs.alts.toList ci.cidx = some code₀) (hacc : cs.discr ∈ O ∨ cs.discr ∈ V)
    (hwt : bitPlanIf bit .obj cs ≠ none → WellTagged cs (.ctor ci os sc))
    {Q : RuntimeValue → MemoryState → Prop}
    (halts : ∀ (j : Nat) (h : j < cs.alts.size),
      CTriple ctx T call (genCode env cs.alts[j].getCode bit)
        (fun bs n regs m => CntPre R M U env ρ O V Tx B bs n regs m ∧ cs.alts[j].getCode = code₀) Q) :
    CTriple ctx T call (genCode env (.cases cs) bit)
      (CntPre R M U env ρ O V Tx B) Q :=
  sim_cases_cntGen hT8 (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ h hn hag => ⟨h.1.mono hn, h.2.mono h.1 hag⟩) hq hx hw halt hacc hwt halts

/-- `sim_cases_cntJ` for both values of the flag. -/
theorem sim_cases_cntJB {sg8 : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) {bit : Bool}
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv}
    {O V : List FVarId} {Tx : List Nat} {B : Nat} {cs : Cases .impure} {q : String}
    {ci : CtorInfo} {os : List IVal} {sc : List (Nat × Nat)} {code₀ : Code .impure}
    (hq : env.vars[cs.discr]? = some (q, .obj)) (hx : ρ.find? cs.discr = some (.ctor ci os sc))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (halt : altForTag cs.alts.toList ci.cidx = some code₀) (hacc : cs.discr ∈ O ∨ cs.discr ∈ V)
    (hwt : bitPlanIf bit .obj cs ≠ none → WellTagged cs (.ctor ci os sc))
    {Q : RuntimeValue → MemoryState → Prop}
    (halts : ∀ (j : Nat) (h : j < cs.alts.size),
      CTripleJ ctx T call Φ (genCode env cs.alts[j].getCode bit)
        (fun bs n regs m => CntPre R M U env ρ O V Tx B bs n regs m ∧ cs.alts[j].getCode = code₀) Q) :
    CTripleJ ctx T call Φ (genCode env (.cases cs) bit)
      (CntPre R M U env ρ O V Tx B) Q :=
  CTriple.conseq (sim_cases_cntGen hT8
    (Pre := fun bs n regs m => Φ bs ∧ CntPre R M U env ρ O V Tx B bs n regs m)
    (fun _ _ _ _ h => h.2)
    (fun _ _ _ _ _ _ h hn hag => ⟨h.1, h.2.1.mono hn, h.2.2.mono h.2.1 hag⟩) hq hx hw halt hacc hwt
    fun j h => CTriple.conseq (halts j h) (fun _ _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩) (fun _ _ h => h))
    (fun _ _ _ _ h => h) (fun _ _ h => h)

/-- `sim_cases_cntY` (borrowed variables) for both values of the flag. -/
theorem sim_cases_cntYB {sg8 : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) {bit : Bool}
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv}
    {O V Yv : List FVarId} {Tx : List Nat} {B : Nat} {cs : Cases .impure} {q : String}
    {ci : CtorInfo} {os : List IVal} {sc : List (Nat × Nat)} {code₀ : Code .impure}
    (hq : env.vars[cs.discr]? = some (q, .obj)) (hx : ρ.find? cs.discr = some (.ctor ci os sc))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (halt : altForTag cs.alts.toList ci.cidx = some code₀)
    (hacc : cs.discr ∈ O ∨ cs.discr ∈ V ∨ cs.discr ∈ Yv)
    (hwt : bitPlanIf bit .obj cs ≠ none → WellTagged cs (.ctor ci os sc))
    {Q : RuntimeValue → MemoryState → Prop}
    (halts : ∀ (j : Nat) (h : j < cs.alts.size),
      CTriple ctx T call (genCode env cs.alts[j].getCode bit)
        (fun bs n regs m => CntPreY R M U env ρ O V Yv Tx B bs n regs m ∧
          cs.alts[j].getCode = code₀) Q) :
    CTriple ctx T call (genCode env (.cases cs) bit)
      (CntPreY R M U env ρ O V Yv Tx B) Q :=
  sim_cases_cntGen hT8 (fun _ _ _ _ h => h.1)
    (fun _ _ _ _ _ _ h hn hag =>
      ⟨⟨h.1.1.mono hn, h.1.2.mono h.1.1 hag⟩, h.2.mono h.1.1 hag⟩) hq hx hw halt
    (hacc.imp id fun h => h.elim (List.mem_append_right _) (List.mem_append_left _)) hwt halts

/-- `sim_cases_cntYJ` (borrowed variables, join points) for both values of the flag. -/
theorem sim_cases_cntYJB {sg8 : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) {bit : Bool}
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv}
    {O V Yv : List FVarId} {Tx : List Nat} {B : Nat} {cs : Cases .impure} {q : String}
    {ci : CtorInfo} {os : List IVal} {sc : List (Nat × Nat)} {code₀ : Code .impure}
    (hq : env.vars[cs.discr]? = some (q, .obj)) (hx : ρ.find? cs.discr = some (.ctor ci os sc))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (halt : altForTag cs.alts.toList ci.cidx = some code₀)
    (hacc : cs.discr ∈ O ∨ cs.discr ∈ V ∨ cs.discr ∈ Yv)
    (hwt : bitPlanIf bit .obj cs ≠ none → WellTagged cs (.ctor ci os sc))
    {Q : RuntimeValue → MemoryState → Prop}
    (halts : ∀ (j : Nat) (h : j < cs.alts.size),
      CTripleJ ctx T call Φ (genCode env cs.alts[j].getCode bit)
        (fun bs n regs m => CntPreY R M U env ρ O V Yv Tx B bs n regs m ∧
          cs.alts[j].getCode = code₀) Q) :
    CTripleJ ctx T call Φ (genCode env (.cases cs) bit)
      (CntPreY R M U env ρ O V Yv Tx B) Q :=
  CTriple.conseq (sim_cases_cntGen hT8
    (Pre := fun bs n regs m => Φ bs ∧ CntPreY R M U env ρ O V Yv Tx B bs n regs m)
    (fun _ _ _ _ h => h.2.1)
    (fun _ _ _ _ _ _ h hn hag =>
      ⟨h.1, ⟨h.2.1.1.mono hn, h.2.1.2.mono h.2.1.1 hag⟩, h.2.2.mono h.2.1.1 hag⟩) hq hx hw halt
    (hacc.imp id fun h => h.elim (List.mem_append_right _) (List.mem_append_left _)) hwt
    fun j h => CTriple.conseq (halts j h) (fun _ _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩) (fun _ _ h => h))
    (fun _ _ _ _ h => h) (fun _ _ h => h)

end PureVeir.Proof
