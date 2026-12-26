module

public import PureVeir.Proof.DivCases.Cases

/-!
# The divergence simulation by induction on the fragment

`sim_cfg_div_of : DivCasesOpen → SimCfgDivStatement`: induction on the derivation of `CodeOKB`
(CertiRocq's `sim_exp`, `LLVM_sim_exp.v`), as `sim_cfg_split` for the forward statement. The
cases `return`, `unreachable`, `jmp`, `jp` and the self tail call are the lemmas of
`DivCases/Cases.lean`. The other constructors are the fields of `DivCasesOpen`, one case lemma
each, stated as an implication between `CfgSimD` instances (premise: the induction hypothesis for
the sub-codes) with the premises of the constructor, as the forward case lemmas of
`SimCfgCases/`:

* the `let` forms (`let`, `letLit`, `letUproj`, `letSproj`, `init`, `letFapT`) and `inc`/`dec`:
  the λpure value of the `let` ends (then the operations of the value return or diverge or fail
  at a direct call, the strengthening `TripleS` of the forward triple of the value, and the
  continuation does not end) or does not end (a direct call on which the oracle diverges or
  fails, after operations that return: `DivTailG.prefix`, `DivTailG.divCall`);
* `cases` on an object and on a scalar: the tag and the switch, then the alternative of the tag,
  which does not end.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- **The case lemmas of the divergence simulation not proved in `DivCases/Cases.lean`**, one
field per constructor of `CodeOKB`. -/
structure DivCasesOpen : Prop where
  «let» : ∀ {rcOn ctx T call R} [NoKinds R] {Pg sl rt m₀ Δ Γ} (_ : CfgHypD rcOn ctx T call R Pg sl rt m₀)
    {d : LetDecl .impure} {k : Code .impure},
    LetOK2 Pg d.value → LetArgsOK Γ d.value → rtyOf d.type = .ok .obj →
    Γ d.fvarId = some .obj → CfgSimD ctx T call R Pg m₀ Δ Γ k →
    CfgSimD ctx T call R Pg m₀ Δ Γ (.let d k)
  letLit : ∀ {rcOn ctx T call R} [NoKinds R] {Pg sl rt m₀ Δ Γ} (_ : CfgHypD rcOn ctx T call R Pg sl rt m₀)
    {d : LetDecl .impure} {k : Code .impure} {l : LitValue} {kk wd : Nat},
    d.value = .lit l → litUInt l = some (kk, wd) → rtyOf d.type = .ok (.u wd) →
    Γ d.fvarId = some (.u wd) → CfgSimD ctx T call R Pg m₀ Δ Γ k →
    CfgSimD ctx T call R Pg m₀ Δ Γ (.let d k)
  letUproj : ∀ {rcOn ctx T call R} [NoKinds R] {Pg sl rt m₀ Δ Γ} (_ : CfgHypD rcOn ctx T call R Pg sl rt m₀)
    {d : LetDecl .impure} {k : Code .impure} {i : Nat} {x : FVarId},
    d.value = .uproj i x → rtyOf d.type = .ok (.u 64) → Γ d.fvarId = some (.u 64) →
    CfgSimD ctx T call R Pg m₀ Δ Γ k → CfgSimD ctx T call R Pg m₀ Δ Γ (.let d k)
  letSproj : ∀ {rcOn ctx T call R} [NoKinds R] {Pg sl rt m₀ Δ Γ} (_ : CfgHypD rcOn ctx T call R Pg sl rt m₀)
    {d : LetDecl .impure} {k : Code .impure} {nn off : Nat} {x : FVarId} {wd : Nat},
    d.value = .sproj nn off x → rtyOf d.type = .ok (.u wd) → (wd = 8 ∨ wd = 16 ∨ wd = 32 ∨ wd = 64) →
    Γ d.fvarId = some (.u wd) → CfgSimD ctx T call R Pg m₀ Δ Γ k →
    CfgSimD ctx T call R Pg m₀ Δ Γ (.let d k)
  init : ∀ {rcOn ctx T call R} [NoKinds R] {Pg sl rt m₀ Δ Γ} (_ : CfgHypD rcOn ctx T call R Pg sl rt m₀)
    {d : LetDecl .impure} {c k : Code .impure} {i : CtorInfo} {args : Array (Arg .impure)},
    d.value = .ctor i args → i.cidx < 256 → i.size < 256 → ctorBytes i.size i.usize i.ssize < 2 ^ 64 →
    (i.size == 0 && i.usize == 0 && i.ssize == 0) = false → rtyOf d.type = .ok .obj →
    Γ d.fvarId = some .obj → (∀ a ∈ args.toList, ArgObjΓ Γ a) → InitChain R Γ d.fvarId i [] c k →
    CfgSimD ctx T call R Pg m₀ Δ Γ k → CfgSimD ctx T call R Pg m₀ Δ Γ (.let d c)
  letFapT : ∀ {rcOn ctx T call R} [NoKinds R] {Pg sl rt m₀ Δ Γ} (_ : CfgHypD rcOn ctx T call R Pg sl rt m₀)
    {d : LetDecl .impure} {k : Code .impure} {f : Name} {args : Array (Arg .impure)}
    {dd : Decl .impure} {ps : List RTy} {rt' : RTy},
    d.value = .fap f args → FSig Pg f dd ps rt' → args.size = ps.length →
    (∀ p ∈ args.toList.zip ps, ArgTyΓ Γ p.1 p.2) → rtyOf d.type = .ok rt' →
    Γ d.fvarId = some rt' → (∀ s pps, sl = some (s, pps) → f ≠ s) →
    CfgSimD ctx T call R Pg m₀ Δ Γ k → CfgSimD ctx T call R Pg m₀ Δ Γ (.let d k)
  inc : ∀ {rcOn ctx T call R} [NoKinds R] {Pg sl rt m₀ Δ Γ} (_ : CfgHypD rcOn ctx T call R Pg sl rt m₀)
    {x : FVarId} {N : Nat} {c p : Bool} {k : Code .impure} {hh : Purity.impure = .impure},
    rcOn = true → Γ x = some .obj → (!c && p) = false → CfgSimD ctx T call R Pg m₀ Δ Γ k →
    CfgSimD ctx T call R Pg m₀ Δ Γ (.inc x N c p k hh)
  dec : ∀ {rcOn ctx T call R} [NoKinds R] {Pg sl rt m₀ Δ Γ} (_ : CfgHypD rcOn ctx T call R Pg sl rt m₀)
    {x : FVarId} {N : Nat} {c p : Bool} {o : Option Nat} {k : Code .impure}
    {hh : Purity.impure = .impure},
    rcOn = true → Γ x = some .obj → CfgSimD ctx T call R Pg m₀ Δ Γ k →
    CfgSimD ctx T call R Pg m₀ Δ Γ (.dec x N c p o k hh)
  cases : ∀ {rcOn ctx T call R} [NoKinds R] {Pg sl rt m₀ Δ Γ} (_ : CfgHypD rcOn ctx T call R Pg sl rt m₀)
    {cs : Cases .impure},
    Γ cs.discr = some .obj → cs.typeName ∉ scalarTypeNames →
    (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 250) →
    (∀ (j : Nat) (h : j < cs.alts.size), CfgSimD ctx T call R Pg m₀ Δ Γ cs.alts[j].getCode) →
    CfgSimD ctx T call R Pg m₀ Δ Γ (.cases cs)
  casesU : ∀ {rcOn ctx T call R} [NoKinds R] {Pg sl rt m₀ Δ Γ} (_ : CfgHypD rcOn ctx T call R Pg sl rt m₀)
    {cs : Cases .impure} {wd : Nat},
    Γ cs.discr = some (.u wd) → cs.typeName ∈ scalarTypeNames →
    (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ wd) →
    (∀ (j : Nat) (h : j < cs.alts.size), CfgSimD ctx T call R Pg m₀ Δ Γ cs.alts[j].getCode) →
    CfgSimD ctx T call R Pg m₀ Δ Γ (.cases cs)

/-- **The divergence simulation from its open case lemmas**: induction on `CodeOKB`, the cases
`return`, `unreachable`, `jmp`, `jp` and the self tail call proved (`DivCases/Cases.lean`). -/
theorem sim_cfg_div_of (O : DivCasesOpen) : SimCfgDivStatement := by
  intro rcOn ctx T call R _ Pg sl rt m₀ H Δ Γ c hc
  induction hc with
  | inc x N c p k hh hon hx hm _ ih => exact O.inc H hon hx hm ih
  | dec x N c p o k hh hon hx _ ih => exact O.dec H hon hx ih
  | ret x hx => exact sim_div_case_ret H hx
  | jmp j args hargs => exact sim_div_case_jmp hargs
  | unreach e => exact sim_div_case_unreach H e
  | jp d k ps hps hΔ hΓp _ _ ihb ihk => exact sim_div_case_jp hps hΔ hΓp ihb ihk
  | cases cs hΓd hnS hw _ ih => exact O.cases H hΓd hnS hw ih
  | «let» d k hv hla hty hΓx _ ih => exact O.let H hv hla hty hΓx ih
  | letLit d k l kk wd hval hlit hty hΓx _ ih => exact O.letLit H hval hlit hty hΓx ih
  | letUproj d k i x hval hty hΓx _ ih => exact O.letUproj H hval hty hΓx ih
  | letSproj d k nn off x wd hval hty hw8 hΓx _ ih => exact O.letSproj H hval hty hw8 hΓx ih
  | casesU cs wd hΓd hS hw _ ih => exact O.casesU H hΓd hS hw ih
  | init d c k i args hval h1 h2 h3 h4 hty hΓx hargs hch _ ih =>
    exact O.init H hval h1 h2 h3 h4 hty hΓx hargs hch ih
  | letFapT d k f args dd ps rt' hval hsig hn hargs hty hΓx hfne _ ih =>
    exact O.letFapT H hval hsig hn hargs hty hΓx hfne ih
  | letSelf d s ps args hsl' hval hn hargs => exact sim_div_case_self H hsl' hval hn hargs

end PureVeir.Proof
