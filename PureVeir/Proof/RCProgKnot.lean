module

public import PureVeir.Proof.RCCloN
public import PureVeir.Proof.RCAppN
public import PureVeir.Proof.RCKnotJ
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The knot for a whole program with closures

The owned-only group lemma `callSpecC_knot_groupJ` gives `CallSpecC` at every level of the knot for a
group of declarations whose bodies are in `RCFragJ` under the group's specifications. With
closures, a body may also apply closures (`RCFragJ.app`, `RCFragJ.appN`), under `ApplySpecC` for
`pg_apply_1`; `pg_apply_1` calls the companions `g._clo`, which call the declarations `g`. This
file closes that cycle for every program:

* `PapPre Cs ar Pre`, `PapBudget ar Bf`: the precondition and budget of `pg_apply_1` on the
  closures `pap g us` of the declarations `g ∈ Cs` of the program (`us.length < ar g`; when the
  application saturates, the precondition of `g` on the arguments).
* `applySpecC_prog_succ`: `ApplySpecC` for those closures at level `n + 1` of the knot from
  `CloSpecNC` of every `g ∈ Cs` at level `n`, combining the three paths of `pg_apply_1`
  (`applySpecC_pap`, `applySpecC_clo1`, `applySpecC_cloN`).
* `callSpecC_knot_groupJA`: the group lemma with an additional property `Ax` of the oracle that
  the derivations may use, established at each level from the specifications at the levels below.
* `callSpecC_knot_prog`: **the knot for a whole program**: every declaration of the group `gs`
  satisfies `CallSpecC` at every level of a knot holding the compiled declarations, the companions
  `cloLitN` of the declarations `Cs` whose closures the program builds, and the emitted
  `pg_apply_1`. No hypothesis on unknown code remains: the hypotheses are the compilations and
  the knot's entries, the runtime context's arities and companion symbols, and the derivations of
  the bodies (`KnotDeclJA`, from the pass: `knotDeclJA_of_src`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Specifications of `pg_apply_1` by cases -/

/-- **`ApplySpecC` from specifications by cases**: when every closure and argument satisfying `P`
    satisfy the precondition of some specification whose budget is at most `Bf` there. -/
theorem ApplySpecC.of_local {R : RtCtx} {Pg : IProg} {Bf : IVal → IVal → Nat}
    {P : IVal → IVal → Prop}
    (h : ∀ vc vx, P vc vx → ∃ (Bf₀ : IVal → IVal → Nat) (Pre₀ : IVal → IVal → Prop),
      ApplySpecC R Pg call Bf₀ Pre₀ ∧ Pre₀ vc vx ∧ Bf₀ vc vx ≤ Bf vc vx) :
    ApplySpecC R Pg call Bf P := by
  refine ⟨fun U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre => ?_⟩
  obtain ⟨Bf₀, Pre₀, hs, hp, hle⟩ := h vc vx hpre
  refine (hs.spec U G c x Tx vc vx (k + (Bf vc vx - Bf₀ vc vx)) m m₀ D hv hinv hgl hrc hrx hc hx hch
    hcl (by omega) hp).mono ?_
  rintro r ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'⟩
  exact ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', by omega⟩

/-- The one-word case of `CloSpecNC` is `CloSpec1C`. -/
theorem cloSpec1C_of_NC {R : RtCtx} {Pg : IProg} {f : Name} {Bf : List IVal → Nat}
    {Pre : List IVal → Prop} (h : CloSpecNC R Pg call f 1 Bf Pre) :
    CloSpec1C R Pg call f (fun vx => Bf [vx]) (fun vx => Pre [vx]) :=
  ⟨fun U G Ap x Tx vx k m m₀ D hv hinv hgl hlive hbytes hrx hx hch hcl hbud hpre =>
    h.spec U G Ap [x] Tx [vx] k m m₀ D hv hinv hgl rfl rfl (by simpa using hlive)
      (fun i hi j hj => by
        have : i = 0 := by simp at hi; omega
        subst this; simpa using hbytes j hj)
      (fun j h1 h2 => by
        have : j = 0 := by simp at h1; omega
        subst this; simpa using hrx)
      (by simpa using hx) hch hcl hbud hpre⟩

/-! ## The closures of a program -/

/-- **The precondition of `pg_apply_1` on the closures of a program**: the closure is
    `pap g us` for a declaration `g ∈ Cs` with fewer than `ar g` captured values, and when the
    application saturates `g`, its precondition holds on the arguments. -/
def PapPre (Cs : List Name) (ar : Name → Nat) (Pre : Name → List IVal → Prop) (vc vx : IVal) :
    Prop :=
  ∃ g ∈ Cs, ∃ us, vc = .pap g us ∧ us.length < ar g ∧ (us.length + 1 = ar g → Pre g (us ++ [vx]))

/-- **The budget of `pg_apply_1` on the closures of a program**: the captured values for a
    partial application; the budget of the declaration and one per captured value when the
    application saturates. -/
def PapBudget (ar : Name → Nat) (Bf : Name → List IVal → Nat) (vc vx : IVal) : Nat :=
  match vc with
  | .pap g us => if us.length + 1 < ar g then us.length else Bf g (us ++ [vx]) + us.length
  | _ => 0

/-- **`ApplySpecC` for the closures of a program, at one level**: an oracle `call'` whose
    `pg_apply_1` runs the emitted `applyRCLit` over `call` satisfies `ApplySpecC` for every
    closure `pap g us` of a declaration `g ∈ Cs` (`PapPre`, `PapBudget`) when `call` satisfies
    `CloSpecNC` of every `g ∈ Cs` with `ar g` words: the partial path, the saturating path without
    captured values, and the saturating path with captured values. -/
theorem applySpecC_prog {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (halloc : ∀ args m, call (sym "pg_alloc") args m = pgAlloc args m)
    {call' : CallOracle} {F : Nat}
    (happ : ∀ args m, call' (sym "pg_apply_1") args m = runFuncCFG T call F applyRCLit args m)
    {R : RtCtx} {Pg : IProg} {Cs : List Name} {ar : Name → Nat} {Bf : Name → List IVal → Nat}
    {Pre : Name → List IVal → Prop}
    (har : ∀ g ∈ Cs, R.arity g = ar g) (hPar : ∀ g ∈ Cs, Pg.arity? g = some (ar g))
    (hbig : ∀ g ∈ Cs, ar g < 8190)
    (hclo : ∀ g ∈ Cs, CloSpecNC R Pg call g (ar g) (Bf g) (Pre g)) :
    ApplySpecC R Pg call' (PapBudget ar Bf) (PapPre Cs ar Pre) := by
  refine ApplySpecC.of_local fun vc vx hp => ?_
  obtain ⟨g, hg, us, rfl, hlt, hsat⟩ := hp
  by_cases hpart : us.length + 1 < ar g
  · refine ⟨fun _ _ => us.length, fun vc _ => ∃ us', vc = .pap g us' ∧ us'.length = us.length,
      applySpecC_pap hT8 hT hT16 hTp fi hinc hdec hfree halloc happ
        (by have := hbig g hg; omega) (har g hg) (hPar g hg) hpart, ⟨us, rfl, rfl⟩, ?_⟩
    simp [PapBudget, hpart]
  · have hs : us.length + 1 = ar g := by omega
    have hpre := hsat hs
    have hle : PapBudget ar Bf (.pap g us) vx = Bf g (us ++ [vx]) + us.length := by
      simp [PapBudget, hpart]
    cases hus : us with
    | nil =>
      subst hus
      have h1 : ar g = 1 := by simpa using hs.symm
      have hspec := hclo g hg
      rw [h1] at hspec
      refine ⟨fun _ vx => Bf g [vx], fun vc vx => vc = .pap g [] ∧ Pre g [vx],
        applySpecC_clo1 hT8 hT hT16 hTp fi hdec hfree happ (by rw [har g hg, h1])
          (by rw [hPar g hg, h1]) (cloSpec1C_of_NC hspec), ⟨rfl, by simpa using hpre⟩, ?_⟩
      rw [hle]; simp
    | cons u us' =>
      subst hus
      have hspec := hclo g hg
      rw [← hs] at hspec
      refine ⟨cloBudget (Bf g), fun vc vx => ∃ us'', vc = .pap g us'' ∧ us''.length = (u :: us').length ∧
          Pre g (us'' ++ [vx]),
        applySpecC_cloN hT8 hT hT16 hTp fi hinc hdec hfree happ (by simp)
          (by have := hbig g hg; omega) (by rw [har g hg, hs]) (by rw [hPar g hg, hs]) hspec,
        ⟨u :: us', rfl, rfl, hpre⟩, ?_⟩
      rw [hle]; simp [cloBudget]

/-! ## The levels of the knot -/

/-- `CloSpecNC` at level `0` of the knot (it fails at every companion symbol). -/
theorem cloSpecNC_knot_zero [OvfRt] {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {R : RtCtx} {Pg : IProg}
    {f : Name} {n : Nat} {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hs1 : R.cloSym f ≠ sym "pg_inc") (hs2 : R.cloSym f ≠ sym "pg_dec")
    (hs3 : R.cloSym f ≠ sym "pg_free") (hs4 : R.cloSym f ≠ sym "pg_alloc") :
    CloSpecNC R Pg (knotRC T fi fns 0) f n Bf Pre :=
  ⟨fun _ _ _ _ _ _ _ m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨none, knotRC_zero_fn hs1 hs2 hs3 hs4 _ m⟩⟩

/-- `CloSpecNC` at level `k + 1` of the knot from `CallSpecC` at level `k`, when the knot holds the
    companion `cloLitN` at `f`'s companion symbol. -/
theorem cloSpecNC_knot_succ [OvfRt] {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {R : RtCtx} {Pg : IProg} {f : Name} {n : Nat}
    {Bf : List IVal → Nat} {Pre : List IVal → Prop} {s : ByteArray} {Fw : Nat} (hn : 0 < n)
    (hfw : fns.find? (fun q => q.1 == R.cloSym f) = some (s, Fw, cloLitN (mangle (nameStr f)) n))
    (hs1 : R.cloSym f ≠ sym "pg_inc") (hs2 : R.cloSym f ≠ sym "pg_dec")
    (hs3 : R.cloSym f ≠ sym "pg_free") (hs4 : R.cloSym f ≠ sym "pg_alloc") {k : Nat}
    (hcs : CallSpecC R Pg (knotRC T fi fns k) f n Bf Pre) :
    CloSpecNC R Pg (knotRC T fi fns (k + 1)) f n Bf Pre := by
  refine cloSpecNC_of_callSpecC hTp (Fw := Fw) hn (fun a m => ?_) hcs
  show rcLim T fi [] _ (R.cloSym f) a m = _
  rw [rcLim_other hs1 hs2 hs3 hs4]
  simp only [hfw]

/-! ## The chain precondition for the closures of a program -/

/-- **The chain precondition of `appN` for a closure of the program**: a closure `pap g us` of a
    declaration `g ∈ Cs` applied to `vs` with `us.length + vs.length ≤ ar g` (no
    over-application) satisfies `ChainC` for the program's `pg_apply_1` specification: every step
    but the last is a partial application (the closure grows by one value), and the last one
    saturates `g` when `us.length + vs.length = ar g`, under `g`'s precondition on all the values.
    The per-step budget `A` is at least `g`'s budget plus the captured values of the last step
    (`ar g - 1`), and `ar g ≤ A + 1`. -/
theorem chainC_prog {Pg : IProg} {Cs : List Name} {ar : Name → Nat} {Bf : Name → List IVal → Nat}
    {Pre : Name → List IVal → Prop} {A : Nat} {g : Name} (hg : g ∈ Cs)
    (hPar : Pg.arity? g = some (ar g)) (hA1 : ar g ≤ A + 1) :
    ∀ (vs us : List IVal), us.length + vs.length ≤ ar g →
      (us.length + vs.length = ar g → Pre g (us ++ vs) ∧ Bf g (us ++ vs) + ar g ≤ A + 1) →
      ChainC Pg (PapBudget ar Bf) (PapPre Cs ar Pre) A (.pap g us) vs
  | [], _, _, _ => trivial
  | x :: vs, us, hle, hsat => by
    simp only [List.length_cons] at hle
    refine ⟨⟨g, hg, us, rfl, by omega, fun h1 => ?_⟩, ?_, fun w ⟨n, hn⟩ _ => ?_⟩
    · have hvs : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hvs
      exact (hsat (by simp; omega)).1
    · by_cases hp : us.length + 1 < ar g
      · simp only [PapBudget, hp, ite_true]; omega
      · have hvs : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hvs
        simp only [PapBudget, hp, ite_false]
        have := (hsat (by simp; omega)).2
        omega
    · by_cases hp : us.length + 1 < ar g
      · have hw : w = .pap g (us ++ [x]) := by
          cases n with
          | zero => simp [applyVal] at hn
          | succ n =>
            rw [applyVal_pap_partial (n := n) (v := x) hPar hp] at hn
            exact (Res.ok.inj hn).symm
        subst hw
        exact chainC_prog hg hPar hA1 vs (us ++ [x]) (by simp; omega)
          fun h => by simpa using hsat (by simp at h ⊢; omega)
      · have hvs : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hvs
        trivial

/-! ## The group lemma with a property of the oracle -/

/-- A declaration of a group `gs` for the knot (as `KnotDeclJ`), whose derivation may use, besides
    the specifications of the group, a property `Ax` of the oracle (for closures: `ApplySpecC`). -/
def KnotDeclJA (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (N : Bool)
    (fns : List (ByteArray × Nat × MFunc)) (gs : List Name) (ar : Name → Nat)
    (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop) (Ax : CallOracle → Prop)
    (g : Name) : Prop :=
  ∃ (fd : Decl .impure) (fn : MFunc) (body : Code .impure) (tys : List RTy) (ms ms' : ModState)
    (fuel : Nat),
    Pg.decl? g = some fd ∧ fd.value = .code body ∧
    fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys ∧ (∀ t ∈ tys, t = .obj) ∧
    rtyOf fd.type = .ok .obj ∧ hasSelfTail fd.name body = false ∧ (declParams fd).Nodup ∧
    Compiler.compileDecl Pg ms fd N = .ok (fn, ms') ∧
    fns.find? (fun q => q.1 == sym (mangle (nameStr g))) = some (sym (mangle (nameStr g)), fuel, fn) ∧
    sym (mangle (nameStr g)) ≠ sym "pg_inc" ∧ sym (mangle (nameStr g)) ≠ sym "pg_dec" ∧
    sym (mangle (nameStr g)) ≠ sym "pg_free" ∧ sym (mangle (nameStr g)) ≠ sym "pg_alloc" ∧
    fd.params.size = ar g ∧
    ∀ c : CallOracle, (∀ g' ∈ gs, CallSpecC R Pg c g' (ar g') (Bf g') (Pre g')) → Ax c →
      ∀ (Tx : List Nat) (vs : List IVal), vs.length = fd.params.size →
        (∀ v ∈ vs, IVal.FirstClass v) → Pre g vs → ∀ k,
        RCFragJ R Pg c Tx [] { vars := foldVars (fd.params.toList.zip
          (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
          (bindParams [] (declParams fd) vs) (declParams fd) [] (Bf g vs) body

/-- The owned-only `KnotDeclJ` is the case of `KnotDeclJA` whose derivation does not use `Ax`. -/
theorem KnotDeclJ.toA {R : RtCtx} {Pg : IProg} {N : Bool} {fns : List (ByteArray × Nat × MFunc)}
    {gs : List Name} {ar : Name → Nat} {Bf : Name → List IVal → Nat} {Pre : Name → List IVal → Prop}
    {g : Name} (h : KnotDeclJ T R Pg N fns gs ar Bf Pre g) (Ax : CallOracle → Prop) :
    KnotDeclJA T R Pg N fns gs ar Bf Pre Ax g := by
  obtain ⟨fd, fn, body, tys, ms, ms', fuel, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    hF⟩ := h
  exact ⟨fd, fn, body, tys, ms, ms', fuel, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    fun c hc _ => hF c hc⟩

/-- **The group lemma with a property of the oracle**: as `callSpecC_knot_groupJ`, for derivations
    that use `Ax` of the oracle, when `Ax` holds at each level of the knot given the group's
    specifications at the levels below. -/
theorem callSpecC_knot_groupJA [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} (fns : List (ByteArray × Nat × MFunc)) (gs : List Name)
    (ar : Name → Nat) (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop)
    (Ax : CallOracle → Prop) (hN : N = false)
    (hK : ∀ g ∈ gs, KnotDeclJA T R Pg N fns gs ar Bf Pre Ax g)
    (hAx : ∀ n, (∀ m < n, ∀ g ∈ gs, CallSpecC R Pg (knotRC T fi fns m) g (ar g) (Bf g) (Pre g)) →
      Ax (knotRC T fi fns n)) :
    ∀ n, ∀ g ∈ gs, CallSpecC R Pg (knotRC T fi fns n) g (ar g) (Bf g) (Pre g) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      intro g hg
      obtain ⟨fd, fn, body, tys, ms, ms', fuel, -, -, -, -, -, -, -, -, -, hn1, hn2, hn3, hn4, -, -⟩ :=
        hK g hg
      exact ⟨fun U G as Tx vs k m m₀ D _ _ _ _ _ _ _ _ _ _ _ => by
        rw [knotRC_zero_fn hn1 hn2 hn3 hn4]; exact .inl ⟨none, rfl⟩⟩
    | succ n =>
      intro g hg
      obtain ⟨fd, fn, body, tys, ms, ms', fuel, hd, hbody, htys, hobj, hr, hself, hnd, hc, hf, hn1, hn2,
        hn3, hn4, har, hF⟩ := hK g hg
      obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi fns n
      rw [← har]
      exact callSpecC_of_declJ (call := knotRC T fi fns n) hT8 hT hT16 hT64 hTp fi hi hde hfr hal hd hbody
        htys hobj hr hself hnd hc hN (fun a m => knotRC_succ_fn hn1 hn2 hn3 hn4 hf a m)
        (hF _ (ih n (Nat.lt_succ_self n)) (hAx n fun m hm => ih m (by omega)))

/-! ## The knot for a whole program -/

/-- **The companions of a program in the knot, level by level**: for every `g ∈ Cs`, `CallSpecC`
    of `g` at level `k` gives `CloSpecNC` of `g` at level `k + 1` (the knot's companion entry calls
    `g` one level down). It holds for the companion literal `cloLitN` (`cloStep_lit`) and for the
    output of `compileClo` (`cloStep_compileClo`). -/
def CloStep [OvfRt] (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (fi : Nat)
    (fns : List (ByteArray × Nat × MFunc)) (Cs : List Name) (ar : Name → Nat)
    (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop) : Prop :=
  ∀ g ∈ Cs, ∀ k, CallSpecC R Pg (knotRC T fi fns k) g (ar g) (Bf g) (Pre g) →
    CloSpecNC R Pg (knotRC T fi fns (k + 1)) g (ar g) (Bf g) (Pre g)

/-- `CloStep` for a knot holding the literal `cloLitN` at each companion symbol. -/
theorem cloStep_lit [OvfRt] {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) {fi : Nat}
    {fns : List (ByteArray × Nat × MFunc)} {R : RtCtx} {Pg : IProg} {Cs : List Name} {ar : Name → Nat}
    {Bf : Name → List IVal → Nat} {Pre : Name → List IVal → Prop}
    (hclo : ∀ g ∈ Cs, ∃ s' Fw, fns.find? (fun q => q.1 == R.cloSym g) =
      some (s', Fw, cloLitN (mangle (nameStr g)) (ar g)))
    (hcs : ∀ g ∈ Cs, R.cloSym g ≠ sym "pg_inc" ∧ R.cloSym g ≠ sym "pg_dec" ∧
      R.cloSym g ≠ sym "pg_free" ∧ R.cloSym g ≠ sym "pg_alloc")
    (hpos : ∀ g ∈ Cs, 0 < ar g) : CloStep T R Pg fi fns Cs ar Bf Pre := by
  intro g hg k hk
  obtain ⟨h1, h2, h3, h4⟩ := hcs g hg
  obtain ⟨s', Fw, hfw⟩ := hclo g hg
  exact cloSpecNC_knot_succ hTp (hpos g hg) hfw h1 h2 h3 h4 hk

/-- **The knot for a whole program with closures**, for any companions satisfying `CloStep`: a
    group `gs` of declarations (each compiled and listed in `fns`, with its derivation under the
    group's specifications and `ApplySpecC` for the program's closures), `Cs ⊆ gs` the
    declarations whose closures the program builds, and the emitted `pg_apply_1` listed in `fns`:
    every declaration of the group satisfies `CallSpecC` at every level of the knot. -/
theorem callSpecC_knot_progS [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} (fns : List (ByteArray × Nat × MFunc)) (gs Cs : List Name)
    (ar : Name → Nat) (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop) (hN : N = false)
    (hK : ∀ g ∈ gs, KnotDeclJA T R Pg N fns gs ar Bf Pre
      (fun c => ApplySpecC R Pg c (PapBudget ar Bf) (PapPre Cs ar Pre)) g)
    (hCs : ∀ g ∈ Cs, g ∈ gs)
    {s : ByteArray} {F : Nat}
    (hfa : fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit))
    (hstep : CloStep T R Pg fi fns Cs ar Bf Pre)
    (hcs : ∀ g ∈ Cs, R.cloSym g ≠ sym "pg_inc" ∧ R.cloSym g ≠ sym "pg_dec" ∧
      R.cloSym g ≠ sym "pg_free" ∧ R.cloSym g ≠ sym "pg_alloc")
    (har : ∀ g ∈ Cs, R.arity g = ar g) (hbig : ∀ g ∈ Cs, ar g < 8190) :
    (∀ n, ∀ g ∈ gs, CallSpecC R Pg (knotRC T fi fns n) g (ar g) (Bf g) (Pre g)) ∧
    ∀ n, ApplySpecC R Pg (knotRC T fi fns n) (PapBudget ar Bf) (PapPre Cs ar Pre) := by
  have hs1 : sym "pg_apply_1" ≠ sym "pg_inc" := sym_ne (by decide)
  have hs2 : sym "pg_apply_1" ≠ sym "pg_dec" := sym_ne (by decide)
  have hs3 : sym "pg_apply_1" ≠ sym "pg_free" := sym_ne (by decide)
  have hs4 : sym "pg_apply_1" ≠ sym "pg_alloc" := sym_ne (by decide)
  have hPar : ∀ g ∈ Cs, Pg.arity? g = some (ar g) := by
    intro g hg
    obtain ⟨fd, -, -, -, -, -, -, hd, -, -, -, -, -, -, -, -, -, -, -, -, har', -⟩ := hK g (hCs g hg)
    simp [IProg.arity?, hd, har']
  -- `ApplySpecC` at level `n` from the specifications at the levels below
  have hA : ∀ n, (∀ m < n, ∀ g ∈ gs, CallSpecC R Pg (knotRC T fi fns m) g (ar g) (Bf g) (Pre g)) →
      ApplySpecC R Pg (knotRC T fi fns n) (PapBudget ar Bf) (PapPre Cs ar Pre) := by
    intro n hP
    cases n with
    | zero => exact applySpecC_of_fail fun a m => ⟨none, knotRC_zero_fn hs1 hs2 hs3 hs4 a m⟩
    | succ n =>
      obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi fns n
      refine applySpecC_prog hT8 hT hT16 hTp fi hi hde hfr hal (F := F) (fun a m => ?_) har hPar hbig
        fun g hg => ?_
      · show rcLim T fi [] _ (sym "pg_apply_1") a m = _
        rw [rcLim_other hs1 hs2 hs3 hs4]
        simp only [hfa]
      · obtain ⟨h1, h2, h3, h4⟩ := hcs g hg
        cases n with
        | zero => exact cloSpecNC_knot_zero h1 h2 h3 h4
        | succ k => exact hstep g hg k (hP k (by omega) g (hCs g hg))
  have hall := callSpecC_knot_groupJA hT8 hT hT16 hT64 hTp fi fns gs ar Bf Pre _ hN hK hA
  exact ⟨hall, fun n => hA n fun m _ => hall m⟩

/-- **The knot for a whole program with closures** (companions `cloLitN` listed in `fns`): every
    declaration of the group satisfies `CallSpecC` at every level of the knot. -/
theorem callSpecC_knot_prog [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} (fns : List (ByteArray × Nat × MFunc)) (gs Cs : List Name)
    (ar : Name → Nat) (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop) (hN : N = false)
    (hK : ∀ g ∈ gs, KnotDeclJA T R Pg N fns gs ar Bf Pre
      (fun c => ApplySpecC R Pg c (PapBudget ar Bf) (PapPre Cs ar Pre)) g)
    (hCs : ∀ g ∈ Cs, g ∈ gs)
    {s : ByteArray} {F : Nat}
    (hfa : fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit))
    (hclo : ∀ g ∈ Cs, ∃ s' Fw, fns.find? (fun q => q.1 == R.cloSym g) =
      some (s', Fw, cloLitN (mangle (nameStr g)) (ar g)))
    (hcs : ∀ g ∈ Cs, R.cloSym g ≠ sym "pg_inc" ∧ R.cloSym g ≠ sym "pg_dec" ∧
      R.cloSym g ≠ sym "pg_free" ∧ R.cloSym g ≠ sym "pg_alloc")
    (har : ∀ g ∈ Cs, R.arity g = ar g) (hpos : ∀ g ∈ Cs, 0 < ar g) (hbig : ∀ g ∈ Cs, ar g < 8190) :
    ∀ n, ∀ g ∈ gs, CallSpecC R Pg (knotRC T fi fns n) g (ar g) (Bf g) (Pre g) :=
  (callSpecC_knot_progS hT8 hT hT16 hT64 hTp fi fns gs Cs ar Bf Pre hN hK hCs hfa
    (cloStep_lit hTp hclo hcs hpos) hcs har hbig).1

/-- **`ApplySpecC` for the closures of the program at every level of the knot**, under the
    hypotheses of `callSpecC_knot_prog` (for the derivations of the bodies that apply closures). -/
theorem applySpecC_knot_prog [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} (fns : List (ByteArray × Nat × MFunc)) (gs Cs : List Name)
    (ar : Name → Nat) (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop) (hN : N = false)
    (hK : ∀ g ∈ gs, KnotDeclJA T R Pg N fns gs ar Bf Pre
      (fun c => ApplySpecC R Pg c (PapBudget ar Bf) (PapPre Cs ar Pre)) g)
    (hCs : ∀ g ∈ Cs, g ∈ gs)
    {s : ByteArray} {F : Nat}
    (hfa : fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit))
    (hclo : ∀ g ∈ Cs, ∃ s' Fw, fns.find? (fun q => q.1 == R.cloSym g) =
      some (s', Fw, cloLitN (mangle (nameStr g)) (ar g)))
    (hcs : ∀ g ∈ Cs, R.cloSym g ≠ sym "pg_inc" ∧ R.cloSym g ≠ sym "pg_dec" ∧
      R.cloSym g ≠ sym "pg_free" ∧ R.cloSym g ≠ sym "pg_alloc")
    (har : ∀ g ∈ Cs, R.arity g = ar g) (hpos : ∀ g ∈ Cs, 0 < ar g) (hbig : ∀ g ∈ Cs, ar g < 8190) :
    ∀ n, ApplySpecC R Pg (knotRC T fi fns n) (PapBudget ar Bf) (PapPre Cs ar Pre) :=
  (callSpecC_knot_progS hT8 hT hT16 hT64 hTp fi fns gs Cs ar Bf Pre hN hK hCs hfa
    (cloStep_lit hTp hclo hcs hpos) hcs har hbig).2

/-- **The group's hypothesis from the pass, with a property of the oracle**: as
    `knotDeclJ_of_src`, for source derivations `SrcLJ` that may use `Ax` of the oracle (for
    closures: `ApplySpecC` of the program's closures). -/
theorem knotDeclJA_of_src {R : RtCtx} {P : IProg} {N : Bool} {fns : List (ByteArray × Nat × MFunc)}
    {gs : List Name} {ar : Name → Nat} {Bf : Name → List IVal → Nat} {Pre : Name → List IVal → Prop}
    {Ax : CallOracle → Prop}
    {g : Name} {d : Decl .impure} {b : Code .impure} {tys : List RTy} {fn : MFunc}
    {ms ms' : ModState} {fuel : Nat}
    (hd : (RC.rcProg P true).decl? g = some (RC.rcDecl P d true)) (hb : d.value = .code b)
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys) (hobj : ∀ t ∈ tys, t = .obj)
    (hr : rtyOf d.type = .ok .obj) (hnd : (declParams d).Nodup)
    (hC : ∀ z ∈ declParams d, (RC.declCtx P d true).isObj z = true)
    (hfv : ∀ z ∈ RC.live (RC.declCtx P d true) b, z ∈ declParams d)
    (hself : hasSelfTail d.name (altTail (RC.declCtx P d true) (declParams d) b) = false)
    (hc : Compiler.compileDecl (RC.rcProg P true) ms (RC.rcDecl P d true) N = .ok (fn, ms'))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr g))) = some (sym (mangle (nameStr g)), fuel, fn))
    (hn1 : sym (mangle (nameStr g)) ≠ sym "pg_inc") (hn2 : sym (mangle (nameStr g)) ≠ sym "pg_dec")
    (hn3 : sym (mangle (nameStr g)) ≠ sym "pg_free") (hn4 : sym (mangle (nameStr g)) ≠ sym "pg_alloc")
    (har : d.params.size = ar g)
    (hS : ∀ c : CallOracle, (∀ g' ∈ gs, CallSpecC R (RC.rcProg P true) c g' (ar g') (Bf g') (Pre g')) →
      Ax c → ∀ (vs : List IVal), vs.length = d.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre g vs →
      ∀ k, SrcLJ R (RC.rcProg P true) c (RC.declCtx P d true) [] (paramEnv d tys k)
        (bindParams [] (declParams d) vs) (Bf g vs) b) :
    KnotDeclJA T R (RC.rcProg P true) N fns gs ar Bf Pre Ax g := by
  have htl : tys.length = d.params.size := by
    simpa using mapM_rtyOf_length _ _ htys
  have e := rcDecl_eq (P := P) hb hC
  rw [e] at hd hc
  refine ⟨_, fn, altTail (RC.declCtx P d true) (declParams d) b, tys, ms, ms', fuel, hd, rfl, htys, hobj,
    hr, hself, hnd, hc, hf, hn1, hn2, hn3, hn4, har, ?_⟩
  intro c hspecs hax Tx vs hlen hfc hpre k
  exact rcDecl_fragJ (Tx := Tx) htl hobj hnd hC hfv (hS c hspecs hax vs hlen hfc hpre k)

/-- **A declaration of the program through the knot**: under the hypotheses of
    `callSpecC_knot_prog`, the function compiled for a declaration `g` of the group, run at any
    level of the knot on arguments each holding one reference, returns an address related to the
    λpure result of its body, holding one reference, with the counting invariant for the caller's
    references (as `compileDecl_knot_correctJ`). -/
theorem compileDecl_knot_prog [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} (fns : List (ByteArray × Nat × MFunc)) (gs Cs : List Name)
    (ar : Name → Nat) (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop) (hN : N = false)
    (hK : ∀ g ∈ gs, KnotDeclJA T R Pg N fns gs ar Bf Pre
      (fun c => ApplySpecC R Pg c (PapBudget ar Bf) (PapPre Cs ar Pre)) g)
    (hCs : ∀ g ∈ Cs, g ∈ gs)
    {s : ByteArray} {F : Nat}
    (hfa : fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit))
    (hclo : ∀ g ∈ Cs, ∃ s' Fw, fns.find? (fun q => q.1 == R.cloSym g) =
      some (s', Fw, cloLitN (mangle (nameStr g)) (ar g)))
    (hcs : ∀ g ∈ Cs, R.cloSym g ≠ sym "pg_inc" ∧ R.cloSym g ≠ sym "pg_dec" ∧
      R.cloSym g ≠ sym "pg_free" ∧ R.cloSym g ≠ sym "pg_alloc")
    (har : ∀ g ∈ Cs, R.arity g = ar g) (hpos : ∀ g ∈ Cs, 0 < ar g) (hbig : ∀ g ∈ Cs, ar g < 8190)
    {g : Name} (hg : g ∈ gs) (n : Nat) {U : List CEnt} {Tx : List Nat} {vs : List IVal}
    {as : List Nat} (hlen : vs.length = ar g) (hlenA : as.length = ar g)
    (has : ∀ a ∈ as, a < 2 ^ 64)
    {m m₀ : MemoryState} {D : List Nat} {G : List CEnt}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx))
    {Bk : Nat} (hb : total G (as ++ Tx) + (Bf g vs + Bk) < 2 ^ 32) (hpre : Pre g vs) :
    OkOrFail (knotRC T fi fns (n + 1) (sym (mangle (nameStr g)))
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, callDecl Pg kf g vs = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧ RObj R m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + Bk < 2 ^ 32 :=
  (callSpecC_knot_prog hT8 hT hT16 hT64 hTp fi fns gs Cs ar Bf Pre hN hK hCs hfa hclo hcs har hpos hbig
    (n + 1) g hg).spec U G as Tx vs Bk m m₀ D hv hinv hgl (by omega) hlenA hrel has hch hcl hb hpre

end PureVeir.Proof
