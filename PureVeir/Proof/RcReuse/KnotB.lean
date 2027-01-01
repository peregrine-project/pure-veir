module

public import PureVeir.Proof.RcReuse.OwnDeriv
public import PureVeir.Proof.RcReuse.ApplyProg
public import PureVeir.Proof.RcReuse.ReuseD
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The knot of a whole program with borrowed parameters and reuse

The text of `RcBorrow/KnotB.lean` over the heap with tokens, with a property `Ex` of the oracle (the
specifications of the emitted functions of reset and reuse); with ownership flags `fl g` for every declaration `g`. The
declarations whose closures the program builds have all parameters owned (`hCfl`), so the companions
and `pg_apply_1` are used through the leak-freedom specifications without change.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle} [LiveB] [CntBound]

/-- **`CallSpecCB` from the declaration theorem**: a declaration `f` with code (object parameters,
    distinct, no self tail call) and flags `fl`, compiled to `fn` and called through an oracle that
    runs `fn`, whose body is in the fragment with the borrowed variables `Y` and budget `Bf vs` for
    every input `vs` with `Pre vs`. -/
theorem callSpecCB_of_declJ {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {N : Bool} {R : RtCtx} [NoKinds R] (hnat : R.nat = NatRep.none) {Pg : IProg} {ms ms' : ModState} {f : Name}
    {fd : Decl .impure}
    {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd) (hbody : fd.value = .code body)
    {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd N = .ok (fn, ms')) (hN : N = false) {fuel : Nat} {call' : CallOracle}
    (hfn : ∀ args m, call' (sym (mangle (nameStr f))) args m = runFuncCFG T call fuel fn args m)
    {Bf : List IVal → Nat} {Pre : List IVal → Prop} {fl : List Bool} {Y : List FVarId}
    (hfl : fl.length = fd.params.size)
    (hY : ∀ y ∈ Y, y ∈ declParams fd → y ∈ selF fl (declParams fd))
    (hF : ∀ (vs : List IVal), vs.length = fd.params.size →
      (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragJ R Pg call Y [] { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (selT fl (declParams fd)) [] [] [] (Bf vs) body) :
    CallSpecCB R Pg call' f fl Bf Pre := by
  refine ⟨fun K U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hbor hch hcl hbud hpre => ?_⟩
  rw [hfn]
  refine (compileDecl_cntJ_correct hnat hT8 hT hT16 hT64 hTp fi hinc hdec hfree hcall hbody htys hobj hr
    hself hnd hc hN (hF vs (by omega) (firstClass_of_rel hvl hrel) hpre) hY (by omega) (by omega) has hv
    hinv hgl hrel hbor hch hcl hbud fuel).mono ?_
  rintro r ⟨w, ⟨kf, hev⟩, rv, hr2, U', p, hp, hplt, m₀', D', G', K', hv', hinv', ⟨hrw, hext, rfl⟩, hch', hcl',
    hb', -⟩
  have hrw' : RObj R m₀' w p := by
    subst hp
    have e : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hplt)
    have h0 : RObj R m₀' w (UInt64.ofNat p).toNat := hrw
    rwa [e] at h0
  refine ⟨w, ⟨kf + 1, ?_⟩, hrw'.firstClass, p, by rw [hr2, hp], hplt, U', m₀', D', G', hv', hinv',
    hext, hrw', hch', hcl', hb'⟩
  have hsz : (fd.params.size == vs.length) = true := by simp; omega
  simp only [callDecl, hd, hbody, hsz, ite_true]
  exact hev

/-- **What the derivations of a program may use of the oracle** besides the declarations'
    specifications: `ApplySpecC` for the closures of `Cs`, `PrimSpecC` for the builtins `Bs`, and `Ex`. -/
def ProgAx (R : RtCtx) (Pg : IProg) (Cs Bs : List Name) (ar : Name → Nat)
    (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop) (Ex : CallOracle → Prop)
    (c : CallOracle) : Prop :=
  ApplySpecC R Pg c (PapBudget ar Bf) (PapPre Cs ar Pre) ∧
    (∀ f ∈ Bs, ∀ ps rt, PrimSig Pg f ps rt → PrimSpecC R Pg c f ps rt) ∧ Ex c

/-- A declaration of a group `gs` for the knot, with the flags `fl` of the group: as the leak-freedom
    `KnotDeclJA`, with a list `Y` of borrowed variables of the declaration. -/
def KnotDeclB (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (N : Bool)
    (fns : List (ByteArray × Nat × MFunc)) (gs : List Name) (ar : Name → Nat) (fl : Name → List Bool)
    (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop) (Ax : CallOracle → Prop)
    (g : Name) : Prop :=
  ∃ (fd : Decl .impure) (fn : MFunc) (body : Code .impure) (tys : List RTy) (ms ms' : ModState)
    (fuel : Nat) (Y : List FVarId),
    Pg.decl? g = some fd ∧ fd.value = .code body ∧
    fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys ∧ (∀ t ∈ tys, t = .obj) ∧
    rtyOf fd.type = .ok .obj ∧ hasSelfTail fd.name body = false ∧ (declParams fd).Nodup ∧
    Compiler.compileDecl Pg ms fd N = .ok (fn, ms') ∧
    fns.find? (fun q => q.1 == sym (mangle (nameStr g))) = some (sym (mangle (nameStr g)), fuel, fn) ∧
    sym (mangle (nameStr g)) ≠ sym "pg_inc" ∧ sym (mangle (nameStr g)) ≠ sym "pg_dec" ∧
    sym (mangle (nameStr g)) ≠ sym "pg_free" ∧ sym (mangle (nameStr g)) ≠ sym "pg_alloc" ∧
    fd.params.size = ar g ∧ (fl g).length = fd.params.size ∧
    (∀ y ∈ Y, y ∈ declParams fd → y ∈ selF (fl g) (declParams fd)) ∧
    ∀ c : CallOracle, (∀ g' ∈ gs, CallSpecCB R Pg c g' (fl g') (Bf g') (Pre g')) → Ax c →
      ∀ (vs : List IVal), vs.length = fd.params.size →
        (∀ v ∈ vs, IVal.FirstClass v) → Pre g vs → ∀ k,
        RCFragJ R Pg c Y [] { vars := foldVars (fd.params.toList.zip
          (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
          (bindParams [] (declParams fd) vs) (selT (fl g) (declParams fd)) [] [] [] (Bf g vs) body

/-- **The group lemma**: every declaration of the group satisfies its specification at every level
    of the knot, when `Ax` holds at each level given the specifications at the levels below. -/
theorem callSpecCB_knot_groupJA [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] (hnat : R.nat = NatRep.none) {Pg : IProg}
    (fns : List (ByteArray × Nat × MFunc)) (gs : List Name)
    (ar : Name → Nat) (fl : Name → List Bool) (Bf : Name → List IVal → Nat)
    (Pre : Name → List IVal → Prop) (Ax : CallOracle → Prop) (hN : N = false)
    (hK : ∀ g ∈ gs, KnotDeclB T R Pg N fns gs ar fl Bf Pre Ax g)
    (hAx : ∀ n, (∀ m < n, ∀ g ∈ gs, CallSpecCB R Pg (knotRC T fi fns m) g (fl g) (Bf g) (Pre g)) →
      Ax (knotRC T fi fns n)) :
    ∀ n, ∀ g ∈ gs, CallSpecCB R Pg (knotRC T fi fns n) g (fl g) (Bf g) (Pre g) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      intro g hg
      obtain ⟨fd, fn, body, tys, ms, ms', fuel, Y, -, -, -, -, -, -, -, -, -, hn1, hn2, hn3, hn4, -, -⟩ :=
        hK g hg
      exact ⟨fun K U G as Tx vs k m m₀ D _ _ _ _ _ _ _ _ _ _ _ _ => by
        rw [knotRC_zero_fn hn1 hn2 hn3 hn4]; exact .inl ⟨none, rfl⟩⟩
    | succ n =>
      intro g hg
      obtain ⟨fd, fn, body, tys, ms, ms', fuel, Y, hd, hbody, htys, hobj, hr, hself, hnd, hc, hf, hn1, hn2,
        hn3, hn4, har, hfl, hY, hF⟩ := hK g hg
      obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi fns n
      exact callSpecCB_of_declJ (call := knotRC T fi fns n) hT8 hT hT16 hT64 hTp fi hi hde hfr hal hnat hd
        hbody htys hobj hr hself hnd hc hN (fun a m => knotRC_succ_fn hn1 hn2 hn3 hn4 hf a m) hfl hY
        (hF _ (ih n (Nat.lt_succ_self n)) (hAx n fun m hm => ih m (by omega)))

variable {Ex : CallOracle → Prop}

/-- **The knot for a whole program with closures and borrowed parameters**: as the leak-freedom
    `callSpecC_knot_progS`. The declarations `Cs` whose closures the program builds have all
    parameters owned. -/
theorem callSpecCB_knot_progS [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] (hnat : R.nat = NatRep.none) {Pg : IProg}
    (fns : List (ByteArray × Nat × MFunc)) (gs Cs Bs : List Name)
    (ar : Name → Nat) (fl : Name → List Bool) (Bf : Name → List IVal → Nat)
    (Pre : Name → List IVal → Prop) (hN : N = false)
    (hK : ∀ g ∈ gs, KnotDeclB T R Pg N fns gs ar fl Bf Pre (ProgAx R Pg Cs Bs ar Bf Pre Ex) g)
    (hEx : ∀ n, Ex (knotRC T fi fns n))
    (hCs : ∀ g ∈ Cs, g ∈ gs) (hCfl : ∀ g ∈ Cs, fl g = List.replicate (ar g) true)
    (hprim : ∀ n, ∀ f ∈ Bs, ∀ ps rt, PrimSig Pg f ps rt → PrimSpecC R Pg (knotRC T fi fns n) f ps rt)
    (hfa : Cs ≠ [] → ∃ s F, fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit))
    (hstep : CloStep T R Pg fi fns Cs ar Bf Pre)
    (hcs : ∀ g ∈ Cs, R.cloSym g ≠ sym "pg_inc" ∧ R.cloSym g ≠ sym "pg_dec" ∧
      R.cloSym g ≠ sym "pg_free" ∧ R.cloSym g ≠ sym "pg_alloc")
    (har : ∀ g ∈ Cs, R.arity g = ar g) (hbig : ∀ g ∈ Cs, ar g < 8190) :
    ∀ n, ∀ g ∈ gs, CallSpecCB R Pg (knotRC T fi fns n) g (fl g) (Bf g) (Pre g) := by
  have hs1 : sym "pg_apply_1" ≠ sym "pg_inc" := sym_ne (by decide)
  have hs2 : sym "pg_apply_1" ≠ sym "pg_dec" := sym_ne (by decide)
  have hs3 : sym "pg_apply_1" ≠ sym "pg_free" := sym_ne (by decide)
  have hs4 : sym "pg_apply_1" ≠ sym "pg_alloc" := sym_ne (by decide)
  have hPar : ∀ g ∈ Cs, Pg.arity? g = some (ar g) := by
    intro g hg
    obtain ⟨fd, -, -, -, -, -, -, -, hd, -, -, -, -, -, -, -, -, -, -, -, -, har', -⟩ := hK g (hCs g hg)
    simp [IProg.arity?, hd, har']
  -- `ApplySpecC` at level `n` from the specifications at the levels below
  have hA : ∀ n, (∀ m < n, ∀ g ∈ gs, CallSpecCB R Pg (knotRC T fi fns m) g (fl g) (Bf g) (Pre g)) →
      ApplySpecC R Pg (knotRC T fi fns n) (PapBudget ar Bf) (PapPre Cs ar Pre) := by
    intro n hP
    by_cases hC0 : Cs = []
    · exact ApplySpecC.of_local fun vc vx ⟨g, hg, _⟩ => by rw [hC0] at hg; cases hg
    obtain ⟨s, F, hfa⟩ := hfa hC0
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
        | succ k =>
          refine hstep g hg k (CallSpecCB.toC ?_)
          rw [← hCfl g hg]; exact hP k (by omega) g (hCs g hg)
  exact callSpecCB_knot_groupJA hT8 hT hT16 hT64 hTp fi hnat fns gs ar fl Bf Pre _ hN hK
    fun n h => ⟨hA n h, hprim n, hEx n⟩

end PureVeir.Proof.RcMain.Live.Reu
