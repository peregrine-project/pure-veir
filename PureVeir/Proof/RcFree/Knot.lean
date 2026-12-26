module

public import PureVeir.Proof.RcMain.KnotP
public import PureVeir.Proof.RcFree.Pass
public import PureVeir.Proof.RcFree.ApplyProg
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The knot of a whole program without leaks

The text of `RcMain/KnotP`, over the heap of `RcFree/Heap.lean`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle} [NumM] [LiveB] [NumRt]

/-- **`CallSpecC` from the declaration theorem**: a declaration `f` with code (object parameters,
    distinct, no self tail call), compiled by `compileDecl` to `fn` and called through an oracle
    that runs `fn`, whose body is in `RCFragL` with budget `Bf vs` for every input `vs` with
    `Pre vs`, satisfies `CallSpecC` with its arity, budget `Bf` and precondition `Pre`. The derivations of its body may use `CallSpecC` of
    other callees, so the specifications compose along a call graph without cycles (a recursive
    callee needs its own specification in its derivation, which this theorem does not give). -/
theorem callSpecC_of_declJ {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decM args m)
    (hfree : FreeOK call)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {ms ms' : ModState} {f : Name}
    {fd : Decl .impure}
    {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd) (hbody : fd.value = .code body)
    {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd N = .ok (fn, ms')) (hN : N = false) {fuel : Nat} {call' : CallOracle}
    (hfn : ∀ args m, call' (sym (mangle (nameStr f))) args m = runFuncCFG T call fuel fn args m)
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hF : ∀ (Tx : List Nat) (vs : List IVal), vs.length = fd.params.size →
      (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragJ R Pg call Tx [] { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (declParams fd) [] (Bf vs) body) :
    CallSpecC R Pg call' f fd.params.size Bf Pre := by
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hch hcl hbud hpre => ?_⟩
  rw [hfn]
  refine (compileDecl_cntJ_correct hT8 hT hT16 hT64 hTp fi hinc hdec hfree hcall hbody htys hobj hr hself hnd hc
    hN (hF Tx vs (by omega) (firstClass_of_rel hvl hrel) hpre) (by omega) hn has hv hinv hgl hrel hch hcl hbud
    fuel).mono ?_
  rintro r ⟨w, ⟨kf, hev⟩, rv, hr2, U', p, hp, hplt, m₀', D', G', hv', hinv', ⟨hrw, hext⟩, hch', hcl',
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

/-! ## The group lemma with a property of the oracle -/

/-- **What the derivations of a program may use of the oracle** besides the declarations'
    specifications: `ApplySpecC` for the closures of the declarations `Cs`, and `PrimSpecC` for the
    builtins `Bs`. -/
def ProgAx (R : RtCtx) (Pg : IProg) (Cs Bs : List Name) (ar : Name → Nat)
    (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop) (c : CallOracle) : Prop :=
  ApplySpecC R Pg c (PapBudget ar Bf) (PapPre Cs ar Pre) ∧
    ∀ f ∈ Bs, ∀ ps rt, PrimSig Pg f ps rt → PrimSpecC R Pg c f ps rt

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

/-- **The group lemma with a property of the oracle**: as `callSpecC_knot_groupJ`, for derivations
    that use `Ax` of the oracle, when `Ax` holds at each level of the knot given the group's
    specifications at the levels below. -/
theorem callSpecC_knot_groupJA {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg}
    (fns : List (ByteArray × Nat × MFunc)) (gs : List Name)
    (ar : Name → Nat) (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop)
    (Ax : CallOracle → Prop) (hN : N = false) (hnb : NoBig fns)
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
      obtain ⟨fd, fn, body, tys, ms, ms', fuel, -, -, -, -, -, -, -, -, hf, hn1, hn2, hn3, hn4, -, -⟩ :=
        hK g hg
      exact ⟨fun U G as Tx vs k m m₀ D _ _ _ _ _ _ _ _ _ _ _ => by
        rw [knotRC_zero_fn hn1 hn2 hn3 hn4 (hnb.ne hf)]; exact .inl ⟨none, rfl⟩⟩
    | succ n =>
      intro g hg
      obtain ⟨fd, fn, body, tys, ms, ms', fuel, hd, hbody, htys, hobj, hr, hself, hnd, hc, hf, hn1, hn2,
        hn3, hn4, har, hF⟩ := hK g hg
      obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi hnb n
      rw [← har]
      exact callSpecC_of_declJ (call := knotRC T fi fns n) hT8 hT hT16 hT64 hTp fi hi hde hfr hal hd hbody
        htys hobj hr hself hnd hc hN (fun a m => knotRC_succ_fn hn1 hn2 hn3 hn4 hf a m)
        (hF _ (ih n (Nat.lt_succ_self n)) (hAx n fun m hm => ih m (by omega)))

/-- **`ApplySpecC` at level `n` of the knot**, from the specifications of the declarations at the levels below, for
    `applyRCLit` and companions with `CloStep`. -/
theorem applySpecC_knotS {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {R : RtCtx} {Pg : IProg} (fns : List (ByteArray × Nat × MFunc)) (gs Cs : List Name)
    (ar : Name → Nat) (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop) (hnb : NoBig fns)
    (hPar : ∀ g ∈ Cs, Pg.arity? g = some (ar g)) (hCs : ∀ g ∈ Cs, g ∈ gs)
    (hfa : Cs ≠ [] → ∃ s F, fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit))
    (hstep : CloStep T R Pg fi fns Cs ar Bf Pre)
    (hcs : ∀ g ∈ Cs, R.cloSym g ≠ sym "pg_inc" ∧ R.cloSym g ≠ sym "pg_dec" ∧
      R.cloSym g ≠ sym "pg_free" ∧ R.cloSym g ≠ sym "pg_alloc" ∧
        (NumM.old = false → R.cloSym g ≠ sym "pg_free_big"))
    (har : ∀ g ∈ Cs, R.arity g = ar g) (hbig : ∀ g ∈ Cs, ar g < 8190) (n : Nat)
    (hP : ∀ m < n, ∀ g ∈ gs, CallSpecC R Pg (knotRC T fi fns m) g (ar g) (Bf g) (Pre g)) :
    ApplySpecC R Pg (knotRC T fi fns n) (PapBudget ar Bf) (PapPre Cs ar Pre) := by
  have hs1 : sym "pg_apply_1" ≠ sym "pg_inc" := sym_ne (by decide)
  have hs2 : sym "pg_apply_1" ≠ sym "pg_dec" := sym_ne (by decide)
  have hs3 : sym "pg_apply_1" ≠ sym "pg_free" := sym_ne (by decide)
  have hs4 : sym "pg_apply_1" ≠ sym "pg_alloc" := sym_ne (by decide)
  by_cases hC0 : Cs = []
  · exact ApplySpecC.of_local fun vc vx ⟨g, hg, _⟩ => by rw [hC0] at hg; cases hg
  obtain ⟨s, F, hfa⟩ := hfa hC0
  cases n with
  | zero => exact applySpecC_of_fail fun a m => ⟨none, knotRC_zero_fn hs1 hs2 hs3 hs4 (fun _ => sym_ne (by decide)) a m⟩
  | succ n =>
    obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi hnb n
    refine applySpecC_prog hT8 hT hT16 hTp fi hi hde hfr hal (F := F) (fun a m => ?_) har hPar hbig
      fun g hg => ?_
    · show rcLim T fi [] _ (sym "pg_apply_1") a m = _
      rw [rcLim_other hs1 hs2 hs3 hs4]
      simp only [hfa]
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hcs g hg
      cases n with
      | zero => exact cloSpecNC_knot_zero h1 h2 h3 h4 h5
      | succ k => exact hstep g hg k (hP k (by omega) g (hCs g hg))

/-- **The knot for a whole program with closures**, for any companions satisfying `CloStep`: a
    group `gs` of declarations (each compiled and listed in `fns`, with its derivation under the
    group's specifications and `ApplySpecC` for the program's closures), `Cs ⊆ gs` the
    declarations whose closures the program builds, and the emitted `pg_apply_1` listed in `fns`:
    every declaration of the group satisfies `CallSpecC` at every level of the knot. The builtins
    `Bs` of the program satisfy `PrimSpecC` at every level (`hprim`; `primSpecC_knot` in
    `PrimKnot.lean`). A program that builds no closure needs no `pg_apply_1`. -/
theorem callSpecC_knot_progS {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg}
    (fns : List (ByteArray × Nat × MFunc)) (gs Cs Bs : List Name)
    (ar : Name → Nat) (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop) (hN : N = false) (hnb : NoBig fns)
    (hK : ∀ g ∈ gs, KnotDeclJA T R Pg N fns gs ar Bf Pre (ProgAx R Pg Cs Bs ar Bf Pre) g)
    (hCs : ∀ g ∈ Cs, g ∈ gs)
    (hprim : ∀ n, ∀ f ∈ Bs, ∀ ps rt, PrimSig Pg f ps rt → PrimSpecC R Pg (knotRC T fi fns n) f ps rt)
    (hfa : Cs ≠ [] → ∃ s F, fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit))
    (hstep : CloStep T R Pg fi fns Cs ar Bf Pre)
    (hcs : ∀ g ∈ Cs, R.cloSym g ≠ sym "pg_inc" ∧ R.cloSym g ≠ sym "pg_dec" ∧
      R.cloSym g ≠ sym "pg_free" ∧ R.cloSym g ≠ sym "pg_alloc" ∧
        (NumM.old = false → R.cloSym g ≠ sym "pg_free_big"))
    (har : ∀ g ∈ Cs, R.arity g = ar g) (hbig : ∀ g ∈ Cs, ar g < 8190) :
    (∀ n, ∀ g ∈ gs, CallSpecC R Pg (knotRC T fi fns n) g (ar g) (Bf g) (Pre g)) ∧
    ∀ n, ApplySpecC R Pg (knotRC T fi fns n) (PapBudget ar Bf) (PapPre Cs ar Pre) := by
  have hPar : ∀ g ∈ Cs, Pg.arity? g = some (ar g) := by
    intro g hg
    obtain ⟨fd, -, -, -, -, -, -, hd, -, -, -, -, -, -, -, -, -, -, -, -, har', -⟩ := hK g (hCs g hg)
    simp [IProg.arity?, hd, har']
  have hA := applySpecC_knotS hT8 hT hT16 hTp fi fns gs Cs ar Bf Pre hnb hPar hCs hfa hstep hcs har hbig
  have hall := callSpecC_knot_groupJA hT8 hT hT16 hT64 hTp fi fns gs ar Bf Pre _ hN hnb hK
    fun n h => ⟨hA n h, hprim n⟩
  exact ⟨hall, fun n => hA n fun m _ => hall m⟩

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
end PureVeir.Proof.RcMain.Free
