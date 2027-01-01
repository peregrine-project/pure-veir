module

public import PureVeir.Proof.RcFront.Join
public import PureVeir.Proof.RcFront.KnotW
public import PureVeir.Proof.RcMain.KnotP
public import PureVeir.Proof.RcFree.Knot
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The knot of a whole program with borrowed parameters, with number objects, in a world

The text of `RcBorrow/KnotB.lean` and of `Arena/Gap/BorRun.lean`, over the heap of `RcFree/Heap.lean`, for the knot
`knotB rt w` of the world `w` over the runtime `rt`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Bor

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Live.Bor (BorB)
open PureVeir.Proof.Arena (W padO NumB)

variable {T : MTy → TypeAttr} {call : CallOracle} [NumM] [LiveB]

/-- **`CallSpecCB` from the declaration theorem**: a declaration `f` with code (object parameters,
    distinct, no self tail call) and flags `fl`, compiled to `fn` and called through an oracle that
    runs `fn`, whose body is in the fragment with the borrowed variables `Y` and budget `Bf vs` for
    every input `vs` with `Pre vs`. -/
theorem callSpecCB_of_declJ {wo : W} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decM args m)
    (hfree : FreeOK call)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a (padO wo m))
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {ms ms' : ModState} {f : Name}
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
        (bindParams [] (declParams fd) vs) (selT fl (declParams fd)) [] (Bf vs) body) :
    CallSpecCB R Pg call' f fl Bf Pre := by
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hbor hch hcl hbud hpre => ?_⟩
  rw [hfn]
  refine (compileDecl_cntJ_correct hT8 hT hT16 hTp fi hinc hdec hfree hcall hbody htys hobj hr
    hself hnd hc hN (hF vs (by omega) (firstClass_of_rel hvl hrel) hpre) hY (by omega) (by omega) has hv
    hinv hgl hrel hbor hch hcl hbud fuel).mono ?_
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

/-- A declaration of a group `gs` for the knot, with the flags `fl` of the group: as the borrow-check `KnotDeclB`. -/
def KnotDeclB (R : RtCtx) (Pg : IProg) (N : Bool)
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
          (bindParams [] (declParams fd) vs) (selT (fl g) (declParams fd)) [] (Bf g vs) body

variable [NumB] {rt : CallOracle} {w : W}

/-- `CloSpecNC` at level `0` of the knot. -/
theorem cloSpecNC_knotB_zero {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {R : RtCtx} {Pg : IProg}
    {f : Name} {n : Nat} {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hs1 : R.cloSym f ≠ sym "pg_inc") (hs2 : R.cloSym f ≠ sym "pg_dec")
    (hs3 : R.cloSym f ≠ sym "pg_free") (hs4 : R.cloSym f ≠ sym "pg_alloc") :
    CloSpecNC R Pg (knotB rt w T fi fns 0) f n Bf Pre :=
  ⟨fun _ _ _ _ _ _ _ m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨none, knotB_zero_fn hs1 hs2 hs3 hs4 _ m⟩⟩

/-- `CloSpecNC` at level `k + 1` of the knot from `CallSpecC` at level `k`. -/
theorem cloSpecNC_knotB_succ {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {R : RtCtx} {Pg : IProg} {f : Name} {n : Nat}
    {Bf : List IVal → Nat} {Pre : List IVal → Prop} {s : ByteArray} {Fw : Nat} (hn : 0 < n)
    (hfw : fns.find? (fun q => q.1 == R.cloSym f) = some (s, Fw, cloLitN (mangle (nameStr f)) n))
    (hs1 : R.cloSym f ≠ sym "pg_inc") (hs2 : R.cloSym f ≠ sym "pg_dec")
    (hs3 : R.cloSym f ≠ sym "pg_free") (hs4 : R.cloSym f ≠ sym "pg_alloc")
    (hs5 : R.cloSym f ≠ sym "pg_apply_1") {k : Nat}
    (hcs : CallSpecC R Pg (knotB rt w T fi fns k) f n Bf Pre) :
    CloSpecNC R Pg (knotB rt w T fi fns (k + 1)) f n Bf Pre :=
  cloSpecNC_of_callSpecC hTp (Fw := Fw) hn (fun a m => knotB_succ_fn hs1 hs2 hs3 hs4 hs5 hfw a m) hcs

/-- **The group lemma**: every declaration of the group satisfies its specification at every level
    of the knot, when `Ax` holds at each level given the specifications at the levels below. -/
theorem callSpecCB_knot_groupJA [NoArr] (ho : NumM.old = false) (hal : NumM.al)
    (hFB : FreeBigOK (rt (sym "pg_free_big"))) {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg}
    (fns : List (ByteArray × Nat × MFunc)) (gs : List Name)
    (ar : Name → Nat) (fl : Name → List Bool) (Bf : Name → List IVal → Nat)
    (Pre : Name → List IVal → Prop) (Ax : CallOracle → Prop) (hN : N = false)
    (hnb : fns.find? (fun q => q.1 == sym "pg_free_big") = none)
    (hap : ∀ g ∈ gs, sym (mangle (nameStr g)) ≠ sym "pg_apply_1")
    (hK : ∀ g ∈ gs, KnotDeclB R Pg N fns gs ar fl Bf Pre Ax g)
    (hAx : ∀ n, (∀ m < n, ∀ g ∈ gs, CallSpecCB R Pg (knotB rt w T fi fns m) g (fl g) (Bf g) (Pre g)) →
      Ax (knotB rt w T fi fns n)) :
    ∀ n, ∀ g ∈ gs, CallSpecCB R Pg (knotB rt w T fi fns n) g (fl g) (Bf g) (Pre g) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      intro g hg
      obtain ⟨fd, fn, body, tys, ms, ms', fuel, Y, -, -, -, -, -, -, -, -, -, hn1, hn2, hn3, hn4, -, -⟩ :=
        hK g hg
      exact ⟨fun U G as Tx vs k m m₀ D _ _ _ _ _ _ _ _ _ _ _ _ => by
        rw [knotB_zero_fn hn1 hn2 hn3 hn4]; exact .inl ⟨none, rfl⟩⟩
    | succ n =>
      intro g hg
      obtain ⟨fd, fn, body, tys, ms, ms', fuel, Y, hd, hbody, htys, hobj, hr, hself, hnd, hc, hf, hn1, hn2,
        hn3, hn4, har, hfl, hY, hF⟩ := hK g hg
      obtain ⟨hi, hde, hfr, hall⟩ := knotB_rt (T := T) (fi := fi) (w := w) (decMode_new ho) (.inr hal) hFB hnb n
      exact callSpecCB_of_declJ (call := knotB rt w T fi fns n) hT8 hT hT16 hTp fi hi hde hfr hall hd
        hbody htys hobj hr hself hnd hc hN (fun a m => knotB_succ_fn hn1 hn2 hn3 hn4 (hap g hg) hf a m) hfl hY
        (hF _ (ih n (Nat.lt_succ_self n)) (hAx n fun m hm => ih m (by omega)))

/-- **`ApplySpecC` at level `n` of the knot** from the specifications at the levels below, for the closures `Cs` of a
    program, whose parameters are owned. -/
theorem applySpecC_knotB {gs : List Name} [NoArr] (ho : NumM.old = false) (hal : NumM.al)
    (hFB : FreeBigOK (rt (sym "pg_free_big"))) {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {R : RtCtx} {Pg : IProg} (fns : List (ByteArray × Nat × MFunc)) (Cs : List Name)
    (ar : Name → Nat) (fl : Name → List Bool) (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop)
    (hnb : fns.find? (fun q => q.1 == sym "pg_free_big") = none)
    (hPar : ∀ g ∈ Cs, Pg.arity? g = some (ar g))
    (hCs : ∀ g ∈ Cs, g ∈ gs) (hCfl : ∀ g ∈ Cs, fl g = List.replicate (ar g) true)
    (hfa : Cs ≠ [] → ∃ s F, fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit))
    (hclo : ∀ g ∈ Cs, ∃ s' Fw, fns.find? (fun q => q.1 == R.cloSym g) =
      some (s', Fw, cloLitN (mangle (nameStr g)) (ar g)))
    (hpos : ∀ g ∈ Cs, 0 < ar g) (hcs5 : ∀ g ∈ Cs, R.cloSym g ≠ sym "pg_apply_1")
    (hcs : ∀ g ∈ Cs, R.cloSym g ≠ sym "pg_inc" ∧ R.cloSym g ≠ sym "pg_dec" ∧
      R.cloSym g ≠ sym "pg_free" ∧ R.cloSym g ≠ sym "pg_alloc")
    (har : ∀ g ∈ Cs, R.arity g = ar g) (hbig : ∀ g ∈ Cs, ar g < 8190) (n : Nat)
    (hP : ∀ m < n, ∀ g ∈ gs, CallSpecCB R Pg (knotB rt w T fi fns m) g (fl g) (Bf g) (Pre g)) :
    ApplySpecC R Pg (knotB rt w T fi fns n) (PapBudget ar Bf) (PapPre Cs ar Pre) := by
  have hs1 : sym "pg_apply_1" ≠ sym "pg_inc" := sym_ne (by decide)
  have hs2 : sym "pg_apply_1" ≠ sym "pg_dec" := sym_ne (by decide)
  have hs3 : sym "pg_apply_1" ≠ sym "pg_free" := sym_ne (by decide)
  have hs4 : sym "pg_apply_1" ≠ sym "pg_alloc" := sym_ne (by decide)
  by_cases hC0 : Cs = []
  · exact ApplySpecC.of_local fun vc vx ⟨g, hg, _⟩ => by rw [hC0] at hg; cases hg
  obtain ⟨s, F, hfa⟩ := hfa hC0
  cases n with
  | zero => exact applySpecC_of_fail fun a m => ⟨none, knotB_zero_fn hs1 hs2 hs3 hs4 a m⟩
  | succ n =>
    obtain ⟨hi, hde, hfr, hall⟩ := knotB_rt (T := T) (fi := fi) (w := w) (decMode_new ho) (.inr hal) hFB hnb n
    refine applySpecC_prog hal hT8 hT hT16 hTp fi hi hde hfr hall (F := F)
      (fun a m => knotB_succ_app hfa a m) har hPar hbig fun g hg => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hcs g hg
    cases n with
    | zero => exact cloSpecNC_knotB_zero h1 h2 h3 h4
    | succ k =>
      haveI : BorB := ⟨[], [], []⟩
      obtain ⟨s', Fw, hfw⟩ := hclo g hg
      refine cloSpecNC_knotB_succ hTp (hpos g hg) hfw h1 h2 h3 h4 (hcs5 g hg) (CallSpecCB.toC ?_)
      rw [← hCfl g hg]; exact hP k (by omega) g (hCs g hg)

/-- **The knot for a whole program with closures and borrowed parameters**: as the leak-freedom
    `callSpecC_knot_progS`. The declarations `Cs` whose closures the program builds have all
    parameters owned. -/
theorem callSpecCB_knot_progS [NoArr] (ho : NumM.old = false) (hal : NumM.al)
    (hFB : FreeBigOK (rt (sym "pg_free_big"))) {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg}
    (fns : List (ByteArray × Nat × MFunc)) (gs Cs Bs : List Name)
    (ar : Name → Nat) (fl : Name → List Bool) (Bf : Name → List IVal → Nat)
    (Pre : Name → List IVal → Prop) (hN : N = false)
    (hnb : fns.find? (fun q => q.1 == sym "pg_free_big") = none)
    (hap : ∀ g ∈ gs, sym (mangle (nameStr g)) ≠ sym "pg_apply_1")
    (hK : ∀ g ∈ gs, KnotDeclB R Pg N fns gs ar fl Bf Pre (ProgAx R Pg Cs Bs ar Bf Pre) g)
    (hCs : ∀ g ∈ Cs, g ∈ gs) (hCfl : ∀ g ∈ Cs, fl g = List.replicate (ar g) true)
    (hprim : ∀ n, ∀ f ∈ Bs, ∀ ps ty, PrimSig Pg f ps ty → PrimSpecC R Pg (knotB rt w T fi fns n) f ps ty)
    (hfa : Cs ≠ [] → ∃ s F, fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit))
    (hclo : ∀ g ∈ Cs, ∃ s' Fw, fns.find? (fun q => q.1 == R.cloSym g) =
      some (s', Fw, cloLitN (mangle (nameStr g)) (ar g)))
    (hpos : ∀ g ∈ Cs, 0 < ar g) (hcs5 : ∀ g ∈ Cs, R.cloSym g ≠ sym "pg_apply_1")
    (hcs : ∀ g ∈ Cs, R.cloSym g ≠ sym "pg_inc" ∧ R.cloSym g ≠ sym "pg_dec" ∧
      R.cloSym g ≠ sym "pg_free" ∧ R.cloSym g ≠ sym "pg_alloc")
    (har : ∀ g ∈ Cs, R.arity g = ar g) (hbig : ∀ g ∈ Cs, ar g < 8190) :
    ∀ n, ∀ g ∈ gs, CallSpecCB R Pg (knotB rt w T fi fns n) g (fl g) (Bf g) (Pre g) := by
  have hPar : ∀ g ∈ Cs, Pg.arity? g = some (ar g) := by
    intro g hg
    obtain ⟨fd, -, -, -, -, -, -, -, hd, -, -, -, -, -, -, -, -, -, -, -, -, har', -⟩ := hK g (hCs g hg)
    simp [IProg.arity?, hd, har']
  exact callSpecCB_knot_groupJA ho hal hFB hT8 hT hT16 hTp fi fns gs ar fl Bf Pre _ hN hnb hap hK
    fun n h => ⟨applySpecC_knotB ho hal hFB hT8 hT hT16 hTp fi fns Cs ar fl Bf Pre hnb hPar hCs hCfl hfa hclo hpos
      hcs5 hcs har hbig n h, hprim n⟩

end PureVeir.Proof.RcMain.Free.Bor
