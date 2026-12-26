module

public import PureVeir.Proof.Arena.Gap.ReuJoin
public import PureVeir.Proof.Arena.Gap.ReuApply
public import PureVeir.Proof.Arena.Gap.ReuFun
public import PureVeir.Proof.Arena.Gap.KnotL
public import PureVeir.Proof.RcReuse.RunR
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The program with reset and reuse in a world with a gap

The text of `RcReuse/KnotB.lean`, `RcReuse/CheckR.lean` and of `rcMainR_live` (`RcReuse/RunR.lean`) for the
knot `knotP` of a world with a gap. As in `Gap/BorRun.lean`, no declaration, companion, reset or reuse
function has the symbol `pg_apply_1`; the check `rcFragR` gives this. `knotW_noUB`: the run of a checked
program has no undefined behaviour in any world with a gap.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu.Gap

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF PureVeir.Proof.Arena

section
variable {T : MTy → TypeAttr} {call : CallOracle} [OvfRt] [LiveB] [PadC]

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
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a (pad m))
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


/-- `CloSpecNC` at level `0` of the knot. -/
theorem cloSpecNC_knot_zero {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {R : RtCtx} {Pg : IProg}
    {f : Name} {n : Nat} {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hs1 : R.cloSym f ≠ sym "pg_inc") (hs2 : R.cloSym f ≠ sym "pg_dec")
    (hs3 : R.cloSym f ≠ sym "pg_free") (hs4 : R.cloSym f ≠ sym "pg_alloc") :
    CloSpecNC R Pg (knotP T fi fns 0) f n Bf Pre :=
  ⟨fun _ _ _ _ _ _ _ _ m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨none, knotP_zero_fn hs1 hs2 hs3 hs4 _ m⟩⟩

/-- `CloSpecNC` at level `k + 1` of the knot from `CallSpecC` at level `k`. -/
theorem cloSpecNC_knot_succ {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {R : RtCtx} {Pg : IProg} {f : Name} {n : Nat}
    {Bf : List IVal → Nat} {Pre : List IVal → Prop} {s : ByteArray} {Fw : Nat} (hn : 0 < n)
    (hfw : fns.find? (fun q => q.1 == R.cloSym f) = some (s, Fw, cloLitN (mangle (nameStr f)) n))
    (hs1 : R.cloSym f ≠ sym "pg_inc") (hs2 : R.cloSym f ≠ sym "pg_dec")
    (hs3 : R.cloSym f ≠ sym "pg_free") (hs4 : R.cloSym f ≠ sym "pg_alloc")
    (hs5 : R.cloSym f ≠ sym "pg_apply_1") {k : Nat}
    (hcs : CallSpecC R Pg (knotP T fi fns k) f n Bf Pre) :
    CloSpecNC R Pg (knotP T fi fns (k + 1)) f n Bf Pre :=
  cloSpecNC_of_callSpecC hTp (Fw := Fw) hn (fun a m => knotP_succ_fn hs1 hs2 hs3 hs4 hs5 hfw a m) hcs

/-- **The group lemma**: every declaration of the group satisfies its specification at every level
    of the knot, when `Ax` holds at each level given the specifications at the levels below. -/
theorem callSpecCB_knot_groupJA {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] (hnat : R.nat = NatRep.none) {Pg : IProg}
    (fns : List (ByteArray × Nat × MFunc)) (gs : List Name)
    (ar : Name → Nat) (fl : Name → List Bool) (Bf : Name → List IVal → Nat)
    (Pre : Name → List IVal → Prop) (Ax : CallOracle → Prop) (hN : N = false)
    (hap : ∀ g ∈ gs, sym (mangle (nameStr g)) ≠ sym "pg_apply_1")
    (hK : ∀ g ∈ gs, KnotDeclB T R Pg N fns gs ar fl Bf Pre Ax g)
    (hAx : ∀ n, (∀ m < n, ∀ g ∈ gs, CallSpecCB R Pg (knotP T fi fns m) g (fl g) (Bf g) (Pre g)) →
      Ax (knotP T fi fns n)) :
    ∀ n, ∀ g ∈ gs, CallSpecCB R Pg (knotP T fi fns n) g (fl g) (Bf g) (Pre g) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      intro g hg
      obtain ⟨fd, fn, body, tys, ms, ms', fuel, Y, -, -, -, -, -, -, -, -, -, hn1, hn2, hn3, hn4, -, -⟩ :=
        hK g hg
      exact ⟨fun K U G as Tx vs k m m₀ D _ _ _ _ _ _ _ _ _ _ _ _ => by
        rw [knotP_zero_fn hn1 hn2 hn3 hn4]; exact .inl ⟨none, rfl⟩⟩
    | succ n =>
      intro g hg
      obtain ⟨fd, fn, body, tys, ms, ms', fuel, Y, hd, hbody, htys, hobj, hr, hself, hnd, hc, hf, hn1, hn2,
        hn3, hn4, har, hfl, hY, hF⟩ := hK g hg
      obtain ⟨hi, hde, hfr, hal⟩ := knotP_rt T fi fns n
      exact callSpecCB_of_declJ (call := knotP T fi fns n) hT8 hT hT16 hT64 hTp fi hi hde hfr hal hnat hd
        hbody htys hobj hr hself hnd hc hN (fun a m => knotP_succ_fn hn1 hn2 hn3 hn4 (hap g hg) hf a m) hfl hY
        (hF _ (ih n (Nat.lt_succ_self n)) (hAx n fun m hm => ih m (by omega)))

/-- **The knot for a whole program with closures and borrowed parameters**: as the leak-freedom
    `callSpecC_knot_progS`. The declarations `Cs` whose closures the program builds have all
    parameters owned. -/
theorem callSpecCB_knot_progS {Ex : CallOracle → Prop} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] (hnat : R.nat = NatRep.none) {Pg : IProg}
    (fns : List (ByteArray × Nat × MFunc)) (gs Cs Bs : List Name)
    (ar : Name → Nat) (fl : Name → List Bool) (Bf : Name → List IVal → Nat)
    (Pre : Name → List IVal → Prop) (hN : N = false)
    (hap : ∀ g ∈ gs, sym (mangle (nameStr g)) ≠ sym "pg_apply_1")
    (hK : ∀ g ∈ gs, KnotDeclB T R Pg N fns gs ar fl Bf Pre (ProgAx R Pg Cs Bs ar Bf Pre Ex) g)
    (hEx : ∀ n, Ex (knotP T fi fns n))
    (hCs : ∀ g ∈ Cs, g ∈ gs) (hCfl : ∀ g ∈ Cs, fl g = List.replicate (ar g) true)
    (hprim : ∀ n, ∀ f ∈ Bs, ∀ ps rt, PrimSig Pg f ps rt → PrimSpecC R Pg (knotP T fi fns n) f ps rt)
    (hfa : Cs ≠ [] → ∃ s F, fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit))
    (hclo : ∀ g ∈ Cs, ∃ s' Fw, fns.find? (fun q => q.1 == R.cloSym g) = some (s', Fw, cloLitN (mangle (nameStr g)) (ar g)))
    (hpos : ∀ g ∈ Cs, 0 < ar g) (hcs5 : ∀ g ∈ Cs, R.cloSym g ≠ sym "pg_apply_1")
    (hcs : ∀ g ∈ Cs, R.cloSym g ≠ sym "pg_inc" ∧ R.cloSym g ≠ sym "pg_dec" ∧
      R.cloSym g ≠ sym "pg_free" ∧ R.cloSym g ≠ sym "pg_alloc")
    (har : ∀ g ∈ Cs, R.arity g = ar g) (hbig : ∀ g ∈ Cs, ar g < 8190) :
    ∀ n, ∀ g ∈ gs, CallSpecCB R Pg (knotP T fi fns n) g (fl g) (Bf g) (Pre g) := by
  have hs1 : sym "pg_apply_1" ≠ sym "pg_inc" := sym_ne (by decide)
  have hs2 : sym "pg_apply_1" ≠ sym "pg_dec" := sym_ne (by decide)
  have hs3 : sym "pg_apply_1" ≠ sym "pg_free" := sym_ne (by decide)
  have hs4 : sym "pg_apply_1" ≠ sym "pg_alloc" := sym_ne (by decide)
  have hPar : ∀ g ∈ Cs, Pg.arity? g = some (ar g) := by
    intro g hg
    obtain ⟨fd, -, -, -, -, -, -, -, hd, -, -, -, -, -, -, -, -, -, -, -, -, har', -⟩ := hK g (hCs g hg)
    simp [IProg.arity?, hd, har']
  -- `ApplySpecC` at level `n` from the specifications at the levels below
  have hA : ∀ n, (∀ m < n, ∀ g ∈ gs, CallSpecCB R Pg (knotP T fi fns m) g (fl g) (Bf g) (Pre g)) →
      ApplySpecC R Pg (knotP T fi fns n) (PapBudget ar Bf) (PapPre Cs ar Pre) := by
    intro n hP
    by_cases hC0 : Cs = []
    · exact ApplySpecC.of_local fun vc vx ⟨g, hg, _⟩ => by rw [hC0] at hg; cases hg
    obtain ⟨s, F, hfa⟩ := hfa hC0
    cases n with
    | zero => exact applySpecC_of_fail fun a m => ⟨none, knotP_zero_fn hs1 hs2 hs3 hs4 a m⟩
    | succ n =>
      obtain ⟨hi, hde, hfr, hal⟩ := knotP_rt T fi fns n
      refine applySpecC_prog hT8 hT hT16 hTp fi hi hde hfr hal (F := F)
        (fun a m => knotP_succ_app hfa a m) har hPar hbig fun g hg => ?_
      obtain ⟨h1, h2, h3, h4⟩ := hcs g hg
      cases n with
      | zero => exact cloSpecNC_knot_zero h1 h2 h3 h4
      | succ k =>
        haveI : BorB := ⟨[], [], [], []⟩
        obtain ⟨s', Fw, hfw⟩ := hclo g hg
        refine cloSpecNC_knot_succ hTp (hpos g hg) hfw h1 h2 h3 h4 (hcs5 g hg) (CallSpecCB.toC ?_)
        rw [← hCfl g hg]; exact hP k (by omega) g (hCs g hg)
  exact callSpecCB_knot_groupJA hT8 hT hT16 hT64 hTp fi hnat fns gs ar fl Bf Pre _ hN hap hK
    fun n h => ⟨hA n h, hprim n, hEx n⟩


end

open PureVeir.Proof.RcMain.Live.Bor (Dom.params)

variable {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
  {Cs Bs : List Name}

/-- No name of the table but the entry of the runtime is `pg_apply_1`. -/
theorem app_free (h1 : (namesR dr ss Cs Bs).Nodup) :
    (∀ g ∈ dr.map (·.name), sym (mangle (nameStr g)) ≠ sym "pg_apply_1") ∧
    (∀ g ∈ Cs, sym (mangle (nameStr g) ++ "._clo") ≠ sym "pg_apply_1") ∧
    (∀ f ∈ Bs, sym (mangle (nameStr f)) ≠ sym "pg_apply_1") ∧
    ∀ s ∈ ss, sym (mangle (nameStr (skName s))) ≠ sym "pg_apply_1" := by
  unfold namesR at h1
  obtain ⟨-, h2, h3⟩ := List.nodup_append.1 h1
  obtain ⟨-, h5, h6⟩ := List.nodup_append.1 h2
  refine ⟨fun g hg => ?_, fun g hg => ?_, fun f hf e => ?_, fun s hs e => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hg
    exact fun e => h3 _ (List.mem_map.2 ⟨d, hd, rfl⟩) "pg_apply_1"
      (List.mem_append_right _ List.mem_cons_self) (sym_inj e)
  · exact fun e => h6 _ (List.mem_map.2 ⟨g, hg, rfl⟩) "pg_apply_1" List.mem_cons_self (sym_inj e)
  · exact (List.nodup_cons.1 h5).1 (sym_inj e ▸ List.mem_append_left _ (List.mem_map.2 ⟨f, hf, rfl⟩))
  · exact (List.nodup_cons.1 h5).1 (sym_inj e ▸ List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩))

variable [OvfRt] [LiveB] [PadC]

/-- The reset and reuse functions meet their specifications at every level of the knot. -/
theorem exR_knot {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    (hfr : FragR dr ss F Yv Cs Bs) {fns : List (ByteArray × Nat × MFunc)}
    (hlook : ∀ s ∈ ss, fns.find? (fun q => q.1 == sym (mangle (nameStr (skName s)))) =
      some (sym (mangle (nameStr (skName s))), fuel + 4, skFn s))
    (hnm : ∀ s ∈ ss, mangle (nameStr (skName s)) ∉ rcNames)
    (hap : ∀ s ∈ ss, sym (mangle (nameStr (skName s))) ≠ sym "pg_apply_1") (n : Nat) :
    ExR (rtR dr ss) (progR dr ss) F Cs ss (arR dr ss) (knotP T fi fns n) := by
  cases n with
  | zero =>
    have h0 : ∀ s ∈ ss, ∀ a m, knotP T fi fns 0 (sym (mangle (nameStr (skName s)))) a m = .fail none :=
      fun s hs a m => by
        obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hnm s hs)
        exact knotP_zero_fn n1 n2 n3 n4 a m
    refine ⟨fun f n M hsp => ⟨?_⟩, fun f t n hsp => ⟨?_⟩, fun t n hm => ⟨?_⟩⟩
    · intros
      obtain ⟨hm, rfl⟩ := spR_reset hsp
      rw [h0 _ hm]; exact .inl ⟨none, rfl⟩
    · intros
      obtain ⟨hm, rfl⟩ := spR_reuse hsp
      rw [h0 _ hm]; exact .inl ⟨none, rfl⟩
    · intros
      have := h0 _ hm
      simp only [skName] at this
      rw [this]; exact .inl ⟨none, rfl⟩
  | succ n =>
    obtain ⟨hi, hde, hfree, hal⟩ := knotP_rt T fi fns n
    have hs : ∀ s ∈ ss, ∀ a m, knotP T fi fns (n + 1) (sym (mangle (nameStr (skName s)))) a m =
        runFuncCFG T (knotP T fi fns n) (fuel + 4) (skFn s) a m := fun s hs a m => by
      obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hnm s hs)
      exact knotP_succ_fn n1 n2 n3 n4 (hap s hs) (hlook s hs) a m
    refine ⟨fun f n M hsp => ?_, fun f t n hsp => ?_, fun t n hm => ?_⟩
    · obtain ⟨hm, rfl⟩ := spR_reset hsp
      exact resetSpecC hT8 hT hT16 hTp fi fi (fuel + 2) hi hde hfree (fun a m => hs _ hm a m)
    · obtain ⟨hm, rfl⟩ := spR_reuse hsp
      have hok := (hfr.sem _ hm).2
      simp only [skOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact reuseSpecC hal (fuel + 2) hok.1.1 hok.1.2 hok.2 (fun a m => hs _ hm a m)
    · have hok := (hfr.sem _ hm).2
      have hsem := (hfr.sem _ hm).1
      simp only [skOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨ht, hn⟩, h0⟩, hF⟩ := hok
      have hsp := reuseLitD_callSpecCB (R := rtR dr ss) (Pg := progR dr ss) (ci := RCB.reuseCI t n) (n := n)
        (Bf := costF (progR dr ss) (RCB.reuseName t n)) hT8 hT hT16 hTp fi hde hfree hal (fr := fuel)
        (fun a m => hs _ hm a m) (fun ci0 os vs h1 h2 => ?_) h0 hn ht rfl rfl rfl
      · rw [hF]
        refine ⟨fun K U G as Tx vs k m m₀ D hv hinv hgl hvl hln hrel has hbor hch hcl hbud hpre => ?_⟩
        refine hsp.spec K U G as Tx vs k m m₀ D hv hinv hgl hvl hln hrel has hbor hch hcl hbud ?_
        obtain ⟨⟨kn, w, hc⟩, hvs⟩ := hpre
        obtain ⟨-, hw⟩ := callDecl_sem_inv hsem hc
        cases vs with
        | nil => cases hw
        | cons v us =>
          cases as with
          | nil => simp at hvl
          | cons a as =>
            have hus : RCVals us := by
              refine svals_rcvals (R := rtR dr ss) (m := m₀) rfl us as
                (fun u hu => (hvs u (List.mem_cons_of_mem _ hu)).sval) (by simpa using hvl) fun j h1 h2 => ?_
              have := hrel (j + 1) (by simpa using h1) (by simpa using h2)
              simpa using this
            cases hvs v List.mem_cons_self with
            | ctor ci os hlt _ _ _ =>
              simp only [semF] at hw
              split at hw
              · rename_i hcn; exact ⟨ci, os, us, rfl, hcn, hlt, hus⟩
              · cases hw
            | num => cases hw
            | pap => cases hw
            | erased => cases hw
      · refine ⟨0 + 4, ?_⟩
        rw [show RCB.reuseName (RCB.reuseCI t n).cidx n = skName (.reuseD t n) from rfl,
          callDecl_sem hsem (by simp [skArity, h2])]
        simp [semF, h1, Res.ofOption]


open Veir Veir.Data in
/-- **The computed checks give `CallSpecCB` for every declaration of a counted program with reuse, at every
    level of the counted knot**: the budget is that of the evaluation of the counted program, and the
    precondition is that the call returns. -/
theorem callSpecCB_of_checkR {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true) :
    ∀ n, ∀ g ∈ dr.map (·.name), CallSpecCB (rtR dr ss) (progR dr ss)
      (knotP T fi (fueled (fuel + 4) (tableR dr ss Cs Bs)) n) g (F g) (costF (progR dr ss) g)
      (PreE (progR dr ss) Cs (arR dr ss) g) := by
  have hfr := rcFragR_sound h
  have htyp := typR_of_check hfr
  obtain ⟨aD, aC, aB, aS⟩ := app_free hfr.nodup
  have hndt : ((tableR dr ss Cs Bs).map (·.1)).Nodup := by
    rw [tableR_fst]
    exact List.Pairwise.map _ (fun _ _ hne e => hne (sym_inj e)) hfr.nodup
  have hlook : ∀ s fn, (s, fn) ∈ tableR dr ss Cs Bs →
      (fueled (fuel + 4) (tableR dr ss Cs Bs)).find? (fun q => q.1 == s) = some (s, fuel + 4, fn) :=
    fun s fn hm => fueled_find (fuel + 4) (find_of_mem hndt hm)
  have mD : ∀ d ∈ dr, mangle (nameStr d.name) ∈ namesR dr ss Cs Bs := fun d hd =>
    List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)
  have mC : ∀ g ∈ Cs, mangle (nameStr g) ++ "._clo" ∈ namesR dr ss Cs Bs := fun g hg =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩))
  have mB : ∀ f ∈ Bs, mangle (nameStr f) ∈ namesR dr ss Cs Bs := fun f hf =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, rfl⟩))))
  have mS : ∀ s ∈ ss, mangle (nameStr (skName s)) ∈ namesR dr ss Cs Bs := fun s hs =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩))))
  have hrt : ∀ s ∈ rtNames, (fueled (fuel + 4) (tableR dr ss Cs Bs)).find? (fun q => q.1 == sym s) = none := by
    intro s hs
    rw [List.find?_eq_none]
    intro q hq
    simp only [beq_iff_eq]
    intro e
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    have : q'.1 ∈ (tableR dr ss Cs Bs).map (·.1) := List.mem_map.2 ⟨q', hq', rfl⟩
    rw [tableR_fst] at this
    obtain ⟨s', hs', he⟩ := List.mem_map.1 this
    have hss : s' = s := sym_inj (he.trans e)
    subst hss
    exact (hfr.names _ hs').2 hs
  refine callSpecCB_knot_progS hT8 hT hT16 hT64 hTp fi (N := false) (R := rtR dr ss) rfl
    (fueled (fuel + 4) (tableR dr ss Cs Bs)) (dr.map (·.name)) Cs Bs (arR dr ss) F
    (costF (progR dr ss)) (PreE (progR dr ss) Cs (arR dr ss))
    (Ex := ExR (rtR dr ss) (progR dr ss) F Cs ss (arR dr ss)) rfl aD ?_
    (fun n => exR_knot hT8 hT hT16 hTp fi fuel hfr (fun s hs => hlook _ _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map.2 ⟨s, hs, rfl⟩)))))) (fun s hs => (hfr.names _ (mS s hs)).1) aS n)
    (fun g hg => (hfr.clo g hg).1) (fun g hg => (hfr.clo g hg).2.2.2) ?_
    (fun _ => ⟨_, _, hlook (sym "pg_apply_1") applyRCLit ?_⟩)
    (fun g hg => ⟨_, _, hlook _ _
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)))⟩)
    (fun g hg => (hfr.clo g hg).2.1) aC (fun g hg => rcNames_sound (hfr.names _ (mC g hg)).1) (fun _ _ => rfl) (fun g hg => (hfr.clo g hg).2.2.1)
  · intro g hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hg
    obtain ⟨d', hm', hd', hn, b, tys, hdr⟩ := hfr.decl d hd
    rw [← hn] at hd' ⊢
    obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hfr.names _ (mD d' hm')).1
    obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hcomp d' hm')
    have hc : ∃ ms', Compiler.compileDecl (progR dr ss) {} d' false = .ok (fn, ms') := by
      unfold compCR at hfn
      split at hfn
      · rename_i fn' ms' hc; cases hfn; exact ⟨ms', hc⟩
      · cases hfn
    obtain ⟨ms', hc⟩ := hc
    have ht : (sym (mangle (nameStr d'.name)), fn) ∈ tableR dr ss Cs Bs :=
      List.mem_append_left _ (List.mem_map.2 ⟨d', hm', by rw [hfn]; rfl⟩)
    have htl : tys.length = d'.params.size := by simpa using mapM_rtyOf_length _ _ hdr.htys
    refine ⟨d', fn, b, tys, {}, ms', fuel + 4, Yv d'.name, hd', hdr.val, hdr.htys, hdr.obj, hdr.res, hdr.self,
      hdr.nodup, hc, hlook _ _ ht, n1, n2, n3, n4, by simp [arR, IProg.arity?, hd'], hdr.fl, hdr.bor, ?_⟩
    intro c hspecs hax vs hlen _ hpre k
    obtain ⟨⟨n, w, hcall⟩, hvs⟩ := hpre
    cases n with
    | zero => simp [callDecl] at hcall
    | succ n =>
      have hcall' := hcall
      simp only [callDecl, hd', hdr.val, hlen, beq_self_eq_true, ite_true] at hcall'
      have hcost : costF (progR dr ss) d'.name vs =
          costCode (progR dr ss) n (bindParams [] (declParams d') vs) b := by
        rw [← costCall_eq_costF _ (n := n + 1) (by rw [hcall]; simp)]
        simp only [costCall, hd', hdr.val, hlen, beq_self_eq_true, ite_true]
      have hS : SpecR (rtR dr ss) (progR dr ss) F c Cs Bs (spR ss) (arR dr ss) := by
        refine ⟨fun f fd ps hs hsp => ?_, hax.2.2.reset, hax.2.2.reuse, hax.1, hax.2.1, ?_, htyp⟩
        · rcases progR_decl hs.1 with ⟨hm, rfl⟩ | ⟨s, hsm, rfl, rfl⟩
          · exact hspecs _ (List.mem_map.2 ⟨fd, hm, rfl⟩)
          · obtain ⟨t, n, rfl⟩ := spR_none (hfr.sem s hsm).1 hsp
            exact hax.2.2.reuseD t n hsm
        · intro g hg; exact ⟨rfl, rfl, by have := (hfr.clo g hg).2.2.1; omega⟩
      refine frag_of_own hS hdr.own n w [] _ _ _ [] (fun _ h => h) (fun _ h => by cases h)
        (fun y _ t ht => by rw [tParams_find] at ht; split at ht <;> simp_all [TEnv.find]) (invP_decl rfl htl hdr.obj hdr.nodup hlen hvs)
        (Dom.params (fun x h => by simp [TEnv.find] at h) (by simpa [declParams] using hlen.symm)) hcall'
        (Nat.le_of_eq hcost.symm)
  · intro n f hf ps rt hs
    have h1 := hfr.prim f hf
    exact primSpecC_knotP (Pg := progR dr ss) rfl hrt h1 (by simp [progR, h1])
      (fun fn hfn => hlook _ _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, by rw [hfn]; rfl⟩))))))
      (hfr.names _ (mB f hf)).1 (aB f hf) hs n
  · exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)



/-- The run of a checked counted program with reuse, with the final counted heap: no token is left. -/
theorem rcMainR_live {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    {root : Name} (hroot : root ∈ dr.map (·.name)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    (hcost : costF (progR dr ss) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hb : LiveB.on → m.objects.size ≤ LiveB.b) (n : Nat) :
    OkOrFail (knotP T fi (fueled (fuel + 4) (tableR dr ss Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (fun r => k < 2 ^ 63 ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat (2 * k + 1)⟩)] ∧
        ∃ U G, CHeap [] U r.1 G [2 * k + 1] ∧ CClosed G [2 * k + 1]) := by
  have hfr := rcFragR_sound h
  have hfl : F root = [] := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hroot
    obtain ⟨d', -, hd', hn, b, tys, hdr⟩ := hfr.decl d hd
    have h1 := hdr.fl
    have h2 : d'.params.size = 0 := by simpa [arR, IProg.arity?, hd'] using har
    rw [hn, h2] at h1
    exact List.eq_nil_of_length_eq_zero h1
  have hS := callSpecCB_of_checkR hT8 hT hT16 hT64 hTp fi fuel h hcomp n root hroot
  rw [hfl] at hS
  have hs := hS.spec [] [] [] [] [] [] 0 m m [] (CountView.refl _ m).toD hinv hgl rfl rfl
    (fun j h1 _ => absurd h1 (Nat.not_lt_zero j)) (fun _ h => by cases h) (fun _ h => by cases h)
    (cHeap_init m hb) cClosed_init (by simpa [total, selT] using hcost) ⟨⟨n₀, _, hrun⟩, by simp⟩
  refine OkOrFail.mono hs ?_
  rintro r ⟨w, ⟨n', hw⟩, -, p, hr, hp, U, m₀', D', G, -, -, -, hrel, hch, hcl, -⟩
  obtain rfl := callDecl_det hrun hw
  have hno' : NatObj NatRep.none m₀' p k := by simpa [RObj, rtR] using hrel
  rcases hno' with ⟨hk, rfl⟩ | ⟨-, hf⟩
  · exact ⟨hk, hr, U, G, hch, hcl⟩
  · exact hf.elim


end PureVeir.Proof.RcMain.Live.Reu.Gap

namespace PureVeir.Proof.RcMain.Live.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF PureVeir.Proof.Arena
open PureVeir.Proof.Ren

theorem noBig_of_fueled {dr : List (Decl .impure)} {ss : List Sk} {Cs Bs : List Name}
    (h : noBigR dr ss Cs Bs = true) (fuel : Nat) : NoBig (fueled fuel (tableR dr ss Cs Bs)) := by
  intro q hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  simpa using List.all_eq_true.1 h q' hq'

/-- **The run of a checked program with reuse has no undefined behaviour in a world with a gap.** -/
theorem knotW_noUB {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    {root : Name} (hroot : root ∈ dr.map (·.name)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    (hcost : costF (progR dr ss) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (n c : Nat) :
    ∀ e, knotW T fi (fueled (fuel + 4) (tableR dr ss Cs Bs)) n (some c) (sym (mangle (nameStr root))) #[] m ≠
      .ub e := by
  letI : LiveB := ⟨False, 0⟩
  letI : PadC := ⟨c, gapQ⟩
  letI : OvfRt := OvfRt.model
  have h2 : OkOrFail (knotW T fi (fueled (fuel + 4) (tableR dr ss Cs Bs)) n (some c)
      (sym (mangle (nameStr root))) #[] m) _ :=
    Gap.rcMainR_live hT8 hT hT16 hT64 hTp fi fuel h hcomp hroot har hrun hcost hinv hgl
      (fun h : False => h.elim) n
  intro e he
  rw [he] at h2
  rcases h2 with ⟨_, h⟩ | ⟨_, h, -⟩ <;> cases h

end PureVeir.Proof.RcMain.Live.Reu
