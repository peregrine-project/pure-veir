module

public import PureVeir.Proof.Arena.Gap.BorJoin
public import PureVeir.Proof.Arena.Gap.BorApply
public import PureVeir.Proof.Arena.Gap.KnotL
public import PureVeir.Proof.RcBorrow.RunN
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The borrowing program in a world with a gap

The text of `RcBorrow/KnotB.lean`, of `callSpecCB_of_check` (`RcBorrow/ProgB.lean`) and of `rcMainB_live`
(`RcBorrow/RunB.lean`) for the knot `knotP` of a world with a gap. Two hypotheses are new: no declaration
and no companion has the symbol `pg_apply_1` (the entry of the worlds changes that function); the check
`rcFragB` gives them, since the names of the table are distinct. `knotW_noUB`: the run of a checked program
has no undefined behaviour in any world with a gap.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Bor.Gap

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
        (bindParams [] (declParams fd) vs) (selT fl (declParams fd)) [] (Bf vs) body) :
    CallSpecCB R Pg call' f fl Bf Pre := by
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hbor hch hcl hbud hpre => ?_⟩
  rw [hfn]
  refine (compileDecl_cntJ_correct hnat hT8 hT hT16 hT64 hTp fi hinc hdec hfree hcall hbody htys hobj hr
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

/-- `CloSpecNC` at level `0` of the knot. -/
theorem cloSpecNC_knot_zero {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {R : RtCtx} {Pg : IProg}
    {f : Name} {n : Nat} {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hs1 : R.cloSym f ≠ sym "pg_inc") (hs2 : R.cloSym f ≠ sym "pg_dec")
    (hs3 : R.cloSym f ≠ sym "pg_free") (hs4 : R.cloSym f ≠ sym "pg_alloc") :
    CloSpecNC R Pg (knotP T fi fns 0) f n Bf Pre :=
  ⟨fun _ _ _ _ _ _ _ m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨none, knotP_zero_fn hs1 hs2 hs3 hs4 _ m⟩⟩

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
      exact ⟨fun U G as Tx vs k m m₀ D _ _ _ _ _ _ _ _ _ _ _ _ => by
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
theorem callSpecCB_knot_progS {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] (hnat : R.nat = NatRep.none) {Pg : IProg}
    (fns : List (ByteArray × Nat × MFunc)) (gs Cs Bs : List Name)
    (ar : Name → Nat) (fl : Name → List Bool) (Bf : Name → List IVal → Nat)
    (Pre : Name → List IVal → Prop) (hN : N = false)
    (hap : ∀ g ∈ gs, sym (mangle (nameStr g)) ≠ sym "pg_apply_1")
    (hK : ∀ g ∈ gs, KnotDeclB T R Pg N fns gs ar fl Bf Pre (ProgAx R Pg Cs Bs ar Bf Pre) g)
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
      refine Live.Gap.applySpecC_prog hT8 hT hT16 hTp fi hi hde hfr hal (F := F)
        (fun a m => knotP_succ_app hfa a m) har hPar hbig fun g hg => ?_
      obtain ⟨h1, h2, h3, h4⟩ := hcs g hg
      cases n with
      | zero => exact cloSpecNC_knot_zero h1 h2 h3 h4
      | succ k =>
        haveI : BorB := ⟨[], [], []⟩
        obtain ⟨s', Fw, hfw⟩ := hclo g hg
        refine cloSpecNC_knot_succ hTp (hpos g hg) hfw h1 h2 h3 h4 (hcs5 g hg) (CallSpecCB.toC ?_)
        rw [← hCfl g hg]; exact hP k (by omega) g (hCs g hg)
  exact callSpecCB_knot_groupJA hT8 hT hT16 hT64 hTp fi hnat fns gs ar fl Bf Pre _ hN hap hK
    fun n h => ⟨hA n h, hprim n⟩

end

variable {Cs Bs : List Name} {S : RCB.Sig} {projB : Bool}

/-- No name of the table but the entry of the runtime is `pg_apply_1`. -/
theorem app_free {ds : List (Decl .impure)} (hnd : nodupS (namesC ds Cs Bs) = true) :
    (∀ g ∈ ds.map (·.name), sym (mangle (nameStr g)) ≠ sym "pg_apply_1") ∧
    (∀ g ∈ Cs, sym (mangle (nameStr g) ++ "._clo") ≠ sym "pg_apply_1") ∧
    ∀ f ∈ Bs, sym (mangle (nameStr f)) ≠ sym "pg_apply_1" := by
  have h1 := nodupS_sound hnd
  unfold namesC at h1
  obtain ⟨-, h2, h3⟩ := List.nodup_append.1 h1
  obtain ⟨-, h5, h6⟩ := List.nodup_append.1 h2
  refine ⟨fun g hg => ?_, fun g hg => ?_, fun f hf e => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hg
    exact fun e => h3 _ (List.mem_map.2 ⟨d, hd, rfl⟩) "pg_apply_1"
      (List.mem_append_right _ List.mem_cons_self) (sym_inj e)
  · exact fun e => h6 _ (List.mem_map.2 ⟨g, hg, rfl⟩) "pg_apply_1" List.mem_cons_self (sym_inj e)
  · exact (List.nodup_cons.1 h5).1 (sym_inj e ▸ List.mem_map.2 ⟨f, hf, rfl⟩)

variable [OvfRt] [LiveB] [PadC]

/-- **`CallSpecCB` for every declaration of a checked program, at every level of the knot of a world with a
    gap**: the text of `callSpecCB_of_check`. -/
theorem callSpecCB_of_check {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hcomp : compBB ds S projB = true) :
    ∀ n, ∀ g ∈ ds.map (·.name), CallSpecCB (rtC ds) (RCB.rcProgB (progC ds) S true projB)
      (knotP T fi (fueled fuel (tableB ds S projB Cs Bs)) n) g (flagsB (progC ds) S g)
      (costF (RCB.rcProgB (progC ds) S true projB) g)
      (PreE (RCB.rcProgB (progC ds) S true projB) Cs (arC ds) g) := by
  have hno := noRC_progC h
  obtain ⟨aD, aC, aB⟩ : _ ∧ _ ∧ _ := app_free (Cs := Cs) (Bs := Bs) (ds := ds) (by simp only [rcFragB, Bool.and_eq_true] at h; exact h.1.2)
  have hPE := primErase_progC ds
  have hprog := progP_of_check h
  have hval := cval_evalP hprog
  have h0 := h
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hds, hCs⟩, hBs⟩, hnd⟩, hnm⟩ := h
  simp only [ownProgB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hown
  obtain ⟨hod, hoC⟩ := hown
  have hndt : ((tableB ds S projB Cs Bs).map (·.1)).Nodup := by
    rw [tableB_fst]
    exact List.Pairwise.map _ (fun _ _ hne e => hne (sym_inj e)) (nodupS_sound hnd)
  have hlook : ∀ s fn, (s, fn) ∈ tableB ds S projB Cs Bs →
      (fueled fuel (tableB ds S projB Cs Bs)).find? (fun q => q.1 == s) = some (s, fuel, fn) :=
    fun s fn hm => fueled_find fuel (find_of_mem hndt hm)
  have mD : ∀ d ∈ ds, mangle (nameStr d.name) ∈ namesC ds Cs Bs := fun d hd =>
    List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)
  have mC : ∀ g ∈ Cs, mangle (nameStr g) ++ "._clo" ∈ namesC ds Cs Bs := fun g hg =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩))
  have mB : ∀ f ∈ Bs, mangle (nameStr f) ∈ namesC ds Cs Bs := fun f hf =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨f, hf, rfl⟩)))
  have hrt : ∀ s ∈ rtNames, (fueled fuel (tableB ds S projB Cs Bs)).find? (fun q => q.1 == sym s) = none := by
    intro s hs
    rw [List.find?_eq_none]
    intro q hq
    simp only [beq_iff_eq]
    intro e
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    have : q'.1 ∈ (tableB ds S projB Cs Bs).map (·.1) := List.mem_map.2 ⟨q', hq', rfl⟩
    rw [tableB_fst] at this
    obtain ⟨s', hs', he⟩ := List.mem_map.1 this
    have hss : s' = s := sym_inj (he.trans e)
    subst hss
    exact (hnm _ hs').2 hs
  -- the declarations with an object signature are those of `ds`
  have hgs : ∀ f fd ps, SigT (RCB.rcProgB (progC ds) S true projB) f fd ps .obj → f ∈ ds.map (·.name) := by
    intro f fd ps hs
    obtain ⟨d, b, hd, -⟩ := sigT_of_B hs
    obtain ⟨hm, hn, -⟩ := declC_of_check h0 hd
    exact List.mem_map.2 ⟨d, hm, hn⟩
  refine callSpecCB_knot_progS hT8 hT hT16 hT64 hTp fi (N := false) (R := rtC ds) rfl
    (fueled fuel (tableB ds S projB Cs Bs)) (ds.map (·.name)) Cs Bs (arC ds) (flagsB (progC ds) S)
    (costF (RCB.rcProgB (progC ds) S true projB)) (PreE (RCB.rcProgB (progC ds) S true projB) Cs (arC ds))
    rfl aD ?_ (fun g hg => (hCs g hg).1.1) hoC ?_ (fun _ => ⟨_, _, hlook (sym "pg_apply_1") applyRCLit ?_⟩)
    (fun g hg => ⟨_, _, hlook _ _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)))⟩)
    (fun g hg => (hCs g hg).1.2) aC (fun g hg => rcNames_sound (hnm _ (mC g hg)).1) (fun _ _ => rfl) (fun g hg => (hCs g hg).2)
  · intro g hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hg
    have h1 := hds d hd
    have h2 := hod d hd
    split at h1
    · rename_i d' hd'
      obtain ⟨hm', hn⟩ := IProg.ofDecls_decl hd'
      rw [hd'] at h2
      rw [← hn] at hd' ⊢
      simp only [declC] at h1
      split at h1
      · rename_i b tys hv htys hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h1
        obtain ⟨⟨⟨⟨h1, hndp⟩, -⟩, -⟩, -⟩ := h1
        have hndp := nodupB_sound hndp
        obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hnm _ (mD d' hm')).1
        obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hcomp d' hm')
        have hc : ∃ ms', Compiler.compileDecl (RCB.rcProgB (progC ds) S true projB) {}
            (RCB.rcDeclB (progC ds) S d' true projB) false = .ok (fn, ms') := by
          unfold compCB at hfn
          split at hfn
          · rename_i fn' ms' hc; cases hfn; exact ⟨ms', hc⟩
          · cases hfn
        obtain ⟨ms', hc⟩ := hc
        have ht : (sym (mangle (nameStr d'.name)), fn) ∈ tableB ds S projB Cs Bs :=
          List.mem_append_left _ (List.mem_map.2 ⟨d', hm', by rw [hfn]; rfl⟩)
        obtain ⟨e1, e2, e3⟩ := rcDeclB_params (S := S) (projB := projB) (progC ds) d' true
        have ep : declParams (RCB.rcDeclB (progC ds) S d' true projB) = declParams d' := by
          simp only [declParams, e1]
        simp only [ownDeclB, hv] at h2
        split at h2
        · rename_i b₀ b' hb₀ hb'
          cases hb₀
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h2
          obtain ⟨⟨⟨hfl, hself⟩, hY⟩, hob⟩ := h2
          have hsyn := ownB_sound _ _ _ _ _ _ _ hob
          have hdr : (RCB.rcProgB (progC ds) S true projB).decl? d'.name =
              some (RCB.rcDeclB (progC ds) S d' true projB) := by
            show ((progC ds).decl? d'.name).map _ = _
            rw [hd']; rfl
          have htl : tys.length = d'.params.size := by simpa using mapM_rtyOf_length _ _ htys
          refine ⟨_, fn, b', tys, {}, ms', fuel, RCB.borVars true S d'.name d' b, hdr, hb', by rw [e1]; exact htys, h1,
            by rw [e2]; exact hr, by rw [e3]; exact hself, by rw [ep]; exact hndp, hc, hlook _ _ ht,
            n1, n2, n3, n4, by rw [e1]; simp [arC, IProg.arity?, hd'], by rw [e1]; exact hfl, ?_, ?_⟩
          · rw [ep]
            intro y hy hyp
            have := hY y hy
            simpa [hyp] using this
          · intro c hspecs hax vs hlen _ hpre k
            rw [ep, e1]
            rw [e1] at hlen
            obtain ⟨⟨n, w, hcall⟩, hvs⟩ := hpre
            cases n with
            | zero => simp [callDecl] at hcall
            | succ n =>
              have hcall' := hcall
              simp only [callDecl, hdr, hb', e1, ep, hlen, beq_self_eq_true, ite_true] at hcall'
              have hcost : costF (RCB.rcProgB (progC ds) S true projB) d'.name vs =
                  costCode (RCB.rcProgB (progC ds) S true projB) n (bindParams [] (declParams d') vs) b' := by
                rw [← costCall_eq_costF _ (n := n + 1) (by rw [hcall]; simp)]
                simp only [costCall, hdr, hb', e1, ep, hlen, beq_self_eq_true, ite_true]
              have hS : SpecB (rtC ds) (RCB.rcProgB (progC ds) S true projB) (flagsB (progC ds) S) c
                  Cs Bs (arC ds) := by
                refine ⟨fun f fd ps hs => hspecs f (hgs f fd ps hs), hax.1, hax.2, ?_, ?_, ?_, ?_, ?_⟩
                · intro g hg; exact ⟨rfl, rfl, by have := (hCs g hg).2; omega⟩
                · intro n f fd ps vs w hs hv hw
                  obtain ⟨d₂, b₂, -, -, -, hs₂⟩ := sigT_of_B hs
                  have hr := fun n w h => (hval n).2.1 f _ ps vs w hs₂ hv h
                  exact hr n w (callDecl_rcProgB_link hPE hno hv hr hw)
                · intro n v x w hv hx hw
                  have hr := fun n w h => (hval n).2.2 v x w hv hx h
                  exact hr n w (applyVal_rcProgB_link hPE hno hv hx hr hw)
                · intro f hf ps rt hs n vs w hw
                  have hd0 : (progC ds).decl? f = none := by
                    have : ((progC ds).decl? f).map _ = none := hs.1
                    simpa using this
                  refine (hprog.prim f hf ps rt ⟨?_, hs.2⟩ n vs w ?_).2
                  · show ((progC ds).decl? f).map _ = none
                    rw [hd0]; rfl
                  · cases n with
                    | zero => simp [callDecl] at hw
                    | succ n =>
                      have hp' : (RCB.rcProgB (progC ds) S true projB).prim? f = (progC ds).prim? f := rfl
                      simp only [callDecl, hd0, hs.1, hp'] at hw ⊢
                      exact hw
                · intro g hg
                  obtain ⟨-, har, hsg⟩ := hprog.clos g hg
                  refine ⟨?_, fun fd ps hs => ?_⟩
                  · have ha : (RCB.rcProgB (progC ds) S true projB).arity? g = (progC ds).arity? g := by
                      have hp' : (RCB.rcProgB (progC ds) S true projB).prim? g = (progC ds).prim? g := rfl
                      have hd' : (RCB.rcProgB (progC ds) S true projB).decl? g =
                        ((progC ds).decl? g).map (RCB.rcDeclB (progC ds) S · true projB) := rfl
                      simp only [IProg.arity?, hd', hp']
                      cases (progC ds).decl? g with
                      | none => rfl
                      | some d => simp [(rcDeclB_params (S := S) (projB := projB) (progC ds) d true).1]
                    rw [ha]; exact har
                  · obtain ⟨d₂, b₂, -, -, -, hs₂⟩ := sigT_of_B hs
                    exact (hsg _ _ hs₂).2
              refine frag_of_own hS hsyn n w [] _ _ _ [] (fun _ h => h) (fun _ h => by cases h)
                (invP_decl rfl htl h1 hndp hlen hvs) (Dom.params (fun x h => by simp [TEnv.find] at h)
                  (by simpa [declParams] using hlen.symm)) hcall' (Nat.le_of_eq hcost.symm)
        · cases h2
      · cases h1
    · cases h1
  · intro n f hf ps rt hs
    have h1 := hBs f hf
    exact primSpecC_knotP (Pg := RCB.rcProgB (progC ds) S true projB) rfl hrt h1
      (by show (progC ds).prim? f = _; simp [progC, h1])
      (fun fn hfn => hlook _ _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨f, hf, by rw [hfn]; rfl⟩))))) (hnm _ (mB f hf)).1 (aB f hf) hs n
  · exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)

/-- The run of a checked program with borrowed parameters, with the final counted heap. -/
theorem rcMainB_live {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hcomp : compBB ds S projB = true) {root : Name} (hroot : root ∈ ds.map (·.name))
    (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hb : LiveB.on → m.objects.size ≤ LiveB.b) (n : Nat) :
    OkOrFail (knotP T fi (fueled fuel (tableB ds S projB Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (fun r => k < 2 ^ 63 ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat (2 * k + 1)⟩)] ∧
        ∃ U G, CHeap U r.1 G [2 * k + 1] ∧ CClosed G [2 * k + 1]) := by
  have hno := noRC_progC h
  obtain ⟨n₁, hrun1⟩ := callDecl_rcProgB_of_src (S := S) (projB := projB) hno hrun
  -- the root has no parameter
  have hfl : (flagsB (progC ds) S root).length = 0 := by
    unfold flagsB RCB.paramFlagsB
    cases hd : (progC ds).decl? root with
    | none => rfl
    | some d =>
      have : d.params.size = 0 := by simpa [arC, IProg.arity?, hd] using har
      simp [this]
  have hS := callSpecCB_of_check hT8 hT hT16 hT64 hTp fi fuel h hown hcomp n root hroot
  have hfl' : flagsB (progC ds) S root = [] := List.eq_nil_of_length_eq_zero hfl
  rw [hfl'] at hS
  have hs := hS.spec [] [] [] [] [] 0 m m [] (CountView.refl _ m).toD hinv hgl rfl rfl
    (fun j h1 _ => absurd h1 (Nat.not_lt_zero j)) (fun _ h => by cases h) (fun _ h => by cases h)
    (cHeap_init m hb) cClosed_init
    (by rw [costF_rcProgB hno hrun]; simpa [total, selT] using hcost) ⟨⟨n₁, _, hrun1⟩, by simp⟩
  refine OkOrFail.mono hs ?_
  rintro r ⟨w, ⟨n', hw⟩, -, p, hr, hp, U, m₀', D', G, -, -, -, hrel, hch, hcl, -⟩
  obtain rfl := callDecl_det hrun1 hw
  have hno' : NatObj NatRep.none m₀' p k := by simpa [RObj, rtC] using hrel
  rcases hno' with ⟨hk, rfl⟩ | ⟨-, hf⟩
  · exact ⟨hk, hr, U, G, hch, hcl⟩
  · exact hf.elim

end PureVeir.Proof.RcMain.Live.Bor.Gap

namespace PureVeir.Proof.RcMain.Live.Bor

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF PureVeir.Proof.Arena
open PureVeir.Proof.Ren

theorem noBig_of_fueled {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (h : noBigB ds S projB Cs Bs = true) (fuel : Nat) : NoBig (fueled fuel (tableB ds S projB Cs Bs)) := by
  intro q hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  simpa using List.all_eq_true.1 h q' hq'

/-- **The run of a checked program has no undefined behaviour in a world with a gap.** -/
theorem knotW_noUB {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hcomp : compBB ds S projB = true)
    {root : Name} (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (n c : Nat) :
    ∀ e, knotW T fi (fueled fuel (tableB ds S projB Cs Bs)) n (some c) (sym (mangle (nameStr root))) #[] m ≠
      .ub e := by
  letI : LiveB := ⟨False, 0⟩
  letI : PadC := ⟨c, gapQ⟩
  letI : OvfRt := OvfRt.model
  have h2 : OkOrFail (knotW T fi (fueled fuel (tableB ds S projB Cs Bs)) n (some c)
      (sym (mangle (nameStr root))) #[] m) _ :=
    Gap.rcMainB_live hT8 hT hT16 hT64 hTp fi fuel h hown hcomp hroot har hrun hcost hinv hgl
      (fun h : False => h.elim) n
  intro e he
  rw [he] at h2
  rcases h2 with ⟨_, h⟩ | ⟨_, h, -⟩ <;> cases h

end PureVeir.Proof.RcMain.Live.Bor
