module

public import PureVeir.Proof.RcFree.Run
public import PureVeir.Proof.RcFree.RtMem
public import PureVeir.Proof.RcBig.PrimBig
public import PureVeir.Proof.RcBig.RCKnot
public import PureVeir.Proof.RcMul.Oracle
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The theorems of the leak-freedom development and the big-number development from the run theorem of this file

`rcMain_num_run` (`Run.lean`) holds in every mode of the number objects (`NumM`). Three modes give the three
emitter/runtime pairs:

* `liveMode` (the `pg_dec` of `compileProgRC`, no number objects, the runtime `ovfE` that has
  `lean_nat_overflow_mul` only):
  `live_num_freed`, `liveE_num_freed` are the two run theorems of the leak-freedom development, word for word;
* `bigMode'` (the `pg_dec` of `compileProgRC`, numbers with count 0): `big_num` is the run theorem of the big-number development
  for `limbRep`; `JointLink.lean` has `rcBig_link` from it;
* `cntMode` (`Run.lean`): the theorems of this file.

A fourth pair needs no new proof: `rcMain_num_zero` with `old = false` is the emitter `compileProgRCN` with
the runtime of VeIR functions, whose numbers have count 0. The results are right; no number is freed.

The old knots are the knot of this file in the first two modes (`knotRC_live`, `knotRC_big`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open PureVeir.Proof.RcBig (Grow NumNew RtGood RtGoodN altNB tagsNB)
open PureVeir.Proof.Mpn (limbRep)
open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof

/-! ## The knots -/

section
variable [NumM] {T : MTy → TypeAttr} {fi : Nat} {fns : List (ByteArray × Nat × MFunc)}

theorem decM_old (ho : NumM.old = true) : decM = decFnLit := by unfold decM; rw [if_pos ho]

theorem restRt_old [NumRt] (ho : NumM.old = true) (E : CallOracle) : restRt E = E := by
  funext s a m
  unfold restRt
  rw [if_neg]
  rintro ⟨h, -⟩
  rw [ho] at h; cases h

theorem rcF_old (ho : NumM.old = true) (E c : CallOracle) :
    rcF T fi fns E c = PureVeir.Proof.rcF T fi fns E c := by
  funext s a m
  unfold rcF PureVeir.Proof.rcF
  rw [decM_old ho]
  rfl

theorem rcChain_old (ho : NumM.old = true) (E : CallOracle) :
    ∀ n, rcChain T fi fns E n = PureVeir.Proof.rcChain T fi fns E n
  | 0 => rfl
  | n + 1 => by
    show rcF T fi fns E (rcChain T fi fns E n) =
      PureVeir.Proof.rcF T fi fns E (PureVeir.Proof.rcChain T fi fns E n)
    rw [rcChain_old ho E n, rcF_old ho]

theorem rcLim_old (ho : NumM.old = true) (E : CallOracle) :
    rcLim T fi fns E = PureVeir.Proof.rcLim T fi fns E := by
  have h : rcChain T fi fns E = PureVeir.Proof.rcChain T fi fns E := funext (rcChain_old ho E)
  funext s a m
  unfold rcLim PureVeir.Proof.rcLim
  rw [h]

/-- With the `pg_dec` of `compileProgRC`, the knot is that of the big-number development with the same runtime. -/
theorem knotRC_big (ho : NumM.old = true) (N : NatRep) (z : Prop) (E : CallOracle) : ∀ n,
    @knotRC _ (.ofModel E) T fi fns n = @PureVeir.Proof.RcBig.knotRC ⟨N, z, E⟩ T fi fns n
  | 0 => by
    letI : NumRt := .ofModel E
    show rcLim T fi [] (restRt fun _ _ _ => .fail none) = PureVeir.Proof.rcLim T fi [] fun _ _ _ => .fail none
    rw [restRt_old ho, rcLim_old ho]
  | n + 1 => by
    letI : NumRt := .ofModel E
    show rcLim T fi [] (fun s a m => match fns.find? (fun q => q.1 == s) with
      | some q => runFuncCFG T (@knotRC _ (.ofModel E) T fi fns n) q.2.1 q.2.2 a m
      | none => restRt E s a m) = _
    rw [knotRC_big ho N z E n, restRt_old ho, rcLim_old ho]
    rfl

/-- With the runtime `ovfE`, it is the knot of the main counting development and the leak-freedom development. -/
theorem knotRC_live [OvfRt] (ho : NumM.old = true) : ∀ n,
    @knotRC _ (.ofModel ovfE) T fi fns n = PureVeir.Proof.knotRC T fi fns n
  | 0 => by
    letI : NumRt := .ofModel ovfE
    show rcLim T fi [] (restRt fun _ _ _ => .fail none) = PureVeir.Proof.rcLim T fi [] fun _ _ _ => .fail none
    rw [restRt_old ho, rcLim_old ho]
  | n + 1 => by
    letI : NumRt := .ofModel ovfE
    show rcLim T fi [] (fun s a m => match fns.find? (fun q => q.1 == s) with
      | some q => runFuncCFG T (@knotRC _ (.ofModel ovfE) T fi fns n) q.2.1 q.2.2 a m
      | none => restRt ovfE s a m) = _
    rw [knotRC_live ho n, restRt_old ho, rcLim_old ho]
    rfl

end

/-! ## No number objects -/

/-- The mode of the leak-freedom development: the `pg_dec` of `compileProgRC`, and no number objects. -/
def liveMode : NumM := ⟨true, .none, True, False, False, fun _ h => nomatch h⟩

/-- The runtime that fails meets the contract. -/
theorem rtCnt_fail [NumM] (N : NatRep) : RtCnt N fun _ _ _ => .fail none :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨_, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨_, rfl⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨_, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨_, rfl⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨_, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨_, rfl⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨_, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨_, rfl⟩,
    fun _ _ _ _ => .inl ⟨_, rfl⟩, fun _ _ _ _ => .inl ⟨_, rfl⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨_, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨_, rfl⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨_, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨_, rfl⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => .inl ⟨_, rfl⟩, fun _ _ _ _ _ _ => .inl ⟨_, rfl⟩⟩

/-- **The theorem of the leak-freedom development**(`Live.rcMain_num_freed`), the same statement. -/
theorem live_num_freed [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {Cs Bs : List Name} (h : rcFragB ds Cs Bs = true)
    (hcomp : compB ds = true) {root : Name} (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (n : Nat) :
    OkOrFail (PureVeir.Proof.knotRC T fi (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (fun r => RunNum k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        m.objects.size ≤ i → o.frame = none → o.live = false) := by
  letI : NumM := liveMode
  letI : LiveB := ⟨m.objects.size⟩
  letI : NumRt := .ofModel ovfE
  rw [← knotRC_live (show NumM.old = true from rfl)]
  refine (rcMain_num_run hT8 hT hT16 hT64 hTp fi fuel h hcomp (fun h => absurd rfl h)
    (fun h => nomatch h) (rtCnt_ovfE _) hroot har hrun hcost hinv hgl (fun _ => Nat.le_refl _) n).mono ?_
  rintro r ⟨p, hp, hr, hi, hn, U, G, hch, -, hb⟩
  rcases hn with ⟨hk, hpk⟩ | ⟨hk, -⟩
  · have hpk : p = 2 * k + 1 := hpk
    subst hpk
    refine ⟨⟨hk, hr, [], [], ⟨⟨by simp, by simp, by simp⟩, by simp, by simp, by simp, fun p hp => ?_, by simp⟩,
      fun p hp => ?_⟩, fun i o hi hb hf =>
        CHeapX.none_of_box trivial (fun h => nomatch h) hch (by omega) hi hb hf⟩
    all_goals
      simp only [List.flatMap_nil, List.append_nil, List.mem_singleton] at hp
      subst hp; exact .inl (by omega)
  · obtain ⟨e, -, -, c, -, hc⟩ := hb hk
    exact hc.elim

/-- **The theorem of the leak-freedom development for programs with erased arguments** (`Live.rcMainE_num_freed`). -/
theorem liveE_num_freed [OvfRt] {e : FVarId} {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {Cs Bs : List Name} (hok : ds.all (okD e) = true)
    (h : rcFragB (ds.map (subD e)) Cs Bs = true) (hcomp : compB (ds.map (subD e)) = true)
    {root : Name} (hroot : root ∈ (ds.map (subD e)).map (·.name))
    (har : arC (ds.map (subD e)) root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC (ds.map (subD e))) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (n : Nat) :
    OkOrFail (PureVeir.Proof.knotRC T fi (fueled fuel (tableC (ds.map (subD e)) Cs Bs)) n
        (sym (mangle (nameStr root))) #[] m)
      (fun r => RunNum k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        m.objects.size ≤ i → o.frame = none → o.live = false) :=
  live_num_freed hT8 hT hT16 hT64 hTp fi fuel h hcomp hroot har (callDecl_subD hok hrun) hcost hinv hgl n

/-! ## Number objects with count 0 -/

/-- A number object of VeIR's runtime starts with the header of count 0. -/
theorem limb_header {m : MemoryState} {a n : Nat} (h : limbRep.At m a n) :
    BytesVal m a 8 (headerWord 250 0) := by
  obtain ⟨-, d, ls, ho, -, -⟩ := h
  exact BytesVal.of_scalarAt ho.header.2.2.1

/-- A number object with count 0 is one of VeIR's runtime. -/
theorem limb_of_cNum [NumM] {m : MemoryState} {e : CEnt} {n : Nat} (hc : CNum m e 0) (h : cntRep.At m e.a n) :
    limbRep.At m e.a n :=
  limbAt_of_cnt h hc.count hc.mid hc.tag

theorem cnt_of_limb {m : MemoryState} {a n : Nat} (h : NatObj limbRep m a n) : NatObj cntRep m a n :=
  h.imp id fun h => ⟨h.1, cntAt_of_limbAt h.2⟩

section
variable [NumM] {m : MemoryState} {p : Pointer} {a : Nat}

theorem limb_of_arg (hz : NumM.cnt = .zero) {inc : Prop} (h : NatObj cntRep m p.address.toNat a)
    (hp : NumArg inc m p) : NatObj limbRep m p.address.toNat a := by
  rcases h with h | ⟨h63, h⟩
  · exact .inl h
  · refine .inr ⟨h63, ?_⟩
    rcases hp with hp | ⟨e, n, c, he, hc, hcn, -⟩
    · have := (cntRep.tag h).2.1; omega
    · obtain ⟨rfl, -⟩ := hcn.eq_zero (by rw [hz]; exact fun h => nomatch h)
      rw [← he] at h ⊢
      exact limb_of_cNum hc h

/-- A new number of VeIR's runtime is a number object with count 0. -/
theorem newNum_of_limb (hz : NumM.cnt = .zero) (ht : ¬ NumM.tidy) (hns : ¬ NumM.start) {m' : MemoryState} {a n : Nat}
    (hg : Grow m m') (hi' : HeapInv m') (hn' : limbRep.At m' a n) (h : NumNew m m' a) :
    ∃ e : CEnt, e.a = a ∧ NewNum m m' e := by
  obtain ⟨i, j, b0, s0, sd, d, l, hi, hj, hij, hoi, hs0, hoj, h16, h24, hb0, hb1⟩ := h
  have hh := limb_header hn'
  obtain ⟨h63, d', ls, ho, hN, hl⟩ := id hn'
  have hlt := objAt_lt hoi
  have el : l = ls.length := (rd_of_bytesVal h16).symm.trans (rd_of_bytesVal (BytesVal.of_scalarAt ho.size))
  subst el
  have hl1 : 1 ≤ ls.length := by
    cases ls with
    | nil => rw [← hl] at h63; simp [Mpn.lval] at h63
    | cons => simp
  have ha0 : a ≠ 0 := by
    obtain ⟨o, h1, -, -, h2, h3, -⟩ := hoi
    have := (hi'.2 o (Array.mem_of_getElem? h1)).2 (by omega); omega
  have hmid : BytesVal m' (a + 4) 3 0 := by
    refine ⟨by decide, fun x hx => ?_⟩
    simp only [leBytes_length] at hx
    have := hh.2 (4 + x) (by simp; omega)
    rw [show a + 4 + x = a + (4 + x) by omega, this, leBytes_getElem, leBytes_getElem]
    congr 1
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;> decide
  have hcN : CNum m' ⟨a, [numWord j], i, s0⟩ 0 := by
    refine ⟨ho.header.2.2.2, ha0, hs0, hoi, fun k o hk hb hf hl hp => ?_,
      PureVeir.Proof.RcBig.headerBytes hh, BytesVal.of_scalarAt (limbRep.tag hn').2.2, hmid, hg.excl_new hoi hi,
      ⟨j, b0, sd, d, ls.length, rfl, fun h => hij h.symm, hoj, h16, h24, ⟨hl1, hb0, hb1⟩, hg.excl_new hoj hj⟩,
      fun h => absurd h hns⟩
    apply Classical.byContradiction
    intro hki
    have hb' : o.base.toNat = a := hb
    have := hg.excl_new hoi hi k o hk hki hp
    omega
  refine ⟨_, rfl, hg, ⟨0, hcN, by simp [CntOK, hz]⟩, fun k hk => ?_, fun h => absurd h ht⟩
  rw [idxs_num rfl] at hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> assumption

/-- **A result of a runtime with numbers of count 0.** -/
theorem cntMem_of_good (hz : NumM.cnt = .zero) (ht : ¬ NumM.tidy) (hns : ¬ NumM.start) {args : Array RuntimeValue}
    {A : Pointer → Prop} {n : Nat} (hA : ∀ x : Pointer, RuntimeValue.addr (.val x) ∈ args → A x)
    {r : MemoryState × Array RuntimeValue} (hi : HeapInv r.1) (hg : RtGood args m r)
    (hr : ∃ x : Pointer, r.2 = #[.addr (.val x)] ∧ NatObj limbRep r.1 x.address.toNat n) :
    CntMem A m r ∧ ∃ x : Pointer, r.2 = #[.addr (.val x)] ∧ NatObj cntRep r.1 x.address.toNat n := by
  obtain ⟨x, hrx, hn⟩ := hr
  refine ⟨⟨hi, ?_⟩, x, hrx, cnt_of_limb hn⟩
  have hq : Quiet m r.1 := ⟨hg.1, fun h => absurd h ht⟩
  rcases hn with ⟨-, hbx⟩ | ⟨-, hn⟩
  · refine .inl ⟨hq, fun y hy => ?_⟩
    rw [hrx] at hy
    simp only [Array.mk.injEq, List.cons.injEq, RuntimeValue.addr.injEq, and_true] at hy
    cases hy; rw [hbx]; unfold boxWord; omega
  · have hev := (limbRep.tag hn).2.1
    rcases hg.2 x hrx with h | h | h
    · omega
    · refine .inr (.inl ⟨x, hrx, hA x h, hev, r.1, hq, ⟨rfl, rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ =>
        ⟨0, PureVeir.Proof.RcBig.headerBytes (limb_header hn), by simp [CntOK, hz]⟩⟩)
    · obtain ⟨e, he, hnew⟩ := newNum_of_limb hz ht hns hg.1 hi hn h
      exact .inr (.inr ⟨x, e, hrx, he, hnew⟩)

/-- **The hypotheses of the big-number development on the runtime give the contract**, in a mode with numbers of count 0. -/
theorem rtCnt_of_models (hz : NumM.cnt = .zero) (ht : ¬ NumM.tidy) (hns : ¬ NumM.start) {E : CallOracle}
    (hM : RtModels limbRep E) (hG : RtGoodN limbRep E) : RtCnt cntRep E := by
  have f2 : ∀ {s : String} {P : Nat → Nat → Prop} {op : Nat → Nat → Nat}, s ∈ PureVeir.Proof.RcBig.twoNames →
      (∀ a b, P a b → (2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b) ∨ s = "lean_nat_pow" ∨ s = "lean_nat_shiftl" ∨
        s = "lean_nat_gcd") →
      (∀ (m : MemoryState) (p q : Pointer) (a b : Nat), HeapInv m → NatObj limbRep m p.address.toNat a →
        NatObj limbRep m q.address.toNat b → P a b → OkOrFail (E (sym s) #[.addr (.val p), .addr (.val q)] m)
          fun r => PureVeir.Proof.RtAlloc m r.1 ∧ ∃ x : Pointer, r.2 = #[.addr (.val x)] ∧
            NatObj limbRep r.1 x.address.toNat (op a b)) → CFn2 cntRep (E (sym s)) P op := by
    intro s P op hs hP hf m p q a b hinv ha hb hp hq _ hab
    have ha' := limb_of_arg hz ha hp
    have hb' := limb_of_arg hz hb hq
    rcases hf m p q a b hinv ha' hb' hab with h | ⟨r, hr, h1, h2⟩
    · exact .inl h
    · exact .inr ⟨r, hr, cntMem_of_good hz ht hns (fun x hx => by simpa using hx) h1.heap
        (hG.two s hs m p q a b hinv ha' hb' (hP a b hab) r hr) h2⟩
  have fc : ∀ {s : String} {rel : Nat → Nat → Bool}, NatCmp2 limbRep (E (sym s)) rel →
      CCmp2 cntRep (E (sym s)) rel := by
    intro s rel hf m p q a b hinv ha hb hp hq _ hab
    refine (hf m p q a b hinv (limb_of_arg hz ha hp) (limb_of_arg hz hb hq) hab).mono ?_
    rintro r ⟨h1, h2⟩
    refine ⟨⟨by rw [h1]; exact hinv, .inl ⟨⟨by rw [h1]; exact Grow.refl m, fun h => absurd h ht⟩,
      fun x hx => ?_⟩⟩, h2⟩
    rw [h2] at hx; simp at hx
  refine ⟨f2 (by decide) (fun _ _ h => .inl h) hM.add, f2 (by decide) (fun _ _ h => .inl h) hM.sub,
    f2 (by decide) (fun _ _ h => .inl h) hM.mul, f2 (by decide) (fun _ _ h => .inl h) hM.div,
    f2 (by decide) (fun _ _ h => .inl h) hM.mod, fc hM.eq, fc hM.lt, fc hM.le, fun m x hinv hx => ?_,
    fun m x y hinv => ?_,
    f2 (by decide) (fun _ _ _ => .inr (.inl rfl)) fun m p q a b h1 h2 h3 _ => hM.pow m p q a b h1 h2 h3,
    f2 (by decide) (fun _ _ _ => .inr (.inr (.inl rfl))) fun m p q a b h1 h2 h3 _ =>
      hM.shiftl m p q a b h1 h2 h3,
    f2 (by decide) (fun _ _ h => .inl h) hM.shiftr,
    fun o => f2 (by cases o <;> decide) (fun _ _ h => .inl h) (hM.bit o),
    f2 (by decide) (fun _ _ _ => .inr (.inr (.inr rfl))) fun m p q a b h1 h2 h3 _ => hM.gcd m p q a b h1 h2 h3,
    fun m p a hinv ha hp => ?_⟩
  · rcases hM.usizeToNat m x hinv hx with h | ⟨r, hr, h1, h2⟩
    · exact .inl h
    · exact .inr ⟨r, hr, cntMem_of_good hz ht hns (fun x hx => by simp at hx) h1.heap (hG.word m _ hinv hx r hr) h2⟩
  · rcases hM.overflowMul m x y hinv with h | ⟨r, hr, h1, h2⟩
    · exact .inl h
    · exact .inr ⟨r, hr, cntMem_of_good hz ht hns (fun x hx => by simp at hx) h1.heap (hG.ovf m _ _ hinv r hr) h2⟩
  · have ha' := limb_of_arg hz ha hp
    rcases hM.log2 m p a hinv ha' with h | ⟨r, hr, h1, h2⟩
    · exact .inl h
    · exact .inr ⟨r, hr, cntMem_of_good hz ht hns (fun x hx => by simpa using hx) h1.heap
        (hG.log2 m p a hinv ha' r hr) h2⟩

end

end PureVeir.Proof.RcMain.Free
