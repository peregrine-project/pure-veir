module

public import PureVeir.Proof.RcFree.Joint
public import PureVeir.Proof.RcBig.BigRt
import all Veir.Interpreter.Memory

/-!
# The theorems of the big-number development from the run theorem of this file

* `rcMain_num_zero`: the run theorem for numbers with count 0, for either `pg_dec`.
* `big_num`: `RcBig.RcMain.rcMain_num` for the representation `limbRep`.
* `big_link`: `RcBig.RcLink.rcBig_link`, the same statement. `rcBig_interp` and `rcBig_module` use no more
  than it.

The link of the knot to VeIR's interpreter (`knotRC_le_interp`) is that of the big-number development; it is about the knot and
does not use the rules.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open PureVeir.Proof.RcBig (Grow NumNew RtGood RtGoodN altNB tagsNB)
open PureVeir.Proof.Mpn (limbRep KernelRuns KernelNLA moduleFull guardOracle guardOracle_le)
open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof

/-- The result of a run is that of the big-number development. -/
theorem runNumN_of [NumM] {k p : Nat} {r : MemoryState × Array RuntimeValue} (hp : p < 2 ^ 64)
    (hr : r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)]) (hi : HeapInv r.1) (hn : NatObj cntRep r.1 p k)
    (hb : 2 ^ 63 ≤ k → ∃ e : CEnt, e.a = p ∧ CNum r.1 e 0) (rt : CallOracle) :
    @PureVeir.Proof.RcBig.RcMain.RunNumN ⟨limbRep, True, rt⟩ limbRep k r := by
  letI : PureVeir.Proof.RcBig.NumMode := ⟨limbRep, True, rt⟩
  rcases hn with ⟨hk, hpk⟩ | ⟨hk, hat⟩
  · have hpo : p % 2 = 1 := by rw [hpk]; unfold boxWord; omega
    have hv : ∀ q ∈ [p] ++ ([] : List CEnt).flatMap CEnt.ws,
        PureVeir.Proof.RcBig.URef [] [] r.1 q := fun q hq => by
      simp only [List.flatMap_nil, List.append_nil, List.mem_singleton] at hq
      subst hq; exact .inl hpo
    exact ⟨p, hp, hr, .inl ⟨hk, hpk⟩, hi, [], [],
      ⟨⟨by simp, by simp, by simp⟩, by simp, by simp, by simp, hv, by simp, by simp⟩, hv⟩
  · obtain ⟨e, rfl, hc⟩ := hb hk
    have hl := limb_of_cNum hc hat
    have hse := hc.size
    have hlt := PureVeir.Proof.RcBig.lt_of_objAt hc.obj
    obtain ⟨j, b, s, d, l, -, hji, hoj, h16, h24, ⟨-, hb1, hb2⟩, hx⟩ := hc.arr
    obtain ⟨o, ho1, -, -, ho2, ho3, -⟩ := id hc.obj
    have hU : PureVeir.Proof.RcBig.NumObj [⟨e.a, [], e.i, e.s⟩] r.1 ⟨e.a, [], e.i, e.s⟩ :=
      ⟨hc.even, hc.ne0, hse, hc.obj, ⟨0, hc.count, fun _ => rfl⟩, fun _ => limb_header hl, hc.tag, hc.excl,
        ⟨j, b, s, d, l, hoj, h16, h24, ⟨hb1, hb2⟩, fun f hf => by
          rw [List.mem_singleton.mp hf]
          have := hx e.i o ho1 (fun h => hji h.symm) (by omega)
          exact ⟨hji, by show b + s ≤ e.a ∨ e.a + e.s ≤ b; omega⟩⟩⟩
    have hv : ∀ q ∈ [e.a] ++ ([] : List CEnt).flatMap CEnt.ws,
        PureVeir.Proof.RcBig.URef [⟨e.a, [], e.i, e.s⟩] [] r.1 q := fun q hq => by
      simp only [List.flatMap_nil, List.append_nil, List.mem_singleton] at hq
      subst hq; exact .inr (.inr ⟨rfl, _, List.mem_singleton.mpr rfl, rfl, rfl, by simp, hU⟩)
    refine ⟨e.a, hp, hr, .inr ⟨hk, hl⟩, hi, [⟨e.a, [], e.i, e.s⟩], [],
      ⟨⟨by simp, fun f hf => ?_, fun f hf f' hf' hne => ?_⟩, by simp, by simp, by simp, hv, fun f hf => ?_,
        fun f hf => ?_⟩, hv⟩
    · rw [List.mem_singleton.mp hf]; show 8 ≤ e.s; omega
    · rw [List.mem_singleton.mp hf, List.mem_singleton.mp hf'] at hne; exact absurd rfl hne
    · rw [List.mem_singleton.mp hf]; exact ⟨o, ho1, ho2, ho3⟩
    · rw [List.mem_singleton.mp hf]; exact hlt

/-- **The run theorem for numbers with count 0**, for either `pg_dec` (`NumM.old`): the right number, and a
    counted heap of the big-number development whose only reference from outside is the result. -/
theorem rcMain_num_zero [NumM] [NumRt] (hz : NumM.cnt = .zero) (ht : ¬ NumM.tidy) (hns : ¬ NumM.start)
    {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {Cs Bs : List Name} (h : rcFragB ds Cs Bs = true)
    (hcomp : compB ds = true) (htag : tagsNB ds = true)
    (hbig : NumM.old = false → "pg_free_big" ∉ namesC ds Cs Bs)
    (hM : RtModels limbRep NumRt.rt) (hG : RtGoodN limbRep NumRt.rt) {root : Name}
    (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (n : Nat) (rt : CallOracle) :
    OkOrFail (knotRC T fi (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (@PureVeir.Proof.RcBig.RcMain.RunNumN ⟨limbRep, True, rt⟩ limbRep k) := by
  letI : LiveB := ⟨0⟩
  refine (rcMain_num_run hT8 hT hT16 hT64 hTp fi fuel h hcomp (fun _ => htag) hbig (rtCnt_of_models hz ht hns hM hG)
    hroot har hrun hcost hinv hgl (fun h => absurd h ht) n).mono ?_
  rintro r ⟨p, hp, hr, hi, hn, U, G, -, -, hb⟩
  refine runNumN_of hp hr hi hn (fun hk => ?_) rt
  obtain ⟨e, -, he, c, hc, hc0⟩ := hb hk
  obtain ⟨rfl, -⟩ := hc0.eq_zero (by rw [hz]; exact fun h => nomatch h)
  exact ⟨e, he, hc⟩

/-- The mode of the big-number development: the `pg_dec` of `compileProgRC`, numbers with count 0; the runtime leaves its work
    arrays. -/
@[reducible] def bigMode' : NumM := ⟨true, .zero, False, False, False, (fun _ h => nomatch h), false, (fun h => nomatch h)⟩

/-- `compileProgRCN` with the runtime of VeIR functions: the new `pg_dec`, numbers with count 0. -/
@[reducible] def bigModeN : NumM := ⟨false, .zero, False, False, False, (fun h => nomatch h), false, (fun h => nomatch h)⟩

/-- **The run theorem of the big-number development** (`RcBig.RcMain.rcMain_num` for the representation `limbRep` of VeIR's
    runtime). -/
theorem big_num {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {Cs Bs : List Name} (h : rcFragB ds Cs Bs = true)
    (hcomp : compB ds = true) (htag : tagsNB ds = true) {E : CallOracle}
    (hM : RtModels limbRep E) (hG : RtGoodN limbRep E) {root : Name}
    (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (n : Nat) :
    OkOrFail (@PureVeir.Proof.RcBig.knotRC ⟨limbRep, True, E⟩ T fi (fueled fuel (tableC ds Cs Bs)) n
        (sym (mangle (nameStr root))) #[] m)
      (@PureVeir.Proof.RcBig.RcMain.RunNumN ⟨limbRep, True, E⟩ limbRep k) := by
  letI : NumM := bigMode'
  letI : NumRt := .ofModel E
  rw [← knotRC_big (show NumM.old = true from rfl)]
  exact rcMain_num_zero rfl (fun h => h) (fun h => h) hT8 hT hT16 hT64 hTp fi fuel h hcomp htag (fun h => nomatch h) hM hG
    hroot har hrun hcost hinv hgl n E

section
open PureVeir.Proof.RcLink PureVeir.Proof.RcBig.RcLink
variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
  {ds : List (Decl .impure)} {Cs Bs : List Name}

/-- A run of the knot of the big-number development that returns is the run of VeIR's interpreter (the second half of the
    proof of `RcBig.RcLink.rcMain_link`; it does not use the rules). -/
theorem knot_run_interp [PureVeir.Proof.RcBig.NumMode] (hT : TOK T) (hM : RcHandlers M)
    (h : rcFragB ds Cs Bs = true) (hty : rcTypB ds Cs Bs = true) (hsh : rcShapesB M T ds Cs Bs = true)
    (hrtb : ∀ fuel, PureVeir.Proof.RcBig.RcLink.RtBelow M T (fueled fuel (tableC ds Cs Bs))) {root : Name}
    (hroot : root ∈ ds.map (·.name)) {m : MemoryState} (fi fuel n : Nat) {r : MemoryState × Array RuntimeValue}
    (hr : PureVeir.Proof.RcBig.knotRC T fi (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr root))) #[] m
      = .ok r) : interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r := by
  have hty' : typedRC (fueled fuel (tableC ds Cs Bs)) = true := by rw [typedRC_fueled]; exact hty
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hroot
  have hs : sgRt (sym (mangle (nameStr d.name))) = none := by
    obtain ⟨h1, h2, h3, h4⟩ := rcNames_sound
      (h.2 _ (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))).1
    simp [sgRt, h1, h2, h3, h4]
  have hndt : ((tableC ds Cs Bs).map (·.1)).Nodup := by
    rw [tableC_fst]
    exact List.Pairwise.map _ (fun _ _ hne e => hne (sym_inj e)) (nodupS_sound h.1.2)
  have hq := fueled_find fuel (find_of_mem hndt (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)))
  obtain ⟨rt, hrt⟩ := PureVeir.Proof.RcBig.RcLink.knotRC_nullary hty' hs hq hr
  have ha : ConfL T [] (#[] : Array RuntimeValue).toList := trivial
  exact (PureVeir.Proof.RcBig.RcLink.knotRC_le_interp hT hM (hrtb fuel) hty' (rcShapesB_sound hsh fuel) fi n
    hrt ha hr).1

/-- **`rcBig_link` of the big-number development**, the same statement, from the run theorem of this file. -/
theorem big_link (hT : TOK T) (hM : RcHandlers M)
    (hrun : Mpn.runtimeShapesB M T = true) (hglf : Mpn.glShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (hKn : KernelNLA (interpretSym M))
    (h : rcFragB ds Cs Bs = true) (hcomp : compB ds = true) (htag : tagsNB ds = true)
    (hty : rcTypB ds Cs Bs = true) (hsh : rcShapesB M T ds Cs Bs = true) {root : Name}
    (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0) {n₀ k : Nat}
    (hev : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) (F fi fuel n : Nat) :
    OkOrFail (knotBig M T F fi (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (RunBig k) ∧
    ∀ r, knotBig M T F fi (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr root))) #[] m = .ok r →
      interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunBig k r := by
  obtain ⟨pa, hTp⟩ := hT.ptr
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  obtain ⟨_, hT64⟩ := hT.int 64
  have key := big_num hT8 hT32 hT16 hT64 hTp fi fuel h hcomp htag (binRt_models (modRt_models hT hK hKn F))
    (binRt_good (modRt_good hT hK hKn F)) hroot har hev hcost hinv hgl n
  have hc : ∀ r, @PureVeir.Proof.RcBig.RcMain.RunNumN (limbMode (guardOracle (moduleFull M T F))) limbRep k r →
      RunBig k r :=
    fun r => runNumN_congr (A := limbMode (guardOracle (moduleFull M T F))) (B := bigMode) rfl Iff.rfl
  have hng := knotRC_noGuard (T := T) (moduleFull_nla (T := T) hKn F) fi (fueled fuel (tableC ds Cs Bs)) n
    (sym (mangle (nameStr root))) #[] m hnla
  have key' : OkOrFail (knotBig M T F fi (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (RunBig k) := by
    rw [show knotBig M T F fi (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr root))) #[] m = _ from hng]
    exact key.mono hc
  refine ⟨key', fun r hr => ⟨?_, ok_of key' hr⟩⟩
  rw [show knotBig M T F fi (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr root))) #[] m = _ from hng]
    at hr
  exact @knot_run_interp _ M T ds Cs Bs (limbMode (guardOracle (moduleFull M T F))) hT hM h hty hsh
    (fun _ => rtBelow_bin hT.ptr hM.alloc hrun hglf (guardOracle_le (moduleFull M T F)) _) root hroot m fi fuel n
    r hr

end

end PureVeir.Proof.RcMain.Free
