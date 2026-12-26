module

public import PureVeir.Proof.RcFree.Run
public import PureVeir.Proof.RcFree.RtCnt

/-!
# The run theorem with the verified number functions, and the big result

* `rcMain_num_dec`: one `pg_dec` of the result, by the caller, frees it: after it no heap object that the
  run allocated is live, for a result of any size.
* `rcMain_num_freed_mpn`: `rcMain_num_freed` for the runtime `cntRt (guardOracle (fullRuntime …))`; the
  hypotheses on numbers that remain are those on the kernels, `KernelRuns` and `KernelNLA`.
* `not_rtCnt_of_good`: a runtime whose numbers have count 0 (`GoodRt`, as `fullRuntime`) does not meet the
  contract `RtCnt`, as soon as it makes one number.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open PureVeir.Proof.RcBig (tagsNB)
open PureVeir.Proof.RcBig.MpnG (GoodRt)
open PureVeir.Proof.Mpn (guardOracle limbRep fullRuntime KernelRuns KernelNLA Wrapper)
open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data

attribute [local instance] cntMode

/-- With no reference from outside, no counted object is live. -/
theorem CHeapX.none_of_nil [NumM] [LiveB] (hon : NumM.tidy) (hcn : NumM.cnt ≠ .zero) {U G : List CEnt} {m : MemoryState}
    (h : CHeap U m G []) {i : Nat} {o : MemoryObject} (hi : m.objects[i]? = some o) (hb : LiveB.b ≤ i)
    (hf : o.frame = none) : o.live = false := by
  cases hl : o.live with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨e, he, -⟩ := (h.live hon).all i o hi hb hf hl (by simp)
    have hr := (CHeapX.reach hon h e he).resolve_right fun h' => h' (h.tight hcn he)
    clear hi he
    induction hr with
    | root e he hT => cases hT
    | step e₁ e₂ _ _ _ ih => exact ih

variable [StartM]

/-- **One `pg_dec` of the result frees it**: the run of `root` and then `pg_dec` of its result, in the
    counted knot at any level `n'`, fails or leaves no heap object of the run live, for a number of any
    size. The premises are those of `rcMain_num_freed`. -/
theorem rcMain_num_dec [NumRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {Cs Bs : List Name} (h : rcFragB ds Cs Bs = true)
    (hcomp : compB ds = true) (htag : tagsNB ds = true) (hbig : "pg_free_big" ∉ namesC ds Cs Bs)
    (hC : RtCnt cntRep NumRt.rt) {root : Name} (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (n n' : Nat) :
    OkOrFail (knotRC T fi (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr root))) #[] m >>= fun r =>
        knotRC T fi (fueled fuel (tableC ds Cs Bs)) n' (sym "pg_dec") r.2 r.1)
      (fun r => ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o → m.objects.size ≤ i →
        o.frame = none → o.live = false) := by
  letI : LiveB := ⟨m.objects.size⟩
  have hS := callSpecC_of_rcCheck hT8 hT hT16 hT64 hTp fi fuel h hcomp (fun _ => htag) (fun _ => hbig) hC n root hroot
  have hs := hS.spec [] [] [] [] [] 0 m m [] (CountView.refl _ m).toD hinv hgl rfl (by simp [har])
    (fun j h1 _ => absurd h1 (Nat.not_lt_zero j)) (fun _ h => by cases h)
    (cHeap_init m fun _ => Nat.le_refl _) cClosed_init
    (by simpa [total] using hcost) ⟨⟨n₀, _, hrun⟩, by simp⟩
  refine hs.bind ?_
  rintro ⟨m', rs⟩ ⟨w, -, -, p, hr, hp, U, m₀', D', G, -, -, -, -, hch, -, -⟩
  simp only at hr hch
  subst hr
  obtain ⟨-, hdec, hfree, -⟩ := knotRC_rt T fi (noBig_table (fun _ => hbig) fuel) n'
  refine (decCall_spec hT8 hT hT16 hTp fi hdec hfree hch hp).mono ?_
  rintro r ⟨-, G', -, hch', -⟩
  exact fun i o hi hb hf => CHeapX.none_of_nil trivial (fun h => nomatch h) hch' hi hb hf

/-- **The run theorem with the verified number functions**: `rcMain_num_freed` for the runtime
    `fullRuntime` of the addition development to the full number-runtime development with counts (`cntRt`) and the model of `pg_free_big`, in the mode that
    does not ask that the digits of a number start their object. -/
theorem rcMain_num_freed_mpn (hns : ¬ StartM.start) {W : Wrapper} (hW : W.Ok) {T : MTy → Veir.TypeAttr}
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (F : Nat) {K : CallOracle}
    (hK : KernelRuns K) (hKn : KernelNLA K) (fi fuel : Nat)
    {ds : List (Decl .impure)} {Cs Bs : List Name} (h : rcFragB ds Cs Bs = true)
    (hcomp : compB ds = true) (htag : tagsNB ds = true) (hbig : "pg_free_big" ∉ namesC ds Cs Bs)
    {root : Name} (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (n : Nat) :
    OkOrFail (@knotRC cntMode (.ofModel (cntRt (guardOracle (fullRuntime W T F K)))) T fi
      (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr root))) #[] m) (RunFreed m.objects.size k) := by
  letI : NumRt := .ofModel (cntRt (guardOracle (fullRuntime W T F K)))
  have hC : RtCnt cntRep NumRt.rt := rtCnt_fullRuntime hns hW hTi hTp F hK hKn
  obtain ⟨_, h8⟩ := hTi 8
  obtain ⟨_, h16⟩ := hTi 16
  obtain ⟨_, h32⟩ := hTi 32
  obtain ⟨_, h64⟩ := hTi 64
  obtain ⟨_, hp⟩ := id hTp
  exact rcMain_num_freed h8 h32 h16 h64 hp fi fuel h hcomp htag hbig hC hroot har hrun hcost hinv hgl n

/-- **A runtime whose numbers have count 0 does not meet the contract**, when it makes a number from one
    machine word. The hypothesis `GoodRt` holds for `fullRuntime` (`fullRuntime_good`). -/
theorem not_rtCnt_of_good {E : CallOracle} (h : GoodRt E) {m : MemoryState} {x : BitVec 64}
    {r : MemoryState × Array RuntimeValue} (hinv : HeapInv m) (hn : NLA m) (hx : 2 ^ 63 ≤ x.toNat)
    (hr : E (sym "lean_big_usize_to_nat") #[.int 64 (.val x)] m = .ok r) : ¬ RtCnt cntRep E := by
  intro hC
  have ok : ∀ {Q : MemoryState × Array RuntimeValue → Prop},
      OkOrFail (E (sym "lean_big_usize_to_nat") #[.int 64 (.val x)] m) Q → Q r := fun hq => by
    rcases hq with ⟨e, he⟩ | ⟨r', he, hq⟩
    · rw [hr] at he; cases he
    · rw [hr] at he; cases he; exact hq
  obtain ⟨-, a, ha, hra, hna, -⟩ := ok (h.word m x hinv hn hx)
  obtain ⟨⟨-, hc⟩, -⟩ := ok (hC.word m x hinv hx)
  have hPa : (ptrAt a).address.toNat = a := ptrAt_address ha
  rcases hna with ⟨h1, -⟩ | ⟨-, hat⟩
  · omega
  have hev := (limbRep.tag hat).2.1
  rcases hc with ⟨-, hodd⟩ | ⟨p, -, hf, -⟩ | ⟨p, e, hp, hea, hN⟩
  · have := hodd (ptrAt a) (by rw [hra]; rfl)
    rw [hPa] at this; omega
  · exact hf
  · rw [hra] at hp
    have hpp : p = ptrAt a := by
      simp only [Mpn.argPtr, Array.mk.injEq, List.cons.injEq, RuntimeValue.addr.injEq, LLVM.Ptr.val.injEq,
        and_true] at hp
      exact hp.symm
    rw [hpp, hPa] at hea
    obtain ⟨-, d, ls, ho, -, -⟩ := hat
    have h0 := ho.header.2.2.1.2.2 0 (by simp)
    obtain ⟨c, hcn, hk⟩ := hN.num
    obtain rfl : c = 1 := hk
    have h1 := hcn.count.2 0 (by simp)
    rw [hea, h0, leBytes_getElem, leBytes_getElem] at h1
    injection h1 with h2 _
    exact absurd h2 (by decide)

end PureVeir.Proof.RcMain.Free
