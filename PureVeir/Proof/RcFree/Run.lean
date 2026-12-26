module

public import PureVeir.Proof.RcMain.RunP
public import PureVeir.Proof.RcMain.ErasedP
public import PureVeir.Proof.RcFree.ProgKnot

/-!
# The right number of any size, and every object but the result freed

`rcMain_num_run`: the run theorem in every mode of the number objects (`NumM`, `Obj.lean`): the number `k` and
the counted heap at the end. `Joint.lean` has the theorems of the big-number development and the leak-freedom development from it.

`rcMain_num_freed`, in the mode `cntMode` of `compileProgRCN`: a program that passes the checks and whose
`root` (no parameters) returns the number
`k` in λpure: every run of the emitted `root` in the counted knot fails or returns the number `k` of any
size (`RunFreed`):
* `k < 2^63`: the result is the box `2k+1`, and every heap object that the run allocated is dead;
* `2^63 ≤ k`: the result is the address of a number object with count 1 whose digits are those of `k`, and
  every live heap object that the run allocated is that number object or its digit array. The caller owns
  the one reference: a `pg_dec` of it frees the two (`Dec.lean`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open PureVeir.Proof.RcBig (altNB tagsNB)
open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data

/-- **The run theorem in every mode, for any oracle `call` that meets the specification of `root`**: the result is the
    number `k`, the only reference from outside to the
    counted heap at the end; a number of `2^63` or more is a number object of that heap, with the count of
    the mode. `hb` is asked only of a tidy mode. -/
theorem rcMain_num_run_spec [NumM] [LiveB] {call : CallOracle}
    {ds : List (Decl .impure)} {Cs Bs : List Name} (h : rcFragB ds Cs Bs = true) {root : Name}
    (hS : CallSpecC (rtF ds) (RC.rcProg (progC ds) true) call root (arC ds root) (costF (progC ds) root)
      (PreE (progC ds) Cs (arC ds) root)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hb : NumM.tidy → m.objects.size ≤ LiveB.b) :
    OkOrFail (call (sym (mangle (nameStr root))) #[] m) fun r =>
      ∃ p, p < 2 ^ 64 ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ HeapInv r.1 ∧ NatObj cntRep r.1 p k ∧
        ∃ U G, CHeap U r.1 G [p] ∧ CClosed G [p] ∧
          (2 ^ 63 ≤ k → ∃ e ∈ G, e.a = p ∧ ∃ c, CNum r.1 e c ∧ CntOK (refs G [p] p) c) := by
  have hs := hS.spec [] [] [] [] [] 0 m m [] (CountView.refl _ m).toD hinv hgl rfl (by simp [har])
    (fun j h1 _ => absurd h1 (Nat.not_lt_zero j)) (fun _ h => by cases h)
    (cHeap_init m hb) cClosed_init
    (by simpa [total] using hcost) ⟨⟨n₀, _, hrun⟩, by simp⟩
  refine OkOrFail.mono hs ?_
  rintro r ⟨w, ⟨n', hw⟩, -, p, hr, hp, U, m₀', D', G, hv', hinv', -, hrel, hch, hcl, -⟩
  -- the pass changes no result
  have hE := (RCPass.erase_aux (RC.rcProg (progC ds) true) ⟨(primErase_progC ds).prims⟩ n').2.2.1 root [] w hw
  rw [eraseProg_rcProg_init, RCPass.eraseProg_of_noRC (noRC_progC h)] at hE
  have hwk : RCPass.eraseVal w = .num k := callDecl_det (by exact hE) hrun
  have hwn : w = .num k := by
    cases w <;> simp [RCPass.eraseVal] at hwk ⊢; exact hwk
  subst hwn
  have hno : NatObj (rtF ds).nat m₀' p k := by simpa only [RObj] using hrel
  replace hno : NatObj cntRep m₀' p k := hno
  have hpG := hcl p (by simp)
  refine ⟨p, hp, hr, hv'.heapInv hinv', hch.natObj hv' hpG hno, U, G, hch, hcl, fun hk => ?_⟩
  rcases hno with ⟨hk', -⟩ | ⟨-, hat⟩
  · omega
  · have hev := (cntRep.tag hat).2.1
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hpG.resolve_left (by omega))
    exact ⟨e, he, rfl, hch.cNum_of_at hv' he hat⟩

/-- **The run theorem in every mode**: the result is the number `k`, the only reference from outside to the
    counted heap at the end; a number of `2^63` or more is a number object of that heap, with the count of
    the mode. `hbig` is asked only for the `pg_dec` that calls `pg_free_big`, `htag` only when there are number objects, `hb` only of a tidy mode. -/
theorem rcMain_num_run [NumM] [LiveB] [NumRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {Cs Bs : List Name} (h : rcFragB ds Cs Bs = true)
    (hcomp : compB ds = true) (htag : NumM.cnt ≠ .none → tagsNB ds = true)
    (hbig : NumM.old = false → "pg_free_big" ∉ namesC ds Cs Bs)
    (hC : RtCnt cntRep NumRt.rt) {root : Name} (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hb : NumM.tidy → m.objects.size ≤ LiveB.b) (n : Nat) :
    OkOrFail (knotRC T fi (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr root))) #[] m) fun r =>
      ∃ p, p < 2 ^ 64 ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ HeapInv r.1 ∧ NatObj cntRep r.1 p k ∧
        ∃ U G, CHeap U r.1 G [p] ∧ CClosed G [p] ∧
          (2 ^ 63 ≤ k → ∃ e ∈ G, e.a = p ∧ ∃ c, CNum r.1 e c ∧ CntOK (refs G [p] p) c) :=
  rcMain_num_run_spec h (callSpecC_of_rcCheck hT8 hT hT16 hT64 hTp fi fuel h hcomp htag hbig hC n root hroot)
    har hrun hcost hinv hgl hb

attribute [local instance] cntMode

variable [StartM]

/-- The result `r` of a run from a memory with `b` objects that returns the number `k` and frees every
    object but the result. -/
def RunFreed (b k : Nat) (r : MemoryState × Array RuntimeValue) : Prop :=
  ∃ p, p < 2 ^ 64 ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ HeapInv r.1 ∧ NatObj cntRep r.1 p k ∧
    ((k < 2 ^ 63 ∧ p = 2 * k + 1 ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        b ≤ i → o.frame = none → o.live = false) ∨
     (2 ^ 63 ≤ k ∧ ∃ e : CEnt, e.a = p ∧ CNum r.1 e 1 ∧ ∀ (i : Nat) (o : MemoryObject),
        r.1.objects[i]? = some o → b ≤ i → o.frame = none → o.live = true → i ∈ idxs e))

/-- **The right number, and every object but the result freed, for any oracle `call` that meets the specification of
    `root`.** -/
theorem rcMain_num_freed_spec {call : CallOracle}
    {ds : List (Decl .impure)} {Cs Bs : List Name} (h : rcFragB ds Cs Bs = true) {root : Name} {m : MemoryState}
    (hS : letI : LiveB := ⟨m.objects.size⟩
      CallSpecC (rtF ds) (RC.rcProg (progC ds) true) call root (arC ds root) (costF (progC ds) root)
        (PreE (progC ds) Cs (arC ds) root)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) (hinv : HeapInv m) (hgl : GlobalsOK m) :
    OkOrFail (call (sym (mangle (nameStr root))) #[] m) (RunFreed m.objects.size k) := by
  letI : LiveB := ⟨m.objects.size⟩
  refine (rcMain_num_run_spec h hS har hrun hcost hinv hgl (fun _ => Nat.le_refl _)).mono ?_
  rintro r ⟨p, hp, hr, hi, hn, U, G, hch, -, hb⟩
  refine ⟨p, hp, hr, hi, hn, ?_⟩
  rcases hn with ⟨hk, hpk⟩ | ⟨hk, -⟩
  · have hpk : p = 2 * k + 1 := hpk
    exact .inl ⟨hk, hpk, fun i o hi hb hf =>
      CHeapX.none_of_box trivial (fun h => nomatch h) hch (by omega) hi hb hf⟩
  · obtain ⟨e, he, rfl, c, hc, -⟩ := hb hk
    obtain ⟨-, h1, h2⟩ := CHeapX.only_num trivial rfl hch he hc
    exact .inr ⟨hk, e, rfl, h1, h2⟩

/-- **The right number of any size, and every object but the result freed.** Hypotheses: the types of the
    target; the computed checks on the program (`rcFragB`, `compB`, `tagsNB`, and that it has no symbol
    `pg_free_big`); the contract `RtCnt` of the runtime's entry points; the value `k` of `root` in λpure;
    a budget below `2^32`; a well-formed start memory. A run may fail (allocation fails, the call depth `n`
    or the fuel is exhausted, or an entry point fails); nothing is stated about the memory of a failed
    run. -/
theorem rcMain_num_freed [NumRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {Cs Bs : List Name} (h : rcFragB ds Cs Bs = true)
    (hcomp : compB ds = true) (htag : tagsNB ds = true) (hbig : "pg_free_big" ∉ namesC ds Cs Bs)
    (hC : RtCnt cntRep NumRt.rt) {root : Name} (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (n : Nat) :
    OkOrFail (knotRC T fi (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (RunFreed m.objects.size k) :=
  letI : LiveB := ⟨m.objects.size⟩
  rcMain_num_freed_spec h (callSpecC_of_rcCheck hT8 hT hT16 hT64 hTp fi fuel h hcomp (fun _ => htag) (fun _ => hbig) hC
    n root hroot) har hrun hcost hinv hgl

/-- **The same for programs with erased arguments** (the premises of `rcMainE_num`): the checks and the
    emitter are on `ds.map (subD e)`. -/
theorem rcMainE_num_freed [NumRt] {e : FVarId} {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {Cs Bs : List Name} (hok : ds.all (okD e) = true)
    (h : rcFragB (ds.map (subD e)) Cs Bs = true) (hcomp : compB (ds.map (subD e)) = true)
    (htag : tagsNB (ds.map (subD e)) = true) (hbig : "pg_free_big" ∉ namesC (ds.map (subD e)) Cs Bs)
    (hC : RtCnt cntRep NumRt.rt) {root : Name} (hroot : root ∈ (ds.map (subD e)).map (·.name))
    (har : arC (ds.map (subD e)) root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC (ds.map (subD e))) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (n : Nat) :
    OkOrFail (knotRC T fi (fueled fuel (tableC (ds.map (subD e)) Cs Bs)) n
        (sym (mangle (nameStr root))) #[] m) (RunFreed m.objects.size k) :=
  rcMain_num_freed hT8 hT hT16 hT64 hTp fi fuel h hcomp htag hbig hC hroot har (callDecl_subD hok hrun)
    hcost hinv hgl n

end PureVeir.Proof.RcMain.Free
