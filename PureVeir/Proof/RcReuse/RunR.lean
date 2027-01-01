module

public import PureVeir.Proof.RcReuse.CheckR
public import PureVeir.Proof.RcBorrow.RunN

/-!
# A counted program with reset and reuse: the right number, and every object is freed

`rcMainR_num_freed`: a counted program `dr` that calls the reset and reuse functions `ss` and passes the
computed check `rcFragR` returns, on every successful run, the number to which it evaluates, and every
heap object that the run allocates is dead at the end. A cell that a reuse writes again is one object of
the model; it is freed when its last content is released.

`rcMainR_num_freed_inl`: the same with the inline fast path of `pg_dec`; `rcMainR_num_freed_emit`: the same
with the emitter's `pg_dec`.

**The premise `hrun` is on the counted program** `progR dr ss`, not on the source; see
`RcReuse/Link.lean` for the source. No premise bounds the number of references: the count of an object has
32 bits, and an increment that makes it wrap fails (`incCall_spec`). The bound `CntBound` of the invariant
is taken one above the cost of the run.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof.Ren

/-- The run of a checked counted program with reuse, with the final counted heap: no token is left. -/
theorem rcMainR_live [OvfRt] [LiveB] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    {root : Name} (hroot : root ∈ dr.map (·.name)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hb : LiveB.on → m.objects.size ≤ LiveB.b) (n : Nat) :
    OkOrFail (knotRC T fi (fueled (fuel + 4) (tableR dr ss Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (fun r => k < 2 ^ 63 ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat (2 * k + 1)⟩)] ∧
        ∃ U G, CHeap [] U r.1 G [2 * k + 1] ∧ CClosed G [2 * k + 1]) := by
  letI : CntBound := ⟨costF (progR dr ss) root [] + 1⟩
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
    (cHeap_init m hb) cClosed_init (Nat.lt_of_le_of_lt (Nat.le_of_eq (by simp [total, selT])) (Nat.lt_succ_self _)) ⟨⟨n₀, _, hrun⟩, by simp⟩
  refine OkOrFail.mono hs ?_
  rintro r ⟨w, ⟨n', hw⟩, -, p, hr, hp, U, m₀', D', G, -, -, -, hrel, hch, hcl, -⟩
  obtain rfl := callDecl_det hrun hw
  have hno' : NatObj NatRep.none m₀' p k := by simpa [RObj, rtR] using hrel
  rcases hno' with ⟨hk, rfl⟩ | ⟨-, hf⟩
  · exact ⟨hk, hr, U, G, hch, hcl⟩
  · exact hf.elim

/-- **With reset and reuse the run returns the right number and frees every object that it allocates.**
    `dr`: the declarations of the counted program, `ss`: the reset and reuse functions that they call; `F`,
    `Yv`: the ownership flags and the borrowed variables. The premises are the computed check `rcFragR` of
    the counted program, the emitter's success `compBR`, and that the counted program evaluates to `k`. A run
    may fail (allocation fails, an object gets its `2^32`-th reference, the call depth `n` or the fuel is
    exhausted, or a number of `2^63` or more is needed); nothing is stated about the memory of a failed
    run. -/
theorem rcMainR_num_freed [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    {root : Name} (hroot : root ∈ dr.map (·.name)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (n : Nat) :
    OkOrFail (knotRC T fi (fueled (fuel + 4) (tableR dr ss Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (fun r => RunNum k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        m.objects.size ≤ i → o.frame = none → o.live = false) := by
  letI : LiveB := ⟨True, m.objects.size⟩
  refine OkOrFail.mono (rcMainR_live hT8 hT hT16 hT64 hTp fi fuel h hcomp hroot har hrun hinv hgl
    (fun _ => Nat.le_refl _) n) ?_
  rintro r ⟨hk, hr, U, G, hch, hcl⟩
  have hl := hch.live trivial
  exact ⟨⟨hk, hr, U, G, hch.toCHeap, hcl⟩, fun i o hi hbi hf =>
    none_of_box_acyc
      (fun i o h1 h2 h3 h4 => hl.all i o h1 h2 h3 h4 (by simp)) hl.pos hl.rank
      hch.toCHeap (by omega) hi hbi hf⟩

/-- Every function of the table passes the check of the inline fast path of `pg_dec`. -/
def inlOKR (dr : List (Decl .impure)) (ss : List Sk) (Cs Bs : List Name) : Bool :=
  (tableR dr ss Cs Bs).all fun q => inlOK q.2

/-- **The same with the inline fast path of `pg_dec`**, on start memories without a live frame object. -/
theorem rcMainR_num_freed_inl [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    (hinl : inlOKR dr ss Cs Bs = true)
    {root : Name} (hroot : root ∈ dr.map (·.name)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) (n : Nat) :
    OkOrFail (knotRC T fi (inlFns (fueled (fuel + 4) (tableR dr ss Cs Bs))) n
        (sym (mangle (nameStr root))) #[] m)
      (fun r => RunNum k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        m.objects.size ≤ i → o.frame = none → o.live = false) := by
  refine knotRC_inl_okOrFail fi _ (fun q hq => ?_) n hnla
    (rcMainR_num_freed hT8 hT hT16 hT64 hTp fi fuel h hcomp hroot har hrun hinv hgl n)
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  exact List.all_eq_true.1 hinl q' hq'

/-- No function of the table has the symbol `pg_free_big`. -/
def noBigR (dr : List (Decl .impure)) (ss : List Sk) (Cs Bs : List Name) : Bool :=
  (tableR dr ss Cs Bs).all fun q => q.1 != sym "pg_free_big"

/-- **The run of the emitted functions returns the right number and frees every object that it allocates**:
    `rcMainR_num_freed_inl` with the emitter's `pg_dec` (`decFnNLit`). -/
theorem rcMainR_num_freed_emit [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    (hinl : inlOKR dr ss Cs Bs = true) (hbig : noBigR dr ss Cs Bs = true)
    {root : Name} (hroot : root ∈ dr.map (·.name)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) (n : Nat) :
    OkOrFail (knotRCN T fi (inlFns (fueled (fuel + 4) (tableR dr ss Cs Bs))) n
        (sym (mangle (nameStr root))) #[] m)
      (fun r => RunNum k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        m.objects.size ≤ i → o.frame = none → o.live = false) := by
  refine knotRCN_okOrFail (fun q hq => ?_) (rcMainR_num_freed_inl hT8 hT hT16 hT64 hTp fi fuel h hcomp hinl
    hroot har hrun hinv hgl hnla n)
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  obtain ⟨q'', hq'', rfl⟩ := List.mem_map.1 hq'
  simpa using List.all_eq_true.1 hbig q'' hq''

end PureVeir.Proof.RcMain.Live.Reu
