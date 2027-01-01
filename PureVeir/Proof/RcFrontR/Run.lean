module

public import PureVeir.Proof.RcFrontR.Prog
public import PureVeir.Proof.RcFree.Run
public import PureVeir.Proof.Arena.NumPut
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The run of a program with reset and reuse in a world, with numbers of any size

`rcMainR_num_run`: the run theorem in every mode with aligned objects and the `pg_dec` that frees numbers.
`rcMainR_num_freedW`: in the mode `cntMode`, from a memory whose objects are all dead, the run fails or returns the
number `k` of any size and leaves no live heap object but the result (`RunFreed`); the objects of the start memory
stay dead. The statement is for every world `w`: `none` is the run of the model, `some c` the run with a gap at `c`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Live.Reu (Sk progR arR compBR tableR namesR rcFragR rcFragR_sound)
open PureVeir.Proof.RcMain.Free.Bor (knotB)
open PureVeir.Proof.Arena (W NumB knotR wAl wFree wEnt alStart)

section
attribute [local instance] rankAny

variable [NumM] [LiveB] [NumB] {rt : CallOracle} {w : W}

omit [NumB] in
/-- **The run theorem for any oracle `call` that meets the specification of `root`**: `rcMainR_num_run`. -/
theorem rcMainR_num_run_spec [CntBound] {call : CallOracle}
    {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (h : rcFragR dr ss F Yv Cs Bs = true)
    {root : Name} (hroot : root ∈ dr.map (·.name))
    (hS : CallSpecCB (rtRN dr ss) (progR dr ss) call root (F root) (costF (progR dr ss) root)
      (PreE (progR dr ss) Cs (arR dr ss) root)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    (hcost : costF (progR dr ss) root [] < CntBound.W) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hb : NumM.tidy → m.objects.size ≤ LiveB.b) :
    OkOrFail (call (sym (mangle (nameStr root))) #[] m)
      fun r =>
      (∃ p, p < 2 ^ 64 ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ HeapInv r.1 ∧ NatObj cntRep r.1 p k ∧
        ∃ U G, Free.CHeap U r.1 G [p] ∧ CClosed G [p] ∧
          (2 ^ 63 ≤ k → ∃ e ∈ G, e.a = p ∧ ∃ c, CNum r.1 e c ∧ CntOK (refs G [p] p) c)) ∧
      ∀ (i : Nat) (o o' : MemoryObject), m.objects[i]? = some o → o.live = false → o.frame = none →
        r.1.objects[i]? = some o' → o'.live = false := by
  have hfr := rcFragR_sound h
  -- the root has no parameter
  have hfl : F root = [] := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hroot
    obtain ⟨d', -, hd', hn, b, tys, hdr⟩ := hfr.decl d hd
    have h1 := hdr.fl
    have h2 : d'.params.size = 0 := by simpa [arR, IProg.arity?, hd'] using har
    rw [hn, h2] at h1
    exact List.eq_nil_of_length_eq_zero h1
  rw [hfl] at hS
  have hs := hS.spec [] [] [] [] [] [] 0 m m [] (CountView.refl _ m).toD hinv hgl rfl rfl
    (fun j h1 _ => absurd h1 (Nat.not_lt_zero j)) (fun _ h => by cases h) (fun _ h => by cases h)
    (cHeap_init m hb) cClosed_init (by simpa [total, selT] using hcost) ⟨⟨n₀, _, hrun⟩, by simp⟩
  refine OkOrFail.mono hs ?_
  rintro r ⟨w, ⟨n', hw⟩, -, p, hr, hp, U, m₀', D', G, hv', hinv', hext, hrel, hch, hcl, -⟩
  obtain rfl := callDecl_det hrun hw
  have hch := hch.noTok
  have hno : NatObj (rtRN dr ss).nat m₀' p k := by simpa only [RObj] using hrel
  replace hno : NatObj cntRep m₀' p k := hno
  have hpG := hcl p (by simp)
  refine ⟨⟨p, hp, hr, hv'.heapInv hinv', hch.natObj hv' hpG hno, U, G, hch, hcl, fun hk => ?_⟩, ?_⟩
  · rcases hno with ⟨hk', -⟩ | ⟨-, hat⟩
    · omega
    · have hev := (cntRep.tag hat).2.1
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hpG.resolve_left (by omega))
      exact ⟨e, he, rfl, hch.cNum_of_at hv' he hat⟩
  · intro i o o' hi hl hf hio
    have h1 := hext.objects i _ hi hf
    have h2 := (Array.getElem?_eq_some_iff.1 h1).1
    have h3 := hv'.objects i h2
    rw [hio, (Array.getElem?_eq_some_iff.1 h1).2] at h3
    rw [Option.some.inj h3]
    unfold killIf
    split
    · rfl
    · exact hl

/-- **The run theorem**: the result is the number `k`, the only reference from outside to the counted heap at the end,
    and no token is left; a number of `2^63` or more is a number object of that heap. A dead object of the start
    memory without a frame is dead at the end. -/
theorem rcMainR_num_run [NoArr] (ho : NumM.old = false) (hal : NumM.al) (hC : RtCnt cntRep rt)
    (hFB : FreeBigOK (rt (sym "pg_free_big"))) {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    (htag : tagsRB dr = true) (hbig : "pg_free_big" ∉ namesR dr ss Cs Bs)
    {root : Name} (hroot : root ∈ dr.map (·.name)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hb : NumM.tidy → m.objects.size ≤ LiveB.b) (n : Nat) :
    OkOrFail (knotB rt w T fi (fueled (fuel + 4) (tableR dr ss Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      fun r =>
      (∃ p, p < 2 ^ 64 ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ HeapInv r.1 ∧ NatObj cntRep r.1 p k ∧
        ∃ U G, Free.CHeap U r.1 G [p] ∧ CClosed G [p] ∧
          (2 ^ 63 ≤ k → ∃ e ∈ G, e.a = p ∧ ∃ c, CNum r.1 e c ∧ CntOK (refs G [p] p) c)) ∧
      ∀ (i : Nat) (o o' : MemoryObject), m.objects[i]? = some o → o.live = false → o.frame = none →
        r.1.objects[i]? = some o' → o'.live = false :=
  letI : CntBound := ⟨costF (progR dr ss) root [] + 1⟩
  rcMainR_num_run_spec h hroot
    (callSpecCB_of_checkR (w := w) ho (.inr hal) hC hFB hT8 hT hT16 hTp fi fuel h hcomp htag hbig n root hroot)
    har hrun (Nat.lt_succ_self _) hinv hgl hb

end

attribute [local instance] rankAny
attribute [local instance] cntMode

variable [NumB] {rt : CallOracle} {w : W}

omit [NumB] in
/-- **The right number, and every new object but the result freed, from any memory**, for any oracle `call` that meets the
    specification of `root`. A dead object of the start memory without a frame is dead at the end. -/
theorem rcMainR_num_new_spec [StartM] [CntBound] {call : CallOracle}
    {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (h : rcFragR dr ss F Yv Cs Bs = true)
    {root : Name} (hroot : root ∈ dr.map (·.name)) {m : MemoryState}
    (hS : letI : LiveB := ⟨m.objects.size⟩
      CallSpecCB (rtRN dr ss) (progR dr ss) call root (F root) (costF (progR dr ss) root)
        (PreE (progR dr ss) Cs (arR dr ss) root)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    (hcost : costF (progR dr ss) root [] < CntBound.W) (hinv : HeapInv m) (hgl : GlobalsOK m) :
    OkOrFail (call (sym (mangle (nameStr root))) #[] m) fun r =>
      RunFreed m.objects.size k r ∧ ∀ (i : Nat) (o o' : MemoryObject), m.objects[i]? = some o → o.live = false →
        o.frame = none → r.1.objects[i]? = some o' → o'.live = false := by
  letI : LiveB := ⟨m.objects.size⟩
  refine (rcMainR_num_run_spec h hroot hS har hrun hcost hinv hgl (fun _ => Nat.le_refl _)).mono ?_
  rintro r ⟨⟨p, hp, hr, hi, hn, U, G, hch, -, hb⟩, hold⟩
  refine ⟨⟨p, hp, hr, hi, hn, ?_⟩, hold⟩
  rcases hn with ⟨hk, hpk⟩ | ⟨hk, -⟩
  · have hpk : p = 2 * k + 1 := hpk
    exact .inl ⟨hk, hpk, fun i o hi hb hf =>
      Free.CHeapX.none_of_box trivial (fun h => nomatch h) hch (by omega) hi hb hf⟩
  · obtain ⟨e, he, rfl, c, hc, -⟩ := hb hk
    obtain ⟨-, h1, h2⟩ := Free.CHeapX.only_num trivial rfl hch he hc
    exact .inr ⟨hk, e, rfl, h1, h2⟩

omit [NumB] in
/-- **The right number, and every object but the result freed, for any oracle `call` that meets the specification of
    `root`**: `rcMainR_num_freedS`. -/
theorem rcMainR_num_freed_spec [StartM] [CntBound] {call : CallOracle}
    {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (h : rcFragR dr ss F Yv Cs Bs = true)
    {root : Name} (hroot : root ∈ dr.map (·.name)) {m : MemoryState}
    (hS : letI : LiveB := ⟨m.objects.size⟩
      CallSpecCB (rtRN dr ss) (progR dr ss) call root (F root) (costF (progR dr ss) root)
        (PreE (progR dr ss) Cs (arR dr ss) root)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    (hcost : costF (progR dr ss) root [] < CntBound.W) (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hdead : ∀ o ∈ m.objects, o.live = false ∧ o.frame = none) :
    OkOrFail (call (sym (mangle (nameStr root))) #[] m) fun r =>
      RunFreed m.objects.size k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        i < m.objects.size → o.frame = none → o.live = false := by
  refine (rcMainR_num_new_spec h hroot hS har hrun hcost hinv hgl).mono fun r hr => ⟨hr.1, fun i o hio his _ => ?_⟩
  obtain ⟨hl, hf⟩ := hdead _ (Array.getElem_mem his)
  exact hr.2 i _ o (Array.getElem?_eq_getElem his) hl hf hio

/-- `rcMainR_num_freedW` in every mode `cntMode` with aligned objects. -/
theorem rcMainR_num_freedS [StartM] (hal : StartM.al) (hC : RtCnt cntRep rt)
    (hFB : FreeBigOK (rt (sym "pg_free_big"))) {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    (htag : tagsRB dr = true) (hbig : "pg_free_big" ∉ namesR dr ss Cs Bs)
    {root : Name} (hroot : root ∈ dr.map (·.name)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hdead : ∀ o ∈ m.objects, o.live = false ∧ o.frame = none) (n : Nat) :
    OkOrFail (knotR (wAl w) wFree rt (wEnt w) T fi (fueled (fuel + 4) (tableR dr ss Cs Bs)) n
        (sym (mangle (nameStr root))) #[] m) fun r =>
      RunFreed m.objects.size k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        i < m.objects.size → o.frame = none → o.live = false :=
  letI : LiveB := ⟨m.objects.size⟩
  letI : CntBound := ⟨costF (progR dr ss) root [] + 1⟩
  rcMainR_num_freed_spec (call := knotB rt w T fi (fueled (fuel + 4) (tableR dr ss Cs Bs)) n) h hroot
    (callSpecCB_of_checkR (w := w) rfl (.inr hal) hC hFB hT8 hT hT16 hTp fi fuel h hcomp htag hbig n root hroot)
    har hrun (Nat.lt_succ_self _) hinv hgl hdead

/-- **The right number of any size, with reset and reuse, in every world.** From a memory whose objects are all dead,
    the run in the world `w` fails or returns the number `k`; every heap object but the result is dead at the end.
    Premises against `rcMainR_model`: the contracts `hC` and `hFB` of the runtime; the check `tagsRB` on the program
    after the pass (`RcFrontR/Tags.lean`; `tagsNB` does not look behind `inc` and `dec`, see `altNB_gap`); and that no
    name of the table is `pg_free_big`. `k` has no bound. -/
theorem rcMainR_num_freedW (hC : letI : StartM := alStart; RtCnt cntRep rt)
    (hFB : letI : StartM := alStart; FreeBigOK (rt (sym "pg_free_big")))
    {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    (htag : tagsRB dr = true) (hbig : "pg_free_big" ∉ namesR dr ss Cs Bs)
    {root : Name} (hroot : root ∈ dr.map (·.name)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hdead : ∀ o ∈ m.objects, o.live = false ∧ o.frame = none) (n : Nat) :
    OkOrFail (knotR (wAl w) wFree rt (wEnt w) T fi (fueled (fuel + 4) (tableR dr ss Cs Bs)) n
        (sym (mangle (nameStr root))) #[] m) fun r =>
      (letI : StartM := alStart; RunFreed m.objects.size k r) ∧ ∀ (i : Nat) (o : MemoryObject),
        r.1.objects[i]? = some o → i < m.objects.size → o.frame = none → o.live = false :=
  letI : StartM := alStart
  rcMainR_num_freedS trivial hC hFB hT8 hT hT16 hTp fi fuel h hcomp htag hbig hroot har hrun hinv hgl
    hdead n

end PureVeir.Proof.RcMain.Free.Reu
