module

public import PureVeir.Proof.RcFront.ProgB
public import PureVeir.Proof.RcFree.Run
public import PureVeir.Proof.RcBorrow.Unerase
public import PureVeir.Proof.Arena.NumPut
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The run of a program with borrowed parameters in a world, with numbers of any size

`rcMainB_num_run`: the run theorem in every mode with aligned objects and the `pg_dec` that frees numbers.
`rcMainB_num_freedW`: in the mode `cntMode`, from a memory whose objects are all dead, the run fails or returns the
number `k` of any size and leaves no live heap object but the result (`RunFreed`); the objects of the start memory
stay dead. The statement is for every world `w`: `none` is the run of the model, `some c` the run with a gap at `c`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Bor

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcBig (tagsNB)
open PureVeir.Proof.RcMain.Live.Bor (flagsB compBB tableB ownProgB callDecl_rcProgB_of_src costF_rcProgB)
open PureVeir.Proof.Arena (W NumB knotR wAl wFree wEnt alStart)

section
variable [NumM] [LiveB] [NumB] {rt : CallOracle} {w : W}

/-- **The run theorem** for an oracle that meets the specification of the root: the result is the number `k`, the only
    reference from outside to the counted heap at the end; a number of `2^63` or more is a number object of that heap.
    A dead object of the start memory without a frame is dead at the end. -/
theorem rcMainB_num_run_spec {call : CallOracle}
    {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (h : rcFragB ds Cs Bs = true)
    {root : Name} (hS : CallSpecCB (rtF ds) (RCB.rcProgB (progC ds) S true projB) call root (flagsB (progC ds) S root)
      (costF (RCB.rcProgB (progC ds) S true projB) root)
      (PreE (RCB.rcProgB (progC ds) S true projB) Cs (arC ds) root)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hb : NumM.tidy → m.objects.size ≤ LiveB.b) :
    OkOrFail (call (sym (mangle (nameStr root))) #[] m) fun r =>
      (∃ p, p < 2 ^ 64 ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ HeapInv r.1 ∧ NatObj cntRep r.1 p k ∧
        ∃ U G, CHeap U r.1 G [p] ∧ CClosed G [p] ∧
          (2 ^ 63 ≤ k → ∃ e ∈ G, e.a = p ∧ ∃ c, CNum r.1 e c ∧ CntOK (refs G [p] p) c)) ∧
      ∀ (i : Nat) (o o' : MemoryObject), m.objects[i]? = some o → o.live = false → o.frame = none →
        r.1.objects[i]? = some o' → o'.live = false := by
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
  have hfl' : flagsB (progC ds) S root = [] := List.eq_nil_of_length_eq_zero hfl
  rw [hfl'] at hS
  have hs := hS.spec [] [] [] [] [] 0 m m [] (CountView.refl _ m).toD hinv hgl rfl rfl
    (fun j h1 _ => absurd h1 (Nat.not_lt_zero j)) (fun _ h => by cases h) (fun _ h => by cases h)
    (cHeap_init m hb) cClosed_init
    (by rw [costF_rcProgB hno hrun]; simpa [total, selT] using hcost) ⟨⟨n₁, _, hrun1⟩, by simp⟩
  refine OkOrFail.mono hs ?_
  rintro r ⟨w, ⟨n', hw⟩, -, p, hr, hp, U, m₀', D', G, hv', hinv', hext, hrel, hch, hcl, -⟩
  obtain rfl := callDecl_det hrun1 hw
  have hno : NatObj (rtF ds).nat m₀' p k := by simpa only [RObj] using hrel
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

/-- `rcMainB_num_run_spec` for the knot of a checked program. -/
theorem rcMainB_num_run [NoArr] (ho : NumM.old = false) (hal : NumM.al) (hC : RtCnt cntRep rt)
    (hFB : FreeBigOK (rt (sym "pg_free_big"))) {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hcomp : compBB ds S projB = true) (htag : tagsNB ds = true) (hbig : "pg_free_big" ∉ namesC ds Cs Bs)
    {root : Name} (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hb : NumM.tidy → m.objects.size ≤ LiveB.b) (n : Nat) :
    OkOrFail (knotB rt w T fi (fueled fuel (tableB ds S projB Cs Bs)) n (sym (mangle (nameStr root))) #[] m) fun r =>
      (∃ p, p < 2 ^ 64 ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ HeapInv r.1 ∧ NatObj cntRep r.1 p k ∧
        ∃ U G, CHeap U r.1 G [p] ∧ CClosed G [p] ∧
          (2 ^ 63 ≤ k → ∃ e ∈ G, e.a = p ∧ ∃ c, CNum r.1 e c ∧ CntOK (refs G [p] p) c)) ∧
      ∀ (i : Nat) (o o' : MemoryObject), m.objects[i]? = some o → o.live = false → o.frame = none →
        r.1.objects[i]? = some o' → o'.live = false :=
  rcMainB_num_run_spec h
    (callSpecCB_of_check (w := w) ho hal hC hFB hT8 hT hT16 hTp fi fuel h hown hcomp htag hbig n root hroot) har hrun
    hcost hinv hgl hb

end

attribute [local instance] cntMode

variable [NumB] {rt : CallOracle} {w : W}

/-- `rcMainB_num_freedS` for an oracle that meets the specification of the root. -/
theorem rcMainB_num_freed_spec [StartM] {call : CallOracle}
    {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (h : rcFragB ds Cs Bs = true) {root : Name} {m : MemoryState}
    (hS : letI : LiveB := ⟨m.objects.size⟩
      CallSpecCB (rtF ds) (RCB.rcProgB (progC ds) S true projB) call root (flagsB (progC ds) S root)
        (costF (RCB.rcProgB (progC ds) S true projB) root)
        (PreE (RCB.rcProgB (progC ds) S true projB) Cs (arC ds) root)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hdead : ∀ o ∈ m.objects, o.live = false ∧ o.frame = none) :
    OkOrFail (call (sym (mangle (nameStr root))) #[] m) fun r =>
      RunFreed m.objects.size k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        i < m.objects.size → o.frame = none → o.live = false := by
  letI : LiveB := ⟨m.objects.size⟩
  refine (rcMainB_num_run_spec h hS har hrun hcost hinv hgl (fun _ => Nat.le_refl _)).mono ?_
  rintro r ⟨⟨p, hp, hr, hi, hn, U, G, hch, -, hb⟩, hold⟩
  refine ⟨⟨p, hp, hr, hi, hn, ?_⟩, fun i o hio his _ => ?_⟩
  · rcases hn with ⟨hk, hpk⟩ | ⟨hk, -⟩
    · have hpk : p = 2 * k + 1 := hpk
      exact .inl ⟨hk, hpk, fun i o hi hb hf =>
        CHeapX.none_of_box trivial (fun h => nomatch h) hch (by omega) hi hb hf⟩
    · obtain ⟨e, he, rfl, c, hc, -⟩ := hb hk
      obtain ⟨-, h1, h2⟩ := CHeapX.only_num trivial rfl hch he hc
      exact .inr ⟨hk, e, rfl, h1, h2⟩
  · obtain ⟨hl, hf⟩ := hdead _ (Array.getElem_mem his)
    exact hold i _ o (Array.getElem?_eq_getElem his) hl hf hio

/-- `rcMainB_num_freedW` in every mode `cntMode` with aligned objects. -/
theorem rcMainB_num_freedS [StartM] (hal : StartM.al) (hC : RtCnt cntRep rt)
    (hFB : FreeBigOK (rt (sym "pg_free_big"))) {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hcomp : compBB ds S projB = true) (htag : tagsNB ds = true) (hbig : "pg_free_big" ∉ namesC ds Cs Bs)
    {root : Name} (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hdead : ∀ o ∈ m.objects, o.live = false ∧ o.frame = none) (n : Nat) :
    OkOrFail (knotR (wAl w) wFree rt (wEnt w) T fi (fueled fuel (tableB ds S projB Cs Bs)) n
        (sym (mangle (nameStr root))) #[] m) fun r =>
      RunFreed m.objects.size k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
        i < m.objects.size → o.frame = none → o.live = false :=
  rcMainB_num_freed_spec (call := knotB rt w T fi (fueled fuel (tableB ds S projB Cs Bs)) n) h
    (letI : LiveB := ⟨m.objects.size⟩
     callSpecCB_of_check (w := w) rfl hal hC hFB hT8 hT hT16 hTp fi fuel h hown hcomp htag hbig n root hroot) har hrun
    hcost hinv hgl hdead

/-- **The right number of any size, with borrowed parameters, in every world.** From a memory whose objects are all
    dead, the run in the world `w` fails or returns the number `k`; every heap object but the result is dead at the
    end. Premises against `rcMainB_model`: the contracts `hC` and `hFB` of the runtime, `tagsNB`, and that no name of
    the table is `pg_free_big`. `k` has no bound. -/
theorem rcMainB_num_freedW (hC : letI : StartM := alStart; RtCnt cntRep rt)
    (hFB : letI : StartM := alStart; FreeBigOK (rt (sym "pg_free_big")))
    {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hcomp : compBB ds S projB = true) (htag : tagsNB ds = true) (hbig : "pg_free_big" ∉ namesC ds Cs Bs)
    {root : Name} (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hdead : ∀ o ∈ m.objects, o.live = false ∧ o.frame = none) (n : Nat) :
    OkOrFail (knotR (wAl w) wFree rt (wEnt w) T fi (fueled fuel (tableB ds S projB Cs Bs)) n
        (sym (mangle (nameStr root))) #[] m) fun r =>
      (letI : StartM := alStart; RunFreed m.objects.size k r) ∧ ∀ (i : Nat) (o : MemoryObject),
        r.1.objects[i]? = some o → i < m.objects.size → o.frame = none → o.live = false :=
  letI : StartM := alStart
  rcMainB_num_freedS trivial hC hFB hT8 hT hT16 hTp fi fuel h hown hcomp htag hbig hroot har hrun hcost hinv hgl
    hdead n

end PureVeir.Proof.RcMain.Free.Bor
