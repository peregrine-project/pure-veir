module

public import PureVeir.Proof.Arena.BorArena
public import PureVeir.Proof.Arena.Gap.ReuRun
public import PureVeir.Proof.RcReuse.RunS
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The memory theorem for reset and reuse with the arena

`rcMainR_arena_freed`: the statement of `rcMainR_num_freed` for the run with the allocator and the free
function of the runtime: the run returns the right number, and at the end every block of the used region is on
a free list. `rcMainR_arena_freed_emit`: the same with the inline paths of `pg_dec` and `pg_alloc` and with
the emitter's `pg_dec`. `rcMainRS_arena_freed_emit`, `rcMainRSE_arena_freed_emit`: the evaluation premise is on
the source, as in `RcReuse/RunS.lean`.

The new premises against `rcMainR_num_freed_emit` are those of `BorArena.lean`: the computed checks `arCheckR`
and `allocOKR`, the start memory `ArStart`, and `hm`: the model's run from the start memory succeeds at some
call depth and fuel (`hnf` in `rcMainR_arena_level`: it does not fail at the same depth and fuel).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof.Ren
open PureVeir.Proof.Arena
open PureVeir.Proof.RcMain.Live.Bor (compSyms RunArena)

/-- **The check of the table for the arena**: every function passes `arOK`, the companions return an address,
    the root has no parameter and returns an address. -/
def arCheckR (dr : List (Decl .impure)) (ss : List Sk) (Cs Bs : List Name) (root : Name) : Bool :=
  let t := tableR dr ss Cs Bs
  arTable (compSyms Cs) (rtTab t) && compsOK (compSyms Cs) t &&
    decide (sigOf (rtTab t) (sym (mangle (nameStr root))) = some ([], .ptr))

/-- Every function of the table passes the check of the inline path of `pg_alloc`. -/
def allocOKR (dr : List (Decl .impure)) (ss : List Sk) (Cs Bs : List Name) : Bool :=
  (tableR dr ss Cs Bs).all fun q => allocInlOK (inlineDec q.2)

/-- **The model's run from a memory without live objects**: at the end no heap object is live. -/
theorem rcMainR_model [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    {root : Name} (hroot : root ∈ dr.map (·.name)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    (hcost : costF (progR dr ss) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hdead : ∀ o ∈ m.objects, o.live = false ∧ o.frame = none) (n : Nat) :
    OkOrFail (knotRC T fi (fueled (fuel + 4) (tableR dr ss Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (fun r => k < 2 ^ 63 ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat (2 * k + 1)⟩)] ∧
        ∀ o ∈ r.1.objects, o.frame = none → o.live = false) := by
  letI : LiveB := ⟨True, m.objects.size⟩
  letI : CntBound := ⟨2 ^ 32⟩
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
    (cHeap_init m fun _ => Nat.le_refl _) cClosed_init
    (Nat.lt_of_le_of_lt (Nat.le_of_eq (by simp [total, selT])) hcost)
    ⟨⟨n₀, _, hrun⟩, by simp⟩
  refine OkOrFail.mono hs ?_
  rintro r ⟨w, ⟨n', hw⟩, -, p, hr, hp, U, m₀', D', G, hv, -, hext, hrel, hch, hcl, -⟩
  obtain rfl := callDecl_det hrun hw
  have hno' : NatObj NatRep.none m₀' p k := by simpa [RObj, rtR] using hrel
  rcases hno' with ⟨hk, rfl⟩ | ⟨-, hf⟩
  · refine ⟨hk, hr, fun o ho hfr => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ho
    have hio := Array.getElem?_eq_getElem hi
    by_cases his : i < m.objects.size
    · obtain ⟨hl, hf⟩ := hdead _ (Array.getElem_mem his)
      have h1 := hext.objects i _ (Array.getElem?_eq_getElem his) hf
      have h2 := (Array.getElem?_eq_some_iff.1 h1).1
      have h3 := hv.objects i h2
      rw [hio, (Array.getElem?_eq_some_iff.1 h1).2] at h3
      rw [Option.some.inj h3]
      unfold killIf
      split
      · rfl
      · exact hl
    · have hl := hch.live trivial
      exact none_of_box_acyc (b := m.objects.size) (fun i o h1 h2 h3 h4 => hl.all i o h1 h2 h3 h4 (by simp))
        hl.pos hl.rank hch.toCHeap (by show (2 * k + 1) % 2 = 1; omega) hio (Nat.le_of_not_lt his) hfr
  · exact hf.elim

/-- Reset and reuse with the arena, at one call depth and fuel: the run returns the right number, and at the
    end every block of the used region is on a free list. -/
theorem rcMainR_arena_level [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    {root : Name} (hck : arCheckR dr ss Cs Bs root = true)
    (hroot : root ∈ dr.map (·.name)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    (hcost : costF (progR dr ss) root [] < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (n : Nat)
    (hnf : ∀ e, @knotRC OvfRt.model T fi (fueled (fuel + 4) (tableR dr ss Cs Bs)) n (sym (mangle (nameStr root))) #[]
      (modelMem (2 ^ 62) m) ≠ .fail e) :
    OkOrFail (knotA T fi (fueled (fuel + 4) (tableR dr ss Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (RunArena lo hi k) := by
  have hTy : TyOK T := ⟨⟨pa, hTp⟩, fun w hw => by
    rcases hw with rfl | rfl | rfl
    · exact ⟨_, hT8⟩
    · exact ⟨_, hT16⟩
    · exact ⟨_, hT⟩⟩
  simp only [arCheckR, Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨hs, hC⟩, hsig⟩ := hck
  have hm := letI : OvfRt := OvfRt.model; rcMainR_model hT8 hT hT16 hT64 hTp fi fuel h hcomp hroot har hrun hcost
    (modelMem_inv (l := 2 ^ 62) hst.inv) (modelMem_glob hst.glob) (fun o ho => ⟨modelMem_dead ho, by
      simp only [modelMem, Array.mem_map] at ho
      obtain ⟨o', ho', rfl⟩ := ho
      exact hst.noframe o' ho'⟩) n
  have hk : k < 2 ^ 63 := by
    rcases hm with ⟨e, he⟩ | ⟨r, -, hr⟩
    · exact absurd he (hnf e)
    · exact hr.1
  -- the names
  have hfr := rcFragR_sound h
  obtain ⟨d, hd, hdn⟩ := List.mem_map.1 hroot
  have hmem : mangle (nameStr root) ∈ dr.map (fun d => mangle (nameStr d.name)) :=
    List.mem_map.2 ⟨d, hd, by rw [hdn]⟩
  have hfC : sym (mangle (nameStr root)) ∉ compSyms Cs := by
    intro hin
    obtain ⟨g, hg, he⟩ := List.mem_map.1 hin
    have h1 := hfr.nodup
    unfold namesR at h1
    exact (List.nodup_append.1 h1).2.2 _ hmem _
      (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)) (sym_inj he).symm
  have hne := hfr.names _ (List.mem_append_left _ hmem)
  obtain ⟨-, -, hf, ha⟩ := rcNames_sound hne.1
  refine (run_arena hTy hs hC hsig hfC ha hf hst (j := k) (by omega) hnf (hm.mono fun r hr => ⟨hr.2.1, hr.2.2⟩)
    fun c e => knotW_noUB hT8 hT hT16 hT64 hTp fi fuel h hcomp hroot har hrun hcost
      (modelMem_inv hst.inv) (modelMem_glob hst.glob) n c e).mono ?_
  rintro r ⟨h1, h2⟩
  exact ⟨hk, h1, h2⟩

/-- **Reset and reuse with the arena**: the run returns the right number, and at the end every block of the
    used region is on a free list, at every call depth and fuel. -/
theorem rcMainR_arena_freed [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    {root : Name} (hck : arCheckR dr ss Cs Bs root = true)
    (hroot : root ∈ dr.map (·.name)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    (hcost : costF (progR dr ss) root [] < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (n : Nat)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled (fuel₁ + 4) (tableR dr ss Cs Bs)) n₁
      (sym (mangle (nameStr root))) #[] (modelMem (2 ^ 62) m) = .ok r) :
    OkOrFail (knotA T fi (fueled (fuel + 4) (tableR dr ss Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (RunArena lo hi k) :=
  okOrFail_of_model 4 (fun fi f n hnf => rcMainR_arena_level hT8 hT hT16 hT64 hTp fi f h hcomp hck hroot
    har hrun hcost hst n hnf) hm fi fuel n

/-- **Reset and reuse with the arena, for the emitted functions**: with the inline paths of `pg_dec` and
    `pg_alloc` and with the emitter's `pg_dec`. -/
theorem rcMainR_arena_freed_emit [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    (hinl : inlOKR dr ss Cs Bs = true) (halc : allocOKR dr ss Cs Bs = true)
    (hbig : noBigR dr ss Cs Bs = true)
    {root : Name} (hck : arCheckR dr ss Cs Bs root = true)
    (hroot : root ∈ dr.map (·.name)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    (hcost : costF (progR dr ss) root [] < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (n : Nat)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled (fuel₁ + 4) (tableR dr ss Cs Bs)) n₁ (sym (mangle (nameStr root))) #[]
      (modelMem (2 ^ 62) m) = .ok r) :
    OkOrFail (knotAN T fi (inlFnsA (fueled (fuel + 4) (tableR dr ss Cs Bs))) n
        (sym (mangle (nameStr root))) #[] m)
      (RunArena lo hi k) := by
  refine knotAN_okOrFail (fun q hq => ?_) (fun q hq => ?_) (noBig_of_fueled hbig (fuel + 4))
    (Bor.ArStart.nla hst)
    (rcMainR_arena_freed hT8 hT hT16 hT64 hTp fi fuel h hcomp hck hroot har hrun hcost hst n hm)
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact List.all_eq_true.1 hinl q' hq'
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact List.all_eq_true.1 halc q' hq'

/-- **From the source** (the premises of `rcMainRS_num_freed_emit`). -/
theorem rcMainRS_arena_freed_emit [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel fl : Nat)
    {ds dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (hsim : simProgB fl ds dr ss = true)
    (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    (hinl : inlOKR dr ss Cs Bs = true) (halc : allocOKR dr ss Cs Bs = true)
    (hbig : noBigR dr ss Cs Bs = true)
    {root : Name} (hck : arCheckR dr ss Cs Bs root = true)
    (hrs : root ∈ ds.map (·.name)) (hroot : root ∈ dr.map (·.name)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hsrc : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hret : ∃ n₁ w, callDecl (progR dr ss) n₁ root [] = .ok w)
    (hcost : costF (progR dr ss) root [] < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (n : Nat)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled (fuel₁ + 4) (tableR dr ss Cs Bs)) n₁ (sym (mangle (nameStr root))) #[]
      (modelMem (2 ^ 62) m) = .ok r) :
    OkOrFail (knotAN T fi (inlFnsA (fueled (fuel + 4) (tableR dr ss Cs Bs))) n
        (sym (mangle (nameStr root))) #[] m)
      (RunArena lo hi k) := by
  obtain ⟨n₁, w, hw⟩ := hret
  exact rcMainR_arena_freed_emit hT8 hT hT16 hT64 hTp fi fuel h hcomp hinl halc hbig hck hroot har
    (callDecl_link (simProgB_sound hsim) hrs hsrc hw) hcost hst n hm

/-- **The same for a source with erased arguments** (the premises of `rcMainRSE_num_freed_emit`). -/
theorem rcMainRSE_arena_freed_emit [OvfRt] {e : FVarId} {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel fl : Nat)
    {ds dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (hok : ds.all (okD e) = true)
    (hsim : simProgB fl (ds.map (subD e)) dr ss = true)
    (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    (hinl : inlOKR dr ss Cs Bs = true) (halc : allocOKR dr ss Cs Bs = true)
    (hbig : noBigR dr ss Cs Bs = true)
    {root : Name} (hck : arCheckR dr ss Cs Bs root = true)
    (hrs : root ∈ (ds.map (subD e)).map (·.name)) (hroot : root ∈ dr.map (·.name))
    (har : arR dr ss root = 0)
    {n₀ k : Nat} (hsrc : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hret : ∃ n₁ w, callDecl (progR dr ss) n₁ root [] = .ok w)
    (hcost : costF (progR dr ss) root [] < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (n : Nat)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled (fuel₁ + 4) (tableR dr ss Cs Bs)) n₁ (sym (mangle (nameStr root))) #[]
      (modelMem (2 ^ 62) m) = .ok r) :
    OkOrFail (knotAN T fi (inlFnsA (fueled (fuel + 4) (tableR dr ss Cs Bs))) n
        (sym (mangle (nameStr root))) #[] m)
      (RunArena lo hi k) :=
  rcMainRS_arena_freed_emit hT8 hT hT16 hT64 hTp fi fuel fl hsim h hcomp hinl halc hbig hck hrs hroot har
    (callDecl_subD hok hsrc) hret hcost hst n hm

end PureVeir.Proof.RcMain.Live.Reu
