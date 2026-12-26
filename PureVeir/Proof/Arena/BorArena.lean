module

public import PureVeir.Proof.Arena.Start
public import PureVeir.Proof.Arena.Mono
public import PureVeir.Proof.Arena.Inline
public import PureVeir.Proof.Arena.Gap.BorRun
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The memory theorem for borrowing with the arena

`rcMainB_arena_freed`: the statement of `rcMainB_num_freed` for the run with the allocator and the free
function of the runtime: the run returns the right number, and at the end every block of the used region is on
a free list. `rcMainB_arena_freed_emit`: the same for the functions with the inline paths of `pg_dec` and
`pg_alloc` and with the emitter's `pg_dec`. `rcMainBE_arena_freed_emit`: the same for programs with erased
arguments.

New premises against `rcMainB_num_freed_emit`:

* `arCheckB`, `allocOKB`: computed checks of the table (tested on the 30 dumps);
* `ArStart`: the start memory (in place of `NLA`);
* `hm`: **the model's run from the start memory succeeds at some call depth and fuel**, which need not be those
  of the run with the arena. The model never uses an address again and it has the heap limit `2^62`, so a run
  that allocates more than about `2^62` bytes fails in the model at every depth and fuel, while the run with
  the arena may succeed. Nothing is stated about such a program.

`rcMainB_arena_level` has the premise `hnf` in place of `hm`: the model's run at the same depth and fuel does
not fail.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Bor

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof.Ren
open PureVeir.Proof.Arena

/-- The symbols of the companions. -/
def compSyms (Cs : List Name) : List ByteArray := Cs.map fun g => sym (mangle (nameStr g) ++ "._clo")

/-- **The check of the table for the arena**: every function passes `arOK`, the companions return an address,
    the root has no parameter and returns an address. -/
def arCheckB (ds : List (Decl .impure)) (S : RCB.Sig) (projB : Bool) (Cs Bs : List Name) (root : Name) :
    Bool :=
  let t := tableB ds S projB Cs Bs
  arTable (compSyms Cs) (rtTab t) && compsOK (compSyms Cs) t &&
    decide (sigOf (rtTab t) (sym (mangle (nameStr root))) = some ([], .ptr))

/-- Every function of the table passes the check of the inline path of `pg_alloc`. -/
def allocOKB (ds : List (Decl .impure)) (S : RCB.Sig) (projB : Bool) (Cs Bs : List Name) : Bool :=
  (tableB ds S projB Cs Bs).all fun q => allocInlOK (inlineDec q.2)

/-- What the run with the arena returns: the box of the number `k`, which is below `2^63`, with every block on
    a free list (`ArFreed`). -/
def RunArena (lo hi k : Nat) (r : MemoryState × Array RuntimeValue) : Prop :=
  k < 2 ^ 63 ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat (2 * k + 1)⟩)] ∧ ArFreed lo hi r.1

/-- **The model's run from a memory without live objects**: at the end no heap object is live. -/
theorem rcMainB_model [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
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
    (hgl : GlobalsOK m) (hdead : ∀ o ∈ m.objects, o.live = false ∧ o.frame = none) (n : Nat) :
    OkOrFail (knotRC T fi (fueled fuel (tableB ds S projB Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (fun r => k < 2 ^ 63 ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat (2 * k + 1)⟩)] ∧
        ∀ o ∈ r.1.objects, o.frame = none → o.live = false) := by
  letI : LiveB := ⟨True, m.objects.size⟩
  have hno := noRC_progC h
  obtain ⟨n₁, hrun1⟩ := callDecl_rcProgB_of_src (S := S) (projB := projB) hno hrun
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
    (cHeap_init m fun _ => Nat.le_refl _) cClosed_init
    (by rw [costF_rcProgB hno hrun]; simpa [total, selT] using hcost) ⟨⟨n₁, _, hrun1⟩, by simp⟩
  refine OkOrFail.mono hs ?_
  rintro r ⟨w, ⟨n', hw⟩, -, p, hr, hp, U, m₀', D', G, hv, -, hext, hrel, hch, hcl, -⟩
  obtain rfl := callDecl_det hrun1 hw
  have hno' : NatObj NatRep.none m₀' p k := by simpa [RObj, rtC] using hrel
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
    · exact rcMain_freed hch.toCHeap (hch.live trivial).toCLive i _ hio (Nat.le_of_not_lt his) hfr
  · exact hf.elim

/-- Borrowing with the arena, at one call depth and fuel: the run returns the right number, and at the end
    every block of the used region is on a free list. -/
theorem rcMainB_arena_level [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hcomp : compBB ds S projB = true) {root : Name} (hck : arCheckB ds S projB Cs Bs root = true)
    (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (n : Nat)
    (hnf : ∀ e, @knotRC OvfRt.model T fi (fueled fuel (tableB ds S projB Cs Bs)) n (sym (mangle (nameStr root))) #[]
      (modelMem (2 ^ 62) m) ≠ .fail e) :
    OkOrFail (knotA T fi (fueled fuel (tableB ds S projB Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (RunArena lo hi k) := by
  have hTy : TyOK T := ⟨⟨pa, hTp⟩, fun w hw => by
    rcases hw with rfl | rfl | rfl
    · exact ⟨_, hT8⟩
    · exact ⟨_, hT16⟩
    · exact ⟨_, hT⟩⟩
  simp only [arCheckB, Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨hs, hC⟩, hsig⟩ := hck
  have hm := letI : OvfRt := OvfRt.model; rcMainB_model hT8 hT hT16 hT64 hTp fi fuel h hown hcomp hroot har hrun hcost
    (modelMem_inv (l := 2 ^ 62) hst.inv) (modelMem_glob hst.glob) (fun o ho => ⟨modelMem_dead ho, by
      simp only [modelMem, Array.mem_map] at ho
      obtain ⟨o', ho', rfl⟩ := ho
      exact hst.noframe o' ho'⟩) n
  have hk : k < 2 ^ 63 := by
    rcases hm with ⟨e, he⟩ | ⟨r, -, hr⟩
    · exact absurd he (hnf e)
    · exact hr.1
  -- the names
  have h0 := h
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true] at h0
  obtain ⟨⟨-, hnd⟩, hnm⟩ := h0
  obtain ⟨d, hd, hdn⟩ := List.mem_map.1 hroot
  have hmem : mangle (nameStr root) ∈ ds.map (fun d => mangle (nameStr d.name)) :=
    List.mem_map.2 ⟨d, hd, by rw [hdn]⟩
  have hfC : sym (mangle (nameStr root)) ∉ compSyms Cs := by
    intro hin
    obtain ⟨g, hg, he⟩ := List.mem_map.1 hin
    have h1 := nodupS_sound hnd
    unfold namesC at h1
    exact (List.nodup_append.1 h1).2.2 _ hmem _
      (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)) (sym_inj he).symm
  have hne := hnm _ (List.mem_append_left _ hmem)
  simp only [decide_eq_true_eq] at hne
  obtain ⟨-, -, hf, ha⟩ := rcNames_sound hne.1
  refine (run_arena hTy hs hC hsig hfC ha hf hst (j := k) (by omega) hnf (hm.mono fun r hr => ⟨hr.2.1, hr.2.2⟩)
    fun c e => knotW_noUB hT8 hT hT16 hT64 hTp fi fuel h hown hcomp hroot har hrun hcost
      (modelMem_inv hst.inv) (modelMem_glob hst.glob) n c e).mono ?_
  rintro r ⟨h1, h2⟩
  exact ⟨hk, h1, h2⟩

/-- **Borrowing with the arena**: the run returns the right number, and at the end every block of the used
    region is on a free list, at every call depth and fuel. -/
theorem rcMainB_arena_freed [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hcomp : compBB ds S projB = true) {root : Name} (hck : arCheckB ds S projB Cs Bs root = true)
    (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (n : Nat)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled fuel₁ (tableB ds S projB Cs Bs)) n₁
      (sym (mangle (nameStr root))) #[] (modelMem (2 ^ 62) m) = .ok r) :
    OkOrFail (knotA T fi (fueled fuel (tableB ds S projB Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (RunArena lo hi k) :=
  okOrFail_of_model 0 (fun fi f n hnf => rcMainB_arena_level hT8 hT hT16 hT64 hTp fi f h hown hcomp hck hroot
    har hrun hcost hst n hnf) hm fi fuel n

theorem ArStart.nla {lo hi : Nat} {m : MemoryState} (h : ArStart lo hi m) : NLA m := by
  intro o ho k hk _
  rw [h.noframe o ho] at hk; cases hk

/-- **Borrowing with the arena, for the emitted functions**: with the inline paths of `pg_dec` and `pg_alloc`
    and with the emitter's `pg_dec`. -/
theorem rcMainB_arena_freed_emit [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hcomp : compBB ds S projB = true) (hinl : inlOKB ds S projB Cs Bs = true)
    (halc : allocOKB ds S projB Cs Bs = true) (hbig : noBigB ds S projB Cs Bs = true)
    {root : Name} (hck : arCheckB ds S projB Cs Bs root = true)
    (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (n : Nat)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled fuel₁ (tableB ds S projB Cs Bs)) n₁ (sym (mangle (nameStr root))) #[]
      (modelMem (2 ^ 62) m) = .ok r) :
    OkOrFail (knotAN T fi (inlFnsA (fueled fuel (tableB ds S projB Cs Bs))) n
        (sym (mangle (nameStr root))) #[] m)
      (RunArena lo hi k) := by
  refine knotAN_okOrFail (fun q hq => ?_) (fun q hq => ?_) (noBig_of_fueled hbig fuel) (ArStart.nla hst)
    (rcMainB_arena_freed hT8 hT hT16 hT64 hTp fi fuel h hown hcomp hck hroot har hrun hcost hst n hm)
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact List.all_eq_true.1 hinl q' hq'
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact List.all_eq_true.1 halc q' hq'

/-- **The same for programs with erased arguments** (the premises of `rcMainBE_num_freed_emit`). -/
theorem rcMainBE_arena_freed_emit [OvfRt] {e : FVarId} {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (hok : ds.all (okD e) = true) (h : rcFragB (ds.map (subD e)) Cs Bs = true)
    (hown : ownProgB (ds.map (subD e)) S projB Cs Bs = true)
    (hcomp : compBB (ds.map (subD e)) S projB = true)
    (hinl : inlOKB (ds.map (subD e)) S projB Cs Bs = true)
    (halc : allocOKB (ds.map (subD e)) S projB Cs Bs = true)
    (hbig : noBigB (ds.map (subD e)) S projB Cs Bs = true)
    {root : Name} (hck : arCheckB (ds.map (subD e)) S projB Cs Bs root = true)
    (hroot : root ∈ (ds.map (subD e)).map (·.name)) (har : arC (ds.map (subD e)) root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC (ds.map (subD e))) root [] < 2 ^ 32) {lo hi : Nat} {m : MemoryState}
    (hst : ArStart lo hi m) (n : Nat)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled fuel₁ (tableB (ds.map (subD e)) S projB Cs Bs)) n₁
      (sym (mangle (nameStr root))) #[] (modelMem (2 ^ 62) m) = .ok r) :
    OkOrFail (knotAN T fi (inlFnsA (fueled fuel (tableB (ds.map (subD e)) S projB Cs Bs))) n
        (sym (mangle (nameStr root))) #[] m)
      (RunArena lo hi k) :=
  rcMainB_arena_freed_emit hT8 hT hT16 hT64 hTp fi fuel h hown hcomp hinl halc hbig hck hroot har
    (callDecl_subD hok hrun) hcost hst n hm

end PureVeir.Proof.RcMain.Live.Bor
