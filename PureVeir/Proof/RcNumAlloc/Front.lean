module

public import PureVeir.Proof.RcNumAlloc.Inv
public import PureVeir.Proof.RcNumAlloc.Chain
public import PureVeir.Proof.RcNumAlloc.Link
public import PureVeir.Proof.Mpn.LinkOracle
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The program theorem with two allocators

`rcFrontB_num`: a module with the functions of the arena at `pg_alloc` and `pg_free`, the number runtime
`ownFns`, and its allocator at `pg_num_alloc` and `pg_num_free`. VeIR's run of the program returns the number;
at the end every block of the arena is on a free list and every block of the second allocator is freed.

Method. `mulB g` is the function `g` with a failure on the memories without `HeapInv` or `NLA`, and undefined
behaviour where its result is not good. The simulation of the arena (`Chain.lean`) applies to it: at a product
from `2^63` on the model fails, so nothing is asked there. The simulation shows that the run over `mulB g` has
no undefined behaviour, and along the run the memory has `HeapInv` and `NLA` (`Inv.lean`), so it is the run
over `g` itself (`knotM_refU`).
-/

@[expose] public section

namespace PureVeir.Proof.NumAlloc

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.Arena PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Live.Bor PureVeir.Proof.Ren
open PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcTag
open PureVeir.Proof.Mpn (KernelRuns kernelNames)

/-! ## The guarded multiplication -/

open Classical in
/-- `g`, with a failure on a memory without `HeapInv` or `NLA`, and undefined behaviour for a result that is
    not good. -/
noncomputable def mulB (g : AllocFn) : AllocFn := fun a m =>
  if HeapInv m ∧ NLA m then
    match g a m with
    | .ok r => if OvfRes a m r then .ok r else .ub none
    | .fail e => .fail e
    | .ub e => .ub e
  else .fail none

variable {g : AllocFn}

theorem mulB_ok {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : mulB g a m = .ok r) : g a m = .ok r ∧ OvfRes a m r := by
  unfold mulB at h
  split at h
  · split at h
    · rename_i hg
      split at h
      · rename_i hr; cases h; exact ⟨hg, hr⟩
      · cases h
    · cases h
    · cases h
  · cases h

theorem mulB_refU {a : Array RuntimeValue} {m : MemoryState} (h : HeapInv m) (hn : NLA m) :
    RefU (mulB g a m) (g a m) := by
  unfold mulB
  rw [ite_eq_left ⟨h, hn⟩]
  cases g a m with
  | ok r =>
    dsimp only
    split
    · exact .inr rfl
    · exact .inl ⟨none, rfl⟩
  | fail e => exact .inr rfl
  | ub e => exact .inl ⟨e, rfl⟩

/-- What is asked of the multiplication: below `2^63` it fails or gives a good result. -/
def GoodMul (g : AllocFn) : Prop :=
  ∀ (m : MemoryState) (x y : BitVec 64), HeapInv m → NLA m → x.toNat * y.toNat < 2 ^ 63 →
    OkOrFail (g #[.int 64 (.val x), .int 64 (.val y)] m) (OvfRes #[.int 64 (.val x), .int 64 (.val y)] m)

theorem mulB_okOrFail (hg : GoodMul g) (m : MemoryState) {x y : BitVec 64} (hs : x.toNat * y.toNat < 2 ^ 63) :
    OkOrFail (mulB g #[.int 64 (.val x), .int 64 (.val y)] m)
      (OvfRes #[.int 64 (.val x), .int 64 (.val y)] m) := by
  by_cases h : HeapInv m ∧ NLA m
  · unfold mulB
    rw [ite_eq_left h]
    rcases hg m x y h.1 h.2 hs with ⟨e, he⟩ | ⟨r, hr, hq⟩
    · rw [he]; exact .inl ⟨e, rfl⟩
    · rw [hr]; exact .inr ⟨r, by dsimp only; rw [ite_eq_left hq], hq⟩
  · exact .inl ⟨none, by unfold mulB; rw [ite_eq_right h]⟩

/-- **The guarded multiplication keeps the relation.** -/
theorem mulB_mu (hg : GoodMul g) : MuOK (mulB g) := by
  refine ⟨fun lo hi Comp => ?_, fun a m r h hn => ?_⟩
  · intro H L M m hm vs us hv
    cases hv with
    | cons h1 hv =>
    cases hv with
    | cons h2 hv =>
    cases hv
    obtain ⟨x, x', e1, rfl, h1⟩ := h1
    obtain ⟨y, y', e2, rfl, h2⟩ := h2
    simp only [e1, e2]
    by_cases hp : x = .poison ∨ y = .poison
    · exact .inr (.inl ⟨none, ovfMulModel_poison hp _⟩)
    obtain ⟨hp1, hp2⟩ := not_or.1 hp
    obtain rfl := h1.resolve_left hp1
    obtain rfl := h2.resolve_left hp2
    cases x' with
    | poison => exact absurd rfl hp1
    | val x =>
    cases y' with
    | poison => exact absurd rfl hp2
    | val y =>
    by_cases hs : x.toNat * y.toNat < 2 ^ 63
    · rcases mulB_okOrFail hg m hs with ⟨e, he⟩ | ⟨r, hr, hq⟩
      · exact .inl ⟨e, he⟩
      · have hq := OvfResA.of_ovfRes hq
        obtain ⟨x₁, y₁, ha, -, hr2⟩ := hq.res
        cases ha
        obtain ⟨h3, h4⟩ := hq.mem.ms hm
        refine .inr (.inr (.inr ⟨_, r, fun w => ovfMulModel_small hs (M w), hr, H, L, M, r.1,
          fun _ => .addr (.val (ptrAt (boxWord (x.toNat * y.toNat)))),
          .addr (.val (ptrAt (boxWord (x.toNat * y.toNat)))), fun _ h => h, h3, h4, hq.mem.depth, fun _ => rfl,
          Prod.ext rfl hr2, .inl ⟨_, _, fun _ => rfl, rfl, .inr rfl⟩⟩))
    · refine .inr (.inl ⟨none, ?_⟩)
      show ovfMulModel #[.int 64 (.val x), .int 64 (.val y)] _ = _
      simp only [ovfMulModel, ite_eq_right hs]
  · obtain ⟨-, hr⟩ := mulB_ok h
    exact ⟨hr.nla hn, hr.depth⟩

/-! ## The borrowing emitter over `mu` -/

section
variable {mu : AllocFn} {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    {sg16 sg64 : IntegerType.Signedness} {pa : LLVM.PointerType}
    {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}

/-- `rcMainB_arena_level` for `mu`. -/
theorem rcMainB_level (hmu : MuOK mu)
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hcomp : compBB ds S projB = true) {root : Name} (hck : arCheckB ds S projB Cs Bs root = true)
    (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (n : Nat)
    (hnf : ∀ e, @knotRC OvfRt.model T fi (fueled fuel (tableB ds S projB Cs Bs)) n
      (sym (mangle (nameStr root))) #[] (modelMem (2 ^ 62) m) ≠ .fail e) :
    OkOrFail (knotMA mu T fi (fueled fuel (tableB ds S projB Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (RunArena lo hi k) := by
  have hTy : TyOK T := ⟨⟨pa, hTp⟩, fun w hw => by
    rcases hw with rfl | rfl | rfl
    · exact ⟨_, hT8⟩
    · exact ⟨_, hT16⟩
    · exact ⟨_, hT⟩⟩
  simp only [arCheckB, Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨hs, hC⟩, hsig⟩ := hck
  have hm := letI : OvfRt := OvfRt.model; rcMainB_model hT8 hT hT16 hT64 hTp fi fuel h hown hcomp hroot har
    hrun hcost (modelMem_inv (l := 2 ^ 62) hst.inv) (modelMem_glob hst.glob) (fun o ho => ⟨modelMem_dead ho, by
      simp only [modelMem, Array.mem_map] at ho
      obtain ⟨o', ho', rfl⟩ := ho
      exact hst.noframe o' ho'⟩) n
  have hk : k < 2 ^ 63 := by
    rcases hm with ⟨e, he⟩ | ⟨r, -, hr⟩
    · exact absurd he (hnf e)
    · exact hr.1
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
  refine (run_arenaM hmu hTy hs hC hsig hfC ha hf hst (j := k) (by omega) hnf
    (hm.mono fun r hr => ⟨hr.2.1, hr.2.2⟩)
    fun c e => knotW_noUB hT8 hT hT16 hT64 hTp fi fuel h hown hcomp hroot har hrun hcost
      (modelMem_inv hst.inv) (modelMem_glob hst.glob) n c e).mono ?_
  rintro r ⟨h1, h2⟩
  exact ⟨hk, h1, h2⟩

/-- `rcMainBE_arena_freed_emit_tag` and `rcMainBE_arena_freed_call_tag` for `mu`, before the inline paths. -/
theorem rcMainBE_all (hmu : MuOK mu) {e : FVarId}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    (hok : ds.all (okD e) = true) (h : rcFragB (ds.map (subD e)) Cs Bs = true)
    (hown : ownProgB (ds.map (subD e)) S projB Cs Bs = true)
    (hcomp : compBB (ds.map (subD e)) S projB = true)
    {root : Name} (hck : arCheckB (ds.map (subD e)) S projB Cs Bs root = true)
    (hroot : root ∈ (ds.map (subD e)).map (·.name)) (har : arC (ds.map (subD e)) root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC (ds.map (subD e))) root [] < 2 ^ 32) {lo hi : Nat} {m : MemoryState}
    (hst : ArStart lo hi m) (n : Nat)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled fuel₁ (tableB (ds.map (subD e)) S projB Cs Bs)) n₁
      (sym (mangle (nameStr root))) #[] (modelMem (2 ^ 62) m) = .ok r) :
    OkOrFail (knotMA mu T fi (fueled fuel (tableB (ds.map (subD e)) S projB Cs Bs)) n
      (sym (mangle (nameStr root))) #[] m) (RunArena lo hi k) :=
  okOrFail_of_modelM 0 (fun fi f n hnf => rcMainB_level hmu hT8 hT hT16 hT64 hTp fi f h hown hcomp hck hroot
    har (callDecl_subD hok hrun) hcost hst n hnf) hm fi fuel n

end

/-! ## The knot is below VeIR's interpreter -/

section
variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
  {fns : List (ByteArray × Nat × MFunc)} {mu : AllocFn}

/-- The results of `mu` are results of the module's `lean_nat_overflow_mul`: addresses, for two arguments. -/
def BelowMul (M : ModuleEnv vctx) (mu : AllocFn) : Prop :=
  ∀ a m r, mu a m = .ok r → interpretSym M ovfSym a m = .ok r ∧ a.size = 2 ∧ ∃ p : Pointer, r.2 = #[.addr (.val p)]

/-- `knotAN_below` for `mu`. -/
theorem knotM_below (hT : TOK T) (hM : ArHandlers M T) (hb : BelowMul M mu) (hty : typedRC fns = true)
    (hsh : RcShapedN M T fns) (hno : NoBig fns) (fi : Nat) :
    ∀ n, Below M T fns (knotM mu T fi fns n) := by
  obtain ⟨hinc, hdec, hfn⟩ := hsh
  intro n
  induction n with
  | zero =>
    exact limGN_below hT hM hinc hdec
      ⟨fun _ _ _ _ _ _ _ _ _ h => by simp at h, fun _ _ _ _ _ _ h => by simp at h,
        fun _ _ _ _ _ _ _ h => by simp at h⟩ fun _ _ => ⟨none, rfl⟩
  | succ n ih =>
    have step : ∀ q ∈ fns, ∀ a m r, ConfL T q.2.2.params a.toList →
        runFuncCFG T (knotM mu T fi fns n) q.2.1 q.2.2 a m = .ok r →
        interpretSym M q.1 a m = .ok r ∧ RsConform T q.2.2.ret r.2 := by
      intro q hq a m r ha h
      have h1 := List.all_eq_true.1 hty q hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      rw [← h1.1.2]
      exact run_below hT ih h1.1.1 (hfn q hq) ha h
    refine limGN_below hT hM hinc hdec
      ⟨fun s ps rt a m r hrt hs ha h => ?_, fun s v m r hrt hv h => ?_,
        fun s a m r hrt h3 ha h => ?_⟩ fun a m => ?_
    · unfold tabE at h
      split at h
      · rename_i q hq
        obtain ⟨hmem, hk⟩ := find?_some_mem hq
        simp only [beq_iff_eq] at hk
        simp only [sgRC, hrt, hq, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        rw [← hk]; exact step q hmem a m r ha h
      · rename_i hq
        split at h
        · rename_i hm
          subst hm
          obtain ⟨h1, -, p, hp⟩ := hb _ _ _ h
          have hrt' : rt = .ptr := by
            simp only [sgRC, hrt, hq] at hs
            exact ovfMul_ret hs
          refine ⟨h1, ?_⟩
          rw [hp, hrt']
          exact rs_addr hT _
        · cases h
    · unfold tabE at h
      split at h
      · rename_i q hq
        obtain ⟨hmem, hk⟩ := find?_some_mem hq
        simp only [beq_iff_eq] at hk
        have h1 := List.all_eq_true.1 hty q hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h1
        have hsz : 1 = q.2.2.params.length := by simpa using runFuncCFG_size h1.1.1 h
        rcases h1.2 with h2 | ⟨h2, h3⟩
        · exact absurd hsz.symm h2
        · rw [← hk, ← h3]
          exact step q hmem _ m r (by rw [h2]; exact ⟨hv, trivial⟩) h
      · split at h
        · have h2 := (hb _ _ _ h).2.1
          simp at h2
        · cases h
    · unfold tabE at h
      split at h
      · rename_i q hq
        obtain ⟨hmem, hk⟩ := find?_some_mem hq
        simp only [beq_iff_eq] at hk
        have h1 := List.all_eq_true.1 hty q hmem
        simp only [Bool.and_eq_true] at h1
        obtain ⟨h4, h5⟩ := ptrN_sound hmem h3 (runFuncCFG_size h1.1.1 h) ha
        rw [← hk, ← h5]
        exact step q hmem _ m r h4 h
      · split at h
        · have h2 := (hb _ _ _ h).2.1
          have := ptrN_three h3
          omega
        · cases h
    · have h : fns.find? (fun q => q.1 == sym "pg_free_big") = none := by
        rw [List.find?_eq_none]
        intro q hq; simpa using hno q hq
      simp only [tabE, h]
      rw [ite_eq_right (sym_ne (by decide))]
      exact ⟨none, rfl⟩

/-- `knotAN_nullary` for `mu`. -/
theorem knotM_nullary (hb : BelowMul M mu) (hty : typedRC fns = true) {fi n : Nat} {s : ByteArray}
    (hs : sgRt s = none) {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : knotM mu T fi fns n s #[] m = .ok r) : ∃ rt, sgRC fns s = some ([], rt) := by
  obtain ⟨h1, h2, h3, h4⟩ := sgRt_none hs
  cases n with
  | zero => have := limGN_other h1 h2 h3 h4 h; cases this
  | succ n =>
    have h := limGN_other h1 h2 h3 h4 h
    unfold tabE at h
    split at h
    · rename_i q hq
      have ht := List.all_eq_true.1 hty q (find?_some_mem hq).1
      simp only [Bool.and_eq_true] at ht
      have hsz := runFuncCFG_size ht.1.1 h
      have hnil : q.2.2.params = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz.symm)
      exact ⟨q.2.2.ret, by simp only [sgRC, hs, hq, hnil]⟩
    · split at h
      · have h2 := (hb _ _ _ h).2.1
        simp at h2
      · cases h

end

/-! ## The program theorem -/

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {alc on : Bool} {e : FVarId}
  {root : Name} {ds : List (Decl .impure)} {projB : Bool}

theorem numMul_good (hT : TOK T) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (F : Nat) : GoodMul (numMul M T F) :=
  fun _ _ _ hinv hnla hs => (numMul_module hT hN hR hK F hinv hnla hs).mono fun _ h => h.2.2

theorem mulB_below (hT : TOK T) (hN : NumHandlers M) (hR : ownShapesB M T = true) (F : Nat) :
    BelowMul M (mulB (numMul M T F)) := by
  intro a m r h
  obtain ⟨h1, h2⟩ := mulB_ok h
  have h3 := moduleCnt_own hT hN hR F h1
  rw [ownSym_ovf] at h3
  obtain ⟨x, y, rfl, -, hr⟩ := h2.res
  exact ⟨h3, rfl, _, hr⟩

/-- From the guarded multiplication to the number runtime itself, and from the knot to the interpreter. -/
theorem level_end (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    {fns : List (ByteArray × Nat × MFunc)} (hty : typedRC fns = true) (hsh : RcShapedN M T fns) (hno : NoBig fns)
    {s : ByteArray} (hs : sgRt s = none) {lo hi k : Nat} {m : MemoryState} (hst : ArStart lo hi m) {F fi n : Nat}
    (hf : OkOrFail (knotM (mulB (numMul M T F)) T fi fns n s #[] m) (RunArena lo hi k)) :
    OkOrFail (knotM (numMul M T F) T fi fns n s #[] m) fun r =>
      interpretSym M s #[] m = .ok r ∧ RunArena lo hi k r ∧ NumFreed m r.1 := by
  have hbel := mulB_below hT hN hR F
  have hkeep : ∀ a m' r, mulB (numMul M T F) a m' = .ok r → RInv m m' →
      RInv m r.1 ∧ r.1.depth = m'.depth := fun a m' r h hi => hi.ovf (mulB_ok h).2
  have hinv0 := RInv.refl hst.inv (ArStart.nla hst)
  have href := knotM_refU (T := T) (fi := fi) (mu' := numMul M T F) hkeep
    (fun a m' hi => mulB_refU hi.heap hi.nla) fns n s #[] m hinv0
  rcases hf with ⟨op, hf⟩ | ⟨r, hr, hq⟩
  · rcases href with ⟨_, hu⟩ | he
    · rw [hf] at hu; cases hu
    · exact .inl ⟨op, by rw [← he]; exact hf⟩
  · rcases href with ⟨_, hu⟩ | he
    · rw [hr] at hu; cases hu
    refine .inr ⟨r, by rw [← he]; exact hr, ?_, hq, (knotM_r hkeep _ n _ _ _ _ hr hinv0).1.freed⟩
    obtain ⟨rt, hrt⟩ := knotM_nullary hbel hty hs hr
    exact ((knotM_below hT hM hbel hty hsh hno fi n).dir _ [] rt #[] m r hrt trivial hr).1

/-- **One level**: a run of the knot over the number runtime, without a check of its results, fails, or it is
    the interpreter's run, returns the number and frees all memory of both allocators. -/
theorem rcFrontB_num_level (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M)
    (hR : ownShapesB M T = true) (hK : KernelRuns (interpretSym M)) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C) (hO : rcOutBA alc on e root ds projB = true)
    (hP : rcParsedBA M T alc on e root ds projB (arMod alc on C) = true)
    (hA : rcArBB e root ds projB = true)
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (hcost : runCost e root ds < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled fuel₁ (tableGB e root ds projB)) n₁
      (sym (mangle (nameStr root))) #[] (modelMem (2 ^ 62) m) = .ok r) (F fi fuel n : Nat) :
    OkOrFail (knotM (numMul M T F) T fi (fueled fuel (tableAT alc on e root ds projB)) n
        (sym (mangle (nameStr root))) #[] m)
      fun r => interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArena lo hi k r ∧
        NumFreed m r.1 := by
  obtain ⟨h1, hown, -⟩ := rcCheckBB_sound h
  have G := gateR_sound h1
  have hcomp := (emit_linkB h hC).1
  have hsh := shapedN_arena h hC hO hP fuel
  have hbig := noBigB_of_gate h
  simp only [rcOutBA, Bool.and_eq_true] at hO
  obtain ⟨⟨⟨⟨hinl, halc⟩, hty⟩, -⟩, htag⟩ := hO
  obtain ⟨pa, hTp⟩ := hT.ptr
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  obtain ⟨_, hT64⟩ := hT.int 64
  have hmu := mulB_mu (numMul_good hT hN hR hK F)
  have hnl := ArStart.nla hst
  have hf : OkOrFail (knotM (mulB (numMul M T F)) T fi (fueled fuel (tableAT alc on e root ds projB)) n
      (sym (mangle (nameStr root))) #[] m) (RunArena lo hi k) := by
    have h0 := rcMainBE_all hmu hT8 hT32 hT16 hT64 hTp fi fuel G.ok G.frag hown hcomp hA G.root_decl G.root_ar
      (callDecl_gate h1 hrun) hcost hst n hm
    have hD : ∀ q ∈ fueled fuel (tableGB e root ds projB), inlOK q.2.2 = true := fun q hq => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      exact List.all_eq_true.1 hinl q' hq'
    unfold tableAT
    refine knotM_tag_okOrFail htag ?_
    cases alc with
    | true =>
      rw [tableIA_true, ← inlFnsA_fueled]
      refine knotM_okOrFail hmu hD (fun q hq => ?_) (noBig_of_fueled hbig fuel) hnl h0
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      simpa using List.all_eq_true.1 halc q' hq'
    | false =>
      rw [tableIA_false, ← inlFnsD_fueled]
      exact knotM_okOrFailD hmu hD (noBig_of_fueled hbig fuel) hnl h0
  have hno : NoBig (fueled fuel (tableAT alc on e root ds projB)) := by
    refine noBig_tagT fun q hq => ?_
    obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hq
    obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.1 hq₁
    exact noBig_inlT hbig fuel (q₂.1, fuel, q₂.2) (List.mem_map.2 ⟨q₂, hq₂, rfl⟩)
  have hty' : typedRC (fueled fuel (tableAT alc on e root ds projB)) = true := by
    rw [typedRC_fueled]; exact hty
  have hs : sgRt (sym (mangle (nameStr root))) = none := by
    have hfr := G.frag
    simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfr
    obtain ⟨d, hd, he⟩ := List.mem_map.1 G.root_decl
    obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound
      (hfr.2 _ (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))).1
    rw [he] at n1 n2 n3 n4
    simp [sgRt, n1, n2, n3, n4]
  exact level_end hT hM hN hR hty' hsh hno hs hst hf

/-- **The program theorem with two allocators.** `ds` is a λpure program, `root` its main function, `C` the
    emitter's output, `M` the parsed module `arMod alc on C` together with the number runtime `ownFns`.

    If the checks hold and `root` returns the number `k` in λpure, then VeIR's run of `root` from a start memory
    with the arena `[lo, hi)` returns the box of `k`; at the end every block of the used region of the arena is
    on a free list, and every block of the second allocator lies behind all objects of the start and is freed.
    Or the knot over the number runtime fails at every fuel and level. The alternative names no cause. It holds
    when the arena is full, at a request of more than 65528 bytes, at a call of `pg_free_big`, when the kernels
    fail (`hK` allows that), and when the second allocator or the stack has no room: `ArStart` does not bound
    `m.heapLimit`, and with a limit below `m.nextBase` every program that calls the runtime fails
    (`PureVeirTest/RcNumAlloc/Falsify4.lean`). `num_returns` (`EvalSound.lean`) has no second alternative.

    Against `rcFrontB_arena` the second alternative has no check of the results of the multiplication
    (`arMul`): the knot runs the number runtime itself. The new premises are `hN` (the module's second
    allocator is VeIR's allocator), `hR` (a computed check of the parsed runtime) and `hK` (the kernels).

    `hm` excludes the programs with a product from `2^63` on, as in `rcFrontB_arena`. -/
theorem rcFrontB_num (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M)
    (hR : ownShapesB M T = true) (hK : KernelRuns (interpretSym M)) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C) (hO : rcOutBA alc on e root ds projB = true)
    (hP : rcParsedBA M T alc on e root ds projB (arMod alc on C) = true)
    (hA : rcArBB e root ds projB = true)
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (hcost : runCost e root ds < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled fuel₁ (tableGB e root ds projB)) n₁
      (sym (mangle (nameStr root))) #[] (modelMem (2 ^ 62) m) = .ok r) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArena lo hi k r ∧ NumFreed m r.1) ∨
    ∀ F fi fuel n, ∃ op, knotM (numMul M T F) T fi (fueled fuel (tableAT alc on e root ds projB)) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  have hl := rcFrontB_num_level hT hM hN hR hK h hC hO hP hA hrun hcost hst hm
  by_cases hex : ∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArena lo hi k r ∧
      NumFreed m r.1
  · exact .inl hex
  · refine .inr fun F fi fuel n => ?_
    rcases hl F fi fuel n with hf | ⟨a, -, ha⟩
    · exact hf
    · exact absurd ⟨a, ha⟩ hex

/-! ## The machine-code kernels -/

open PureVeir.Proof.Mpn.X86 in
/-- The kernels of a module that are runs of the machine code satisfy the contracts. -/
theorem kernelRuns_link {σ : Type} {X : Machine σ} (Bd : Builds X) (E : BitVec 64) (hB : KernelBytes X)
    (hk : ∀ n ∈ kernelNames, interpretSym M (sym n) = linkOracle X Bd E (sym n)) :
    KernelRuns (interpretSym M) := by
  have h := KernelLink.runs hB (linkOracle_link Bd E)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk _ (by simp [kernelNames])]; exact h.add
  · rw [hk _ (by simp [kernelNames])]; exact h.sub
  · rw [hk _ (by simp [kernelNames])]; exact h.mul
  · rw [hk _ (by simp [kernelNames])]; exact h.and
  · rw [hk _ (by simp [kernelNames])]; exact h.ior
  · rw [hk _ (by simp [kernelNames])]; exact h.xor
  · rw [hk _ (by simp [kernelNames])]; exact h.shift

open PureVeir.Proof.Mpn.X86 in
/-- **The program theorem with two allocators and the machine code of the kernels**: the premise on the
    kernels is the one of `rcCnt_total_link`. -/
theorem rcFrontB_num_link {σ : Type} {X : Machine σ} (Bd : Builds X) (E : BitVec 64) (hB : KernelBytes X)
    (hk : ∀ n ∈ kernelNames, interpretSym M (sym n) = linkOracle X Bd E (sym n))
    (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M)
    (hR : ownShapesB M T = true) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C) (hO : rcOutBA alc on e root ds projB = true)
    (hP : rcParsedBA M T alc on e root ds projB (arMod alc on C) = true)
    (hA : rcArBB e root ds projB = true)
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (hcost : runCost e root ds < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled fuel₁ (tableGB e root ds projB)) n₁
      (sym (mangle (nameStr root))) #[] (modelMem (2 ^ 62) m) = .ok r) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArena lo hi k r ∧ NumFreed m r.1) ∨
    ∀ F fi fuel n, ∃ op, knotM (numMul M T F) T fi (fueled fuel (tableAT alc on e root ds projB)) n
      (sym (mangle (nameStr root))) #[] m = .fail op :=
  rcFrontB_num hT hM hN hR (kernelRuns_link Bd E hB hk) h hC hO hP hA hrun hcost hst hm

/-! ## From the start of the module -/

open PureVeir.Proof.ArenaHm in
/-- **The program theorem with two allocators from the start of the module**: `ArStart` and `hm` are replaced
    by computed premises, as in `rcFrontB_arena_start`. -/
theorem rcFrontB_num_start (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M)
    (hR : ownShapesB M T = true) (hK : KernelRuns (interpretSym M)) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C) (hO : rcOutBA alc on e root ds projB = true)
    (hP : rcParsedBA M T alc on e root ds projB (arMod alc on C) = true)
    (hA : rcArBB e root ds projB = true)
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (hcost : runCost e root ds < 2 ^ 32) {l n : Nat} (hn : 2 ^ 20 + n ≤ 2 ^ 45)
    (hb : (MemoryState.ofModule M l).nextBase ≤ 2 ^ 20) {F n₁ : Nat}
    (hev : (evalM F (tableGB e root ds projB) n₁ (mangle (nameStr root)) [] (startK arNext)).isSome = true) :
    ∃ m, SameOutside (withArena n (MemoryState.ofModule M l)) m allocState stLen ∧
      m.heapLimit = l ∧ ArStart (2 ^ 20) (2 ^ 20 + n) m ∧
      ((∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧
          RunArena (2 ^ 20) (2 ^ 20 + n) k r ∧ NumFreed m r.1) ∨
        ∀ F fi fuel n, ∃ op, knotM (numMul M T F) T fi (fueled fuel (tableAT alc on e root ds projB)) n
          (sym (mangle (nameStr root))) #[] m = .fail op) := by
  obtain ⟨m, h1, h2, h3, h4⟩ := arStart_module M l n hn hb
  exact ⟨m, h1, h2, h4, rcFrontB_num hT hM hN hR hK h hC hO hP hA hrun hcost h4
    (hm_of_eval (j := 0) hT h4.inv (by rw [h3]; exact hev))⟩

end PureVeir.Proof.NumAlloc
