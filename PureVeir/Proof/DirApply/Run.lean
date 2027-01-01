module

public import PureVeir.Compiler.DirectApply
public import PureVeir.Proof.RCApplyCnt
public import PureVeir.Proof.RCCloN
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic
import all Init.Data.Repr

/-!
# The runs of `pg_apply_1` with calls on registers

`applyDir applyRCLit` in the model, without a heap invariant:

* `dirEntry`: the entry block, for any list of blocks; `dirEntry_partial`, `dirEntry_arr`: a partial application, or
  an arity above `dirMax`, runs as `applyRCLit`;
* `dirSwitch_run`, `dirLoads_run`, `dirIncs_run`, `dirCall_run`: the case of a small arity;
* `dirCloN`: the companion on registers, and its run.
-/

@[expose] public section

namespace PureVeir.Proof.Dir

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle} {pd : Nat → Nat}

/-! ## Two lists of blocks -/

/-- The labels a terminator jumps to. -/
def tgts : MTerm → List String
  | .ret _ => []
  | .br l _ => [l]
  | .condBr _ t _ e _ => [t, e]
  | .switch _ _ d cs => d :: cs.map (·.2)
  | .unreachable => []

/-- A run depends only on the blocks it can reach. -/
theorem runFrom_blocks {bs bs' : List MBlock} {L : List String}
    (hL : ∀ l ∈ L, blockOf bs l = blockOf bs' l ∧ ∀ b, blockOf bs l = some b → ∀ t ∈ tgts b.term, t ∈ L) :
    ∀ (f : Nat) (ops : List MOp) (term : MTerm) (regs : Regs) (m : MemoryState), (∀ t ∈ tgts term, t ∈ L) →
      runFrom T call bs f ops term regs m = runFrom T call bs' f ops term regs m
  | 0, _, _, _, _, _ => rfl
  | f + 1, ops, term, regs, m, ht => by
    have key : ∀ l ∈ L, ∀ (args : List MArg) (r : Regs) (m : MemoryState),
        (match blockOf bs l, args.mapM (fun a => r a.1) with
          | some b, some vs => match bindInto r b.args vs with
            | some r' => runFrom T call bs f b.ops.toList b.term r' m
            | none => .fail none
          | _, _ => .fail none) =
        (match blockOf bs' l, args.mapM (fun a => r a.1) with
          | some b, some vs => match bindInto r b.args vs with
            | some r' => runFrom T call bs' f b.ops.toList b.term r' m
            | none => .fail none
          | _, _ => (.fail none : Interp (RuntimeValue × MemoryState))) := by
      intro l hl args r m
      obtain ⟨h1, h2⟩ := hL l hl
      rw [← h1]
      cases hb : blockOf bs l with
      | none => rfl
      | some b =>
        cases args.mapM (fun a => r a.1) with
        | none => rfl
        | some vs =>
          cases hbi : bindInto r b.args vs with
          | none => simp only [hbi]
          | some r' => simp only [hbi]; exact runFrom_blocks hL f _ _ _ _ (h2 b hb)
    simp only [runFrom]
    congr 1; funext s
    obtain ⟨r, m'⟩ := s
    cases term with
    | ret v => rfl
    | unreachable => rfl
    | br l args => exact key l (ht l (by simp [tgts])) args r m'
    | condBr c t ta e ea =>
      have h1 := key t (ht t (by simp [tgts])) ta r m'
      have h2 := key e (ht e (by simp [tgts])) ea r m'
      simp only
      split
      · split
        · exact h1
        · exact h2
      · rfl
      · rfl
    | switch v ty d cs =>
      cases ty with
      | ptr => rfl
      | i w =>
        simp only
        cases r.int v w with
        | none => rfl
        | some x =>
          cases x with
          | poison => rfl
          | val x =>
            refine key _ (ht _ ?_) [] r m'
            simp only [tgts]
            cases h : cs.find? fun c => BitVec.ofNat w c.1 == x with
            | none => exact List.mem_cons_self
            | some c => exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨c, List.mem_of_find?_eq_some h, rfl⟩)

/-! ## The entry -/

/-- The blocks of `pg_apply_1` with calls on registers. -/
abbrev dirBs (pd : Nat → Nat) : List MBlock := (applyDir pd applyRCLit).blocks

/-- The block `full` under its new name. -/
def apArr : MBlock := { apFull with label := "arr" }

/-- The operations of the entry block. -/
theorem apEntry_ops {sg16 sg : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (c : Nat) (hc : c + 24 < 2 ^ 64) (hc0 : c ≠ 0) (m : MemoryState) (regs : Regs)
    (hr : regs "x0" = some (.addr (.val ⟨UInt64.ofNat c⟩)))
    {ar nf rc : Nat} (har : HalfAt m (c + 16) ar) (hnf : HalfAt m (c + 18) nf)
    (hrc : ScalarAt m c 4 rc) (h1 : nf + 1 < 65536) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "x1" = regs "x1" ∧
      regs' "v6" = some (.int 64 (.val (BitVec.ofNat 64 ar))) ∧
      regs' "v11" = some (.int 1 (.val (BitVec.ofBool (decide (nf + 1 < ar))))) ∧
      (∃ b : BitVec 1, regs' "v15" = some (.int 1 (.val b)) ∧ (b = 1#1 ↔ rc = 1)) ∧
      execOps T call apEntry.ops.toList (regs, m) = .ok (regs', m) := by
  have hP : (⟨UInt64.ofNat c⟩ : Pointer).address.toNat = c :=
    UInt64.toNat_ofNat_of_lt (show c < 2 ^ 64 by omega)
  have l32 := llvmLoad_i32_of_scalarAt hrc hc0 hT
  rw [← hP, ptrAt_toNat] at l32
  have l16 := llvmLoad_i16_of_halfAt har (by omega) hT16
  have l18 := llvmLoad_i16_of_halfAt hnf (by omega) hT16
  have hnf' : nf < 65536 := by omega
  have har' : ar < 65536 := by have := har.1; simpa using this
  have hrc' : rc < 2 ^ 32 := by have := hrc.1; simpa using this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 6
  · simp [apEntry, execOps, execOp, regs_set_apply,
      castSem, binopSem, Regs.int, LLVM.IntPred.fromNat, LLVM.Int.and,
      LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, l32, gepSem_lit, l16, l18,
      LLVM.Int.zext, hr, hP, ofNat16_zext hnf', ofNat16_zext har', LLVM.Int.add, LLVM.Int.mul,
      ofNat64_add1' hnf', ofNat64_mul8' hnf', ofNat64_ult' h1 har']
    rfl
  all_goals simp [regs_set_apply]
  · constructor
    · intro h
      have hb : (BitVec.ofNat 32 rc == 1#32) = true := by
        cases hb : (BitVec.ofNat 32 rc == 1#32)
        · rw [hb] at h; exact absurd h (by decide)
        · rfl
      have he := congrArg BitVec.toNat (beq_iff_eq.mp hb)
      simp only [BitVec.toNat_ofNat] at he
      have : rc % 2 ^ 32 = rc := Nat.mod_eq_of_lt hrc'
      omega
    · rintro rfl; decide

/-- A run of the entry block goes on at `partial` or at `full`. -/
theorem apEntry_step {bs : List MBlock} {f : Nat} {regs regs' : Regs} {m : MemoryState} {p : Prop} [Decidable p]
    {b : MBlock} (hb : blockOf bs (if p then "partial" else "full") = some b) (ha : b.args = [])
    (h : execOps T call apEntry.ops.toList (regs, m) = .ok (regs', m))
    (h11 : regs' "v11" = some (.int 1 (.val (BitVec.ofBool (decide p))))) :
    runFrom T call bs (f + 1) apEntry.ops.toList apEntry.term regs m =
      runFrom T call bs f b.ops.toList b.term regs' m := by
  simp only [runFrom, h, Interp.bind_ok]
  simp only [show apEntry.term = .condBr "v11" "partial" [] "full" [] from rfl, h11]
  by_cases hp : p
  · rw [ite_eq_left hp] at hb
    simp only [hp, decide_true, hb, List.mapM_nil, Option.pure_def, ha, bindInto]
    rfl
  · rw [ite_eq_right hp] at hb
    simp only [hp, decide_false, hb, List.mapM_nil, Option.pure_def, ha, bindInto]
    rfl

/-- The labels reached from `partial`. -/
def partL : List String := ["pu", "ps", "pl", "plb", "pdone"]

/-- The labels reached from `arr`. -/
def arrL : List String := ["fu", "fs", "fl", "flb", "fdone", "call"]

theorem partL_ok : ∀ l ∈ partL, blockOf (dirBs pd) l = blockOf applyRCLit.blocks l ∧
    ∀ b, blockOf (dirBs pd) l = some b → ∀ t ∈ tgts b.term, t ∈ partL := by
  intro l hl
  simp only [partL, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, fun b hb => by cases hb; decide⟩

theorem arrL_ok : ∀ l ∈ arrL, blockOf (dirBs pd) l = blockOf applyRCLit.blocks l ∧
    ∀ b, blockOf (dirBs pd) l = some b → ∀ t ∈ tgts b.term, t ∈ arrL := by
  intro l hl
  simp only [arrL, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, fun b hb => by cases hb; decide⟩

theorem find_congr {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self,
      find_congr fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- **The branch on the arity.** -/
theorem dirSwitch_run {f ar : Nat} {regs : Regs} {m : MemoryState} {b : MBlock} (har : ar < 65536)
    (h6 : regs "v6" = some (.int 64 (.val (BitVec.ofNat 64 ar))))
    (hb : blockOf (dirBs pd) (if ar ∈ dirAr then dn ar "" else "arr") = some b) (ha : b.args = []) :
    runFrom T call (dirBs pd) (f + 1) dirSwitch.ops.toList dirSwitch.term regs m =
      runFrom T call (dirBs pd) f b.ops.toList b.term regs m := by
  have hf : (((dirAr.map fun k => (k, dn k "")).find? fun c => BitVec.ofNat 64 c.1 == BitVec.ofNat 64 ar).map
      (·.2)).getD "arr" = if ar ∈ dirAr then dn ar "" else "arr" := by
    rw [List.find?_map]
    have hp : ∀ k ∈ dirAr, ((fun c : Nat × String => BitVec.ofNat 64 c.1 == BitVec.ofNat 64 ar) ∘
        fun k => (k, dn k "")) k = (k == ar) := by
      intro k hk
      have hk' : k < 65536 := by
        have : ∀ k ∈ dirAr, k < 65536 := by decide
        exact this k hk
      simp only [Function.comp]
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      refine ⟨fun h => ?_, fun h => by rw [h]⟩
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [find_congr hp]
    by_cases h : ar ∈ dirAr
    · have : dirAr.find? (fun k => k == ar) = some ar := by
        cases hc : dirAr.find? (fun k => k == ar) with
        | none => exact absurd (List.find?_eq_none.1 hc ar h) (by simp)
        | some k => rw [show k = ar by simpa using List.find?_some hc]
      simp [h, this]
    · have : dirAr.find? (fun k => k == ar) = none :=
        List.find?_eq_none.2 fun k hk => by simp only [beq_iff_eq]; rintro rfl; exact h hk
      simp [h, this]
  have hr : regs.int "v6" 64 = some (.val (BitVec.ofNat 64 ar)) := by simp [Regs.int, h6]
  simp only [runFrom, dirSwitch, mkBlock, execOps_nil, Interp.bind_ok, hr, hf, hb, List.mapM_nil, Option.pure_def,
    ha, bindInto]

/-! ## The names -/

/-- The registers of the cases are distinct where the runs need it. -/
theorem dnames : ∀ k ∈ dirAr, ∀ i ∈ List.range 8,
    (dn k s!"a{i}" ∉ ["x0", "x1", "v15"] ∧ dn k s!"f{i}" ∉ ["x0", "x1", "v15", dn k "fa", dn k "fp"] ∧
      dn k s!"i{i}" ∉ ["x0", "x1", dn k "fp"]) ∧
    ∀ j ∈ List.range 8, (i ≠ j → dn k s!"f{i}" ≠ dn k s!"f{j}") ∧ dn k s!"f{i}" ≠ dn k s!"a{j}" ∧
      dn k s!"f{i}" ≠ dn k s!"i{j}" := by
  decide +kernel

theorem dnames1 : ∀ k ∈ dirAr, dn k "fa" ∉ ["x0", "x1", "v15"] ∧ dn k "fp" ∉ ["x0", "x1", "v15"] ∧
    dn k "r1" ∉ ["x0", "x1", dn k "fp"] ∧ dn k "r2" ∉ ["x0", "x1", dn k "fp"] ∧
    ∀ i ∈ List.range 8, dn k "r1" ≠ dn k s!"f{i}" ∧ dn k "r2" ≠ dn k s!"f{i}" := by
  decide +kernel

/-- A block is found by its label if the labels are distinct. -/
theorem blockOf_mem : ∀ {bs : List MBlock}, (bs.map (·.label)).Nodup → ∀ b ∈ bs, blockOf bs b.label = some b
  | [], _, _, h => by cases h
  | c :: bs, hn, b, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    unfold blockOf
    rw [List.find?_cons]
    by_cases he : c.label = b.label
    · rcases List.mem_cons.1 h with rfl | h
      · simp
      · exact absurd (List.mem_map.2 ⟨b, h, he.symm⟩) h1
    · rcases List.mem_cons.1 h with rfl | h
      · exact absurd rfl he
      · rw [beq_eq_false_iff_ne.2 he]; exact blockOf_mem h2 b h

/-- The labels do not depend on the padding. -/
theorem dirBs_labels : (dirBs pd).map (·.label) = (dirBs id).map (·.label) := rfl

theorem dirBs_nodup : ((dirBs pd).map (·.label)).Nodup := by
  rw [dirBs_labels]; decide +kernel

/-- The blocks of the case of arity `k`. -/
theorem dirBlocks_of {k : Nat} (hk : k ∈ dirAr) :
    (dirBlocks pd k).map (fun b => blockOf (dirBs pd) b.label) = (dirBlocks pd k).map some :=
  List.map_congr_left fun b hb => blockOf_mem dirBs_nodup b
    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨k, hk, hb⟩)))

/-! ## The case of a small arity -/

/-- The value of a word. -/
abbrev wv (a : Nat) : RuntimeValue := .addr (.val ⟨UInt64.ofNat a⟩)

/-- The arguments of a companion on registers: the words, the last one repeated up to `c` arguments. -/
def dirVals (c : Nat) (as : List Nat) : List RuntimeValue :=
  as.map wv ++ List.replicate (c - as.length) (wv (as.getLast?.getD 0))

theorem lt_of_dirAr {k : Nat} (h : k ∈ dirAr) : 0 < k ∧ k ≤ 8 := by
  have : ∀ k ∈ dirAr, 0 < k ∧ k ≤ 8 := by decide
  exact this k h

/-- **The loads of the captured words.** -/
theorem dirLoads_run {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) {k : Nat} (hk : k ∈ dirAr)
    {c : Nat} {ws : List Nat} (hlen : ws.length + 1 = k) (hc : c + 24 + 8 * ws.length < 2 ^ 64)
    (m : MemoryState) (hw : ∀ i (h : i < ws.length), PtrAt m (c + 24 + 8 * i) ws[i]) :
    ∀ j, j ≤ ws.length → ∀ regs : Regs, regs "x0" = some (wv c) →
      ∃ regs', execOps T call ((List.range j).flatMap (dirLoad k)) (regs, m) = .ok (regs', m) ∧
        regs' "x0" = regs "x0" ∧ regs' "x1" = regs "x1" ∧ regs' "v15" = regs "v15" ∧
        ∀ i (h : i < ws.length), i < j → regs' (dn k s!"f{i}") = some (wv ws[i])
  | 0, _, regs, _ => ⟨regs, rfl, rfl, rfl, rfl, fun i _ h => absurd h (Nat.not_lt_zero i)⟩
  | j + 1, hj, regs, h0 => by
    obtain ⟨r1, e1, e2, e3, e4, e5⟩ := dirLoads_run hTp hk hlen hc m hw j (by omega) regs h0
    have hk8 := (lt_of_dirAr hk).2
    obtain ⟨⟨n1, n2, -⟩, n3⟩ := dnames k hk j (List.mem_range.2 (by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n1 n2
    have hP : (⟨UInt64.ofNat c⟩ : Pointer).address.toNat = c := UInt64.toNat_ofNat_of_lt (show c < 2 ^ 64 by omega)
    have hg : gepSem (.val ⟨UInt64.ofNat c⟩) ((24 + 8 * j : Nat) : Int) = .val (ptrAt (c + 24 + 8 * j)) := by
      rw [gepSem_nat, hP, Nat.add_assoc]
    have hld := llvmLoad_ptr_of_wordAt (hw j (by omega)) (by omega) hTp
    refine ⟨(r1.set (dn k s!"a{j}") (.addr (.val (ptrAt (c + 24 + 8 * j))))).set (dn k s!"f{j}") (wv ws[j]),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.range_succ, List.flatMap_append, execOps_append, e1, Interp.bind_ok]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dirLoad, execOps_cons, execOps_nil, execOp,
        e2, h0, wv, hg, Interp.bind_ok, Regs.set_same, hld]
      rfl
    · rw [Regs.set_other _ _ (Ne.symm n2.1), Regs.set_other _ _ (Ne.symm n1.1), e2]
    · rw [Regs.set_other _ _ (Ne.symm n2.2.1), Regs.set_other _ _ (Ne.symm n1.2.1), e3]
    · rw [Regs.set_other _ _ (Ne.symm n2.2.2.1), Regs.set_other _ _ (Ne.symm n1.2.2), e4]
    · intro i hi hij
      by_cases he : i = j
      · subst he; exact Regs.set_same _ _ _
      · obtain ⟨-, n4⟩ := dnames k hk i (List.mem_range.2 (by omega))
        obtain ⟨n5, n6, -⟩ := n4 j (List.mem_range.2 (by omega))
        rw [Regs.set_other _ _ (n5 he), Regs.set_other _ _ n6]
        exact e5 i hi (by omega)

/-- The blocks of the case of arity `k`: loads, unique, shared, call. -/
def dirB0 (k : Nat) : MBlock :=
  mkBlock (dn k "") [] ((List.range (k - 1)).flatMap (dirLoad k) ++
    [.gep (dn k "fa") "x0" 8, .load (dn k "fp") .ptr (dn k "fa")]) (.condBr "v15" (dn k "u") [] (dn k "s") [])

def dirBu (k : Nat) : MBlock :=
  mkBlock (dn k "u") [] [.call (dn k "r1") .ptr "pg_free" [("x0", .ptr)]] (.br (dn k "c") [])

def dirBs' (k : Nat) : MBlock :=
  mkBlock (dn k "s") [] ((List.range (k - 1)).map (fun i => .call (dn k s!"i{i}") .ptr "pg_inc"
    [(dn k s!"f{i}", .ptr)]) ++ [.call (dn k "r2") .ptr "pg_dec" [("x0", .ptr)]]) (.br (dn k "c") [])

def dirBc (pd : Nat → Nat) (k : Nat) : MBlock :=
  mkBlock (dn k "c") [] [.callInd (dn k "r") .ptr (dn k "fp") (dirArgs (pd k) k)] (.ret (dn k "r", .ptr))

theorem dirB_of {k : Nat} (hk : k ∈ dirAr) : blockOf (dirBs pd) (dn k "") = some (dirB0 k) ∧
    blockOf (dirBs pd) (dn k "u") = some (dirBu k) ∧ blockOf (dirBs pd) (dn k "s") = some (dirBs' k) ∧
    blockOf (dirBs pd) (dn k "c") = some (dirBc pd k) := by
  have h := dirBlocks_of (pd := pd) hk
  simp only [dirBlocks, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  exact h

/-- What the registers hold after the loads: the closure, the argument, the captured words, the code pointer. -/
structure DirRegs (k c x fp : Nat) (ws : List Nat) (r : Regs) : Prop where
  x0 : r "x0" = some (wv c)
  x1 : r "x1" = some (wv x)
  fp : r (dn k "fp") = some (wv fp)
  f : ∀ i (h : i < ws.length), r (dn k s!"f{i}") = some (wv ws[i])

/-- **The first block of the case.** -/
theorem dirB0_run {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) {k : Nat} (hk : k ∈ dirAr)
    {c x fp : Nat} {ws : List Nat} (hlen : ws.length + 1 = k) (hc : c + 24 + 8 * ws.length < 2 ^ 64)
    {m : MemoryState} (hw : ∀ i (h : i < ws.length), PtrAt m (c + 24 + 8 * i) ws[i]) (hfp : PtrAt m (c + 8) fp)
    {regs : Regs} (h0 : regs "x0" = some (wv c)) (h1 : regs "x1" = some (wv x)) {b : BitVec 1}
    (h15 : regs "v15" = some (.int 1 (.val b))) (f : Nat) :
    ∃ r, DirRegs k c x fp ws r ∧ runFrom T call (dirBs pd) (f + 1) (dirB0 k).ops.toList (dirB0 k).term regs m =
      runFrom T call (dirBs pd) f (if b = 1#1 then dirBu k else dirBs' k).ops.toList
        (if b = 1#1 then dirBu k else dirBs' k).term r m := by
  obtain ⟨r1, e1, e2, e3, e4, e5⟩ := dirLoads_run (call := call) hTp hk hlen hc m hw ws.length (Nat.le_refl _) regs h0
  obtain ⟨n1, n2, -⟩ := dnames1 k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n1 n2
  have hk8 := (lt_of_dirAr hk).2
  have hP : (⟨UInt64.ofNat c⟩ : Pointer).address.toNat = c := UInt64.toNat_ofNat_of_lt (show c < 2 ^ 64 by omega)
  have hg : gepSem (.val ⟨UInt64.ofNat c⟩) (8 : Int) = .val (ptrAt (c + 8)) := by
    have := gepSem_nat ⟨UInt64.ofNat c⟩ 8
    rwa [hP] at this
  have hld := llvmLoad_ptr_of_wordAt hfp (by omega) hTp
  have hops : execOps T call (dirB0 k).ops.toList (regs, m) = .ok ((r1.set (dn k "fa")
      (.addr (.val (ptrAt (c + 8))))).set (dn k "fp") (wv fp), m) := by
    simp only [dirB0, mkBlock, show k - 1 = ws.length by omega, execOps_append, e1, Interp.bind_ok]
    simp only [execOps_cons, execOps_nil, execOp, e2, h0, wv, hg, Interp.bind_ok, Regs.set_same, hld]
    rfl
  obtain ⟨-, b1, b2, -⟩ := dirB_of (pd := pd) hk
  refine ⟨(r1.set (dn k "fa") (.addr (.val (ptrAt (c + 8))))).set (dn k "fp") (wv fp),
    ⟨?_, ?_, Regs.set_same _ _ _, fun i hi => ?_⟩, ?_⟩
  rotate_left 3
  · simp only [runFrom, hops, Interp.bind_ok]
    have h15' : ((r1.set (dn k "fa") (.addr (.val (ptrAt (c + 8))))).set (dn k "fp") (wv fp)) "v15" =
        some (.int 1 (.val b)) := by
      rw [Regs.set_other _ _ (Ne.symm n2.2.2), Regs.set_other _ _ (Ne.symm n1.2.2), e4, h15]
    simp only [show (dirB0 k).term = .condBr "v15" (dn k "u") [] (dn k "s") [] from rfl, h15']
    by_cases hb : b = 1#1
    · subst hb
      simp only [b1, List.mapM_nil, Option.pure_def, show (dirBu k).args = [] from rfl, bindInto]
      rfl
    · simp only [show ¬ b = 1 from hb, hb, ite_false, b2, List.mapM_nil, Option.pure_def,
        show (dirBs' k).args = [] from rfl, bindInto]
  · rw [Regs.set_other _ _ (Ne.symm n2.1), Regs.set_other _ _ (Ne.symm n1.1), e2, h0]
  · rw [Regs.set_other _ _ (Ne.symm n2.2.1), Regs.set_other _ _ (Ne.symm n1.2.1), e3, h1]
  · obtain ⟨⟨-, n3, -⟩, -⟩ := dnames k hk i (List.mem_range.2 (by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n3
    rw [Regs.set_other _ _ n3.2.2.2.2, Regs.set_other _ _ n3.2.2.2.1]
    exact e5 i hi hi

/-- The result of a call replaces a register that the case does not read again. -/
theorem DirRegs.set {k c x fp : Nat} {ws : List Nat} {r : Regs} (h : DirRegs k c x fp ws r) {s : String}
    {v : RuntimeValue} (hs : s ∉ ["x0", "x1", dn k "fp"]) (hf : ∀ i, i < ws.length → s ≠ dn k s!"f{i}") :
    DirRegs k c x fp ws (r.set s v) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
  exact ⟨by rw [Regs.set_other _ _ (Ne.symm hs.1)]; exact h.x0, by rw [Regs.set_other _ _ (Ne.symm hs.2.1)]; exact h.x1,
    by rw [Regs.set_other _ _ (Ne.symm hs.2.2)]; exact h.fp,
    fun i hi => by rw [Regs.set_other _ _ (Ne.symm (hf i hi))]; exact h.f i hi⟩

/-- **The unique closure**: `pg_free`. -/
theorem dirBu_run {k : Nat} (hk : k ∈ dirAr) {c x fp : Nat} {ws : List Nat} (hlen : ws.length + 1 = k) {r : Regs}
    (h : DirRegs k c x fp ws r) {m m' : MemoryState} {v : RuntimeValue}
    (hc : call (sym "pg_free") #[wv c] m = .ok (m', #[v])) (f : Nat) :
    ∃ r', DirRegs k c x fp ws r' ∧ runFrom T call (dirBs pd) (f + 1) (dirBu k).ops.toList (dirBu k).term r m =
      runFrom T call (dirBs pd) f (dirBc pd k).ops.toList (dirBc pd k).term r' m' := by
  obtain ⟨-, -, n1, -, n2⟩ := dnames1 k hk
  have hk8 := (lt_of_dirAr hk).2
  refine ⟨r.set (dn k "r1") v, h.set n1 fun i hi => (n2 i (List.mem_range.2 (by omega))).1, ?_⟩
  obtain ⟨-, -, -, b3⟩ := dirB_of (pd := pd) hk
  simp only [runFrom, dirBu, mkBlock, execOps_cons, execOps_nil, execOp, List.mapM_cons, List.mapM_nil, h.x0,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, hc, Interp.bind_ok, b3,
    show (dirBc pd k).args = [] from rfl, bindInto]
  rfl

/-- **The increments of the captured words**, for an invariant `I` that each call of `pg_inc` carries on. -/
theorem dirIncs_run {k : Nat} (hk : k ∈ dirAr) {c x fp : Nat} {ws : List Nat} (hlen : ws.length + 1 = k)
    {I : Nat → MemoryState → Prop}
    (hI : ∀ i (h : i < ws.length) m, I i m → ∃ m' v, call (sym "pg_inc") #[wv ws[i]] m = .ok (m', #[v]) ∧ I (i + 1) m') :
    ∀ j, j ≤ ws.length → ∀ (r : Regs) (m : MemoryState), DirRegs k c x fp ws r → I 0 m →
      ∃ r' m', DirRegs k c x fp ws r' ∧ I j m' ∧
        execOps T call ((List.range j).map fun i => .call (dn k s!"i{i}") .ptr "pg_inc" [(dn k s!"f{i}", .ptr)])
          (r, m) = .ok (r', m')
  | 0, _, r, m, h, h0 => ⟨r, m, h, h0, rfl⟩
  | j + 1, hj, r, m, h, h0 => by
    obtain ⟨r1, m1, h1, h2, h3⟩ := dirIncs_run hk hlen hI j (by omega) r m h h0
    obtain ⟨m2, v, h4, h5⟩ := hI j (by omega) m1 h2
    have hk8 := (lt_of_dirAr hk).2
    refine ⟨r1.set (dn k s!"i{j}") v, m2, h1.set (dnames k hk j (List.mem_range.2 (by omega))).1.2.2 fun i hi =>
      Ne.symm ((dnames k hk i (List.mem_range.2 (by omega))).2 j (List.mem_range.2 (by omega))).2.2, h5, ?_⟩
    rw [List.range_succ, List.map_append, execOps_append, h3, Interp.bind_ok]
    simp only [List.map_cons, List.map_nil, execOps_cons, execOps_nil, execOp, List.mapM_cons, List.mapM_nil,
      h1.f j (by omega), Option.pure_def, Option.bind_eq_bind, Option.bind_some, h4, Interp.bind_ok]
    rfl

/-- **The shared closure**: `pg_inc` on the captured words, then `pg_dec`. -/
theorem dirBs_run {k : Nat} (hk : k ∈ dirAr) {c x fp : Nat} {ws : List Nat} (hlen : ws.length + 1 = k)
    {I : Nat → MemoryState → Prop}
    (hI : ∀ i (h : i < ws.length) m, I i m → ∃ m' v, call (sym "pg_inc") #[wv ws[i]] m = .ok (m', #[v]) ∧ I (i + 1) m')
    {Q : MemoryState → Prop}
    (hD : ∀ m, I ws.length m → OkOrFail (call (sym "pg_dec") #[wv c] m) fun r => r.2 = #[wv c] ∧ Q r.1)
    {r : Regs} {m : MemoryState} (h : DirRegs k c x fp ws r) (h0 : I 0 m) (f : Nat) :
    (∃ op, runFrom T call (dirBs pd) (f + 1) (dirBs' k).ops.toList (dirBs' k).term r m = .fail op) ∨
    ∃ r' m', DirRegs k c x fp ws r' ∧ Q m' ∧
      runFrom T call (dirBs pd) (f + 1) (dirBs' k).ops.toList (dirBs' k).term r m =
        runFrom T call (dirBs pd) f (dirBc pd k).ops.toList (dirBc pd k).term r' m' := by
  obtain ⟨r1, m1, h1, h2, h3⟩ := dirIncs_run (T := T) hk hlen hI ws.length (Nat.le_refl _) r m h h0
  obtain ⟨-, -, -, n1, n2⟩ := dnames1 k hk
  have hk8 := (lt_of_dirAr hk).2
  obtain ⟨-, -, -, b3⟩ := dirB_of (pd := pd) hk
  rcases hD m1 h2 with ⟨op, hop⟩ | ⟨⟨m2, rs⟩, hr, hrs, hQ⟩
  · refine .inl ⟨op, ?_⟩
    simp only [runFrom, dirBs', mkBlock, show k - 1 = ws.length by omega, execOps_append, h3, Interp.bind_ok,
      execOps_cons, execOp, List.mapM_cons, List.mapM_nil, h1.x0, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, hop]
    rfl
  · simp only at hrs hQ
    subst hrs
    refine .inr ⟨r1.set (dn k "r2") (wv c), m2, h1.set n1 fun i hi => (n2 i (List.mem_range.2 (by omega))).2, hQ, ?_⟩
    simp only [runFrom, dirBs', mkBlock, show k - 1 = ws.length by omega, execOps_append, h3, Interp.bind_ok,
      execOps_cons, execOps_nil, execOp, List.mapM_cons, List.mapM_nil, h1.x0, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, hr, b3, show (dirBc pd k).args = [] from rfl, bindInto]
    rfl

/-- `dirIncs_run` with increments that may fail. -/
theorem dirIncs_runF {k : Nat} (hk : k ∈ dirAr) {c x fp : Nat} {ws : List Nat} (hlen : ws.length + 1 = k)
    {I : Nat → MemoryState → Prop}
    (hI : ∀ i (h : i < ws.length) m, I i m →
      OkOrFail (call (sym "pg_inc") #[wv ws[i]] m) fun s => (∃ v, s.2 = #[v]) ∧ I (i + 1) s.1) :
    ∀ j, j ≤ ws.length → ∀ (r : Regs) (m : MemoryState), DirRegs k c x fp ws r → I 0 m →
      OkOrFail (execOps T call ((List.range j).map fun i => .call (dn k s!"i{i}") .ptr "pg_inc" [(dn k s!"f{i}", .ptr)])
        (r, m)) fun s => DirRegs k c x fp ws s.1 ∧ I j s.2
  | 0, _, r, m, h, h0 => .inr ⟨_, rfl, h, h0⟩
  | j + 1, hj, r, m, h, h0 => by
    rw [List.range_succ, List.map_append, execOps_append]
    refine OkOrFail.bind (dirIncs_runF hk hlen hI j (by omega) r m h h0) ?_
    rintro ⟨r1, m1⟩ ⟨h1, h2⟩
    have hk8 := (lt_of_dirAr hk).2
    simp only at h1 h2
    simp only [List.map_cons, List.map_nil, execOps_cons, execOps_nil, execOp, List.mapM_cons, List.mapM_nil,
      h1.f j (by omega), Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    refine OkOrFail.bind (Q := fun s => DirRegs k c x fp ws s.1 ∧ I (j + 1) s.2) ?_ fun s hs => .inr ⟨s, rfl, hs⟩
    refine OkOrFail.bind (hI j (by omega) m1 h2) ?_
    rintro ⟨m2, _⟩ ⟨⟨v, rfl⟩, h5⟩
    exact .inr ⟨_, rfl, h1.set (dnames k hk j (List.mem_range.2 (by omega))).1.2.2 fun i hi =>
      Ne.symm ((dnames k hk i (List.mem_range.2 (by omega))).2 j (List.mem_range.2 (by omega))).2.2, h5⟩

/-- `dirBs_run` with increments that may fail. -/
theorem dirBs_runF {k : Nat} (hk : k ∈ dirAr) {c x fp : Nat} {ws : List Nat} (hlen : ws.length + 1 = k)
    {I : Nat → MemoryState → Prop}
    (hI : ∀ i (h : i < ws.length) m, I i m →
      OkOrFail (call (sym "pg_inc") #[wv ws[i]] m) fun s => (∃ v, s.2 = #[v]) ∧ I (i + 1) s.1)
    {Q : MemoryState → Prop}
    (hD : ∀ m, I ws.length m → OkOrFail (call (sym "pg_dec") #[wv c] m) fun r => r.2 = #[wv c] ∧ Q r.1)
    {r : Regs} {m : MemoryState} (h : DirRegs k c x fp ws r) (h0 : I 0 m) (f : Nat) :
    (∃ op, runFrom T call (dirBs pd) (f + 1) (dirBs' k).ops.toList (dirBs' k).term r m = .fail op) ∨
    ∃ r' m', DirRegs k c x fp ws r' ∧ Q m' ∧
      runFrom T call (dirBs pd) (f + 1) (dirBs' k).ops.toList (dirBs' k).term r m =
        runFrom T call (dirBs pd) f (dirBc pd k).ops.toList (dirBc pd k).term r' m' := by
  obtain ⟨-, -, -, n1, n2⟩ := dnames1 k hk
  have hk8 := (lt_of_dirAr hk).2
  obtain ⟨-, -, -, b3⟩ := dirB_of (pd := pd) hk
  rcases dirIncs_runF (T := T) hk hlen hI ws.length (Nat.le_refl _) r m h h0 with ⟨op, hop⟩ | ⟨⟨r1, m1⟩, h3, h1, h2⟩
  · refine .inl ⟨op, ?_⟩
    simp only [runFrom, dirBs', mkBlock, show k - 1 = ws.length by omega, execOps_append, hop]
    rfl
  simp only at h1 h2
  rcases hD m1 h2 with ⟨op, hop⟩ | ⟨⟨m2, rs⟩, hr, hrs, hQ⟩
  · refine .inl ⟨op, ?_⟩
    simp only [runFrom, dirBs', mkBlock, show k - 1 = ws.length by omega, execOps_append, h3, Interp.bind_ok,
      execOps_cons, execOp, List.mapM_cons, List.mapM_nil, h1.x0, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, hop]
    rfl
  · simp only at hrs hQ
    subst hrs
    refine .inr ⟨r1.set (dn k "r2") (wv c), m2, h1.set n1 fun i hi => (n2 i (List.mem_range.2 (by omega))).2, hQ, ?_⟩
    simp only [runFrom, dirBs', mkBlock, show k - 1 = ws.length by omega, execOps_append, h3, Interp.bind_ok,
      execOps_cons, execOps_nil, execOp, List.mapM_cons, List.mapM_nil, h1.x0, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, hr, b3, show (dirBc pd k).args = [] from rfl, bindInto]
    rfl

theorem mapM_f {k : Nat} {ws : List Nat} {r : Regs}
    (h : ∀ i (h : i < ws.length), r (dn k s!"f{i}") = some (wv ws[i])) :
    ∀ j, j ≤ ws.length → ((List.range j).map fun i => (dn k s!"f{i}", MTy.ptr)).mapM (fun a => r a.1) =
      some ((ws.take j).map wv)
  | 0, _ => by simp
  | j + 1, hj => by
    rw [List.range_succ, List.map_append, List.mapM_append, mapM_f h j (by omega)]
    simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, h j (by omega)]
    rw [List.take_add_one, List.getElem?_eq_getElem (show j < ws.length by omega)]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
    rfl

/-- The arguments of the call in the registers. -/
theorem dirArgs_mapM {n k : Nat} {c x fp : Nat} {ws : List Nat} (hlen : ws.length + 1 = k) (hn : k ≤ n)
    {r : Regs} (h : DirRegs k c x fp ws r) :
    (dirArgs n k).mapM (fun a => r a.1) = some (dirVals n (ws ++ [x])) := by
  have hm := mapM_f h.f ws.length (Nat.le_refl _)
  rw [List.take_length] at hm
  have hr : ∀ j, (List.replicate j ("x1", MTy.ptr)).mapM (fun a => r a.1) = some (List.replicate j (wv x)) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp only [List.replicate_succ, List.mapM_cons, h.x1, ih]; rfl
  rw [dirArgs, show k - 1 = ws.length by omega, List.mapM_append, hm, hr,
    show n - ws.length = (n - (ws ++ [x]).length) + 1 by simp; omega]
  simp [dirVals, List.replicate_succ]

/-- **The call and the return.** -/
theorem dirBc_run {k : Nat} {c x fp : Nat} {ws : List Nat} (hlen : ws.length + 1 = k) (hn : k ≤ pd k)
    {r : Regs} (h : DirRegs k c x fp ws r) {m : MemoryState} {s : ByteArray}
    (hg : m.globalAt? ⟨UInt64.ofNat fp⟩ = some s) {Q : MemoryState × Array RuntimeValue → Prop}
    (hc : OkOrFail (call s (dirVals (pd k) (ws ++ [x])).toArray m) Q) (hQ : ∀ a, Q a → ∃ v, a.2 = #[v]) (f : Nat) :
    OkOrFail (runFrom T call (dirBs pd) (f + 1) (dirBc pd k).ops.toList (dirBc pd k).term r m) fun a => Q (a.2, #[a.1]) := by
  have ha := dirArgs_mapM hlen hn h
  rcases hc with ⟨op, hop⟩ | ⟨⟨m1, rs⟩, hr, hq⟩
  · refine .inl ⟨op, ?_⟩
    simp only [runFrom, dirBc, mkBlock, execOps_cons, execOp, h.fp, ha, wv, hg, hop]
    rfl
  · obtain ⟨v, hv⟩ := hQ _ hq
    simp only at hv
    subst hv
    refine .inr ⟨(v, m1), ?_, hq⟩
    simp only [runFrom, dirBc, mkBlock, execOps_cons, execOps_nil, execOp, h.fp, ha, wv, hg, hr, Interp.bind_ok]
    simp only [Pure.pure, execOps_nil, Interp.bind_ok, Regs.set_same]

/-! ## The companion on registers -/

/-- The companion of a declaration with `n` object parameters, on `c` registers. -/
def dirCloN (s : String) (n c : Nat) : MFunc :=
  { name := s ++ "._clo", params := (dirPs c (cloArgs n)).map (·.2), ret := MTy.ptr,
    blocks := [{ label := "entry", args := dirPs c (cloArgs n),
                 ops := #[MOp.call (nm "v" (2 * n)) MTy.ptr s (cloArgs n)], term := MTerm.ret (nm "v" (2 * n), MTy.ptr) }] }

theorem mapM_congr_regs {R R' : Regs} : ∀ {ps : List MArg}, (∀ a ∈ ps, R a.1 = R' a.1) →
    ps.mapM (fun a => R a.1) = ps.mapM (fun a => R' a.1)
  | [], _ => rfl
  | p :: ps, h => by
    simp only [List.mapM_cons, h p List.mem_cons_self,
      mapM_congr_regs fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem bindArgs_mapM :∀ (ps : List MArg) (vs : List RuntimeValue), ps.length = vs.length → (ps.map (·.1)).Nodup →
    ∃ R, bindArgs ps vs = some R ∧ ps.mapM (fun a => R a.1) = some vs
  | [], [], _, _ => ⟨_, rfl, rfl⟩
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | p :: ps, v :: vs, h, hn => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    obtain ⟨R, h3, h4⟩ := bindArgs_mapM ps vs (Nat.succ.inj h) h2
    refine ⟨R.set p.1 v, by simp only [bindArgs, h3]; rfl, ?_⟩
    have h5 : ps.mapM (fun a => (R.set p.1 v) a.1) = ps.mapM (fun a => R a.1) :=
      mapM_congr_regs fun a ha =>Regs.set_other _ _ fun he => h1 (by
        show p.1 ∈ _; rw [← he]; exact List.mem_map_of_mem ha)
    simp only [List.mapM_cons, Regs.set_same, h5, h4]
    rfl

theorem cloArgs_len : ∀ n, (cloArgs n).length = n
  | 0 => rfl
  | n + 1 => by simp [cloArgs, cloArgs_len n]

theorem cloArgs_mem : ∀ {n : Nat} {a : MArg}, a ∈ cloArgs n → ∃ k, k < n ∧ a = (cloV k, MTy.ptr)
  | 0, _, h => by cases h
  | n + 1, a, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨k, h1, h2⟩ := cloArgs_mem h; exact ⟨k, by omega, h2⟩
    · exact ⟨n, by omega, List.mem_singleton.1 h⟩

theorem cloArgs_nodup : ∀ n, ((cloArgs n).map (·.1)).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    simp only [cloArgs, List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.2 ⟨cloArgs_nodup n, by simp, ?_⟩
    intro a ha b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    obtain ⟨k, h1, rfl⟩ := cloArgs_mem hp
    rw [List.mem_singleton.1 hb]
    exact cloV_ne k n (by omega)

theorem dirPs_nodup (c n : Nat) : ((dirPs c (cloArgs n)).map (·.1)).Nodup := by
  rw [dirPs, List.map_append]
  refine List.nodup_append.2 ⟨cloArgs_nodup n, ?_, ?_⟩
  · rw [List.map_map]
    refine List.Pairwise.map _ (R := (· ≠ ·)) (fun i j h => ?_) List.nodup_range
    exact nm_ne (p := "dx") (q := "dx") (by simp [DigitFree]) (by simp [DigitFree]) h
  · intro a ha b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    obtain ⟨k, -, rfl⟩ := cloArgs_mem hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
    exact nm_ne_pfx (p := "v") (q := "dx") (c := 'v') (d := 'd') rfl rfl (by decide) _ _

theorem mapM_len {α β : Type} {g : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM g = some r →
    r.length = l.length
  | [], _, h => by cases h; rfl
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases h1 : g a with
    | none => rw [h1] at h; cases h
    | some b =>
      cases h2 : l.mapM g with
      | none => rw [h1, h2] at h; cases h
      | some t => rw [h1, h2] at h; cases h; simp [mapM_len h2]

/-- **The run of the companion on registers.** -/
theorem dirCloN_run (s : String) (f c : Nat) (m : MemoryState) (as : List Nat) :
    runFuncCFG T call (f + 1) (dirCloN s as.length c) (dirVals c as).toArray m =
      (call (sym s) (as.map wv).toArray { m with depth := m.depth + 1 } >>= fun r =>
        match r.2.toList with
        | [rv] => .ok (r.1.popFrame m.depth, #[rv])
        | _ => .fail none) := by
  have key : ∃ R, bindArgs (dirPs c (cloArgs as.length)) (dirVals c as) = some R ∧
      (cloArgs as.length).mapM (fun a => R a.1) = some (as.map wv) := by
    obtain ⟨R, h1, h2⟩ := bindArgs_mapM (dirPs c (cloArgs as.length)) (dirVals c as)
      (by simp [dirPs, dirVals, cloArgs_len]) (dirPs_nodup c _)
    refine ⟨R, h1, ?_⟩
    rw [dirPs, List.mapM_append] at h2
    cases h3 : (cloArgs as.length).mapM (fun a => R a.1) with
    | none => rw [h3] at h2; cases h2
    | some us =>
      rw [h3] at h2
      cases h4 : ((List.range (c - (cloArgs as.length).length)).map
          fun i => ("dx" ++ toString i, MTy.ptr)).mapM (fun a => R a.1) with
      | none => rw [h4] at h2; cases h2
      | some ws =>
        rw [h4] at h2
        have h5 : us ++ ws = dirVals c as := Option.some.inj h2
        have hl : us.length = (as.map wv).length := by
          rw [mapM_len h3, cloArgs_len, List.length_map]
        rw [(List.append_inj h5 hl).1]
  obtain ⟨R, h1, h2⟩ := key
  simp only [runFuncCFG, dirCloN, h1, runFrom, execOps_cons, execOp, h2]
  cases hc : call (sym s) (as.map wv).toArray { m with depth := m.depth + 1 } with
  | fail op => rfl
  | ub op => rfl
  | ok r =>
    obtain ⟨m', rs⟩ := r
    simp only [Interp.bind_ok]
    cases h : rs.toList with
    | nil => rfl
    | cons rv t =>
      cases t with
      | nil => simp [execOps_nil, Regs.set_same]
      | cons _ _ => rfl

end PureVeir.Proof.Dir
