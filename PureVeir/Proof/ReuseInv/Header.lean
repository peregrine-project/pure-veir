module

public import PureVeir.Proof.ReuseInv.General
public import PureVeir.Proof.RcBorrow.RenRun
public meta import PureVeir.Compiler.RCReuse
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all PureVeir.Proof.RcBorrow.RenRun
import all Init.Data.Repr

/-!
# The check of the header before a reuse of memory

A reset or a reuse for `n` fields takes the memory of an object only if its count is `1` and its header states `n` fields
(`hdrOps`, `hdr_chk`). So the size of the object need not be known from the program: an object of another size takes the
path of a shared object.

`resetMLitH`: the emitted reset with this check; a box goes to a block of its own. `resetMLitH_run`: on an object its run is
that of `resetMLitG`, the text without the check, whose count is compared with `q`: `q = 1` if the sizes agree, and `q = 0`,
the path of a shared object, if they do not. `resetMLitH_odd`: the run on a box.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof.Ren

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Two runs with the same result -/

/-- Two runs that differ at most in the operation that a failure names. -/
def SameRun {α : Type} (x y : Interp α) : Prop := RefR Eq x y ∧ RefR Eq y x

theorem SameRun.okOrFail {α : Type} {x y : Interp α} {Q : α → Prop} (h : SameRun x y) (hy : OkOrFail y Q) :
    OkOrFail x Q := by
  rcases hy with ⟨op, rfl⟩ | ⟨a, rfl, ha⟩
  · cases x with
    | ok b => exact absurd h.1 (by simp [RefR])
    | ub o => exact absurd h.1 (by simp [RefR])
    | fail o => exact .inl ⟨o, rfl⟩
  · cases x with
    | ok b => cases h.1; exact .inr ⟨_, rfl, ha⟩
    | ub o => exact absurd h.1 (by simp [RefR])
    | fail o => exact .inl ⟨o, rfl⟩

theorem SameRun.ok {α : Type} {x y : Interp α} {a : α} (h : SameRun x y) (hy : y = .ok a) : x = .ok a := by
  subst hy
  cases x with
  | ok b => cases h.1; rfl
  | ub o => exact absurd h.1 (by simp [RefR])
  | fail o => exact absurd h.2 (by simp [RefR])

theorem SameRun.bind {α β : Type} {x y : Interp α} (h : SameRun x y) (f : α → Interp β) :
    SameRun (x >>= f) (y >>= f) :=
  ⟨RefR.bind h.1 fun a b hab => by subst hab; exact RefR.refl _,
    RefR.bind h.2 fun a b hab => by subst hab; exact RefR.refl _⟩

/-! ## Runs that differ in registers that the blocks do not read -/

/-- The names outside `K`, as the good names of the renaming `id`. -/
def outK (K : List String) (s : String) : String := if s ∈ K then s ++ "#" else s

theorem gd_outK {K : List String} {s : String} : gd id (outK K) s = true ↔ s ∉ K := by
  simp only [gd, id, outK, beq_iff_eq]
  by_cases h : s ∈ K
  · simp only [h, ite_true, not_true, iff_false]
    intro e
    have := congrArg String.length e
    simp at this
  · simp [h]

theorem rr_outK {K : List String} {ri ro : Regs} : RR id (outK K) ri ro ↔ ∀ s, s ∉ K → ri s = ro s := by
  simp only [RR, gd_outK, id]

/-- The jumps to the labels `P`, whose blocks are the same in both lists and use no name of `K`. -/
theorem jr_out {K : List String} {P : String → Prop} {L R : List MBlock}
    (hb : ∀ l, P l → blockOf L l = blockOf R l ∧ ∀ b, blockOf R l = some b → gdB id (outK K) b = true ∧
      ∀ t ∈ termTargets b.term, P t) : ∀ f, JR T id (outK K) P call call L R f
  | 0 => fun l _ as _ ri ro m _ => by rw [jmp_zero]; exact trivial
  | f + 1 => fun l hl as ha ri ro m h => by
    obtain ⟨h1, h2⟩ := hb l hl
    cases hR : blockOf R l with
    | none => unfold jmp; rw [h1, hR]; exact trivial
    | some b =>
      obtain ⟨h3, h4⟩ := h2 b hR
      exact jmp_ren (fun s a m => RefR.refl _) (jr_out hb f) hR (by rw [renB_id, h1]; exact hR) h3 h4 as ha h m

/-- **Two jumps to the same block** from registers that agree outside `K` have the same result. -/
theorem jmp_out {K : List String} {P : String → Prop} {L R : List MBlock}
    (hb : ∀ l, P l → blockOf L l = blockOf R l ∧ ∀ b, blockOf R l = some b → gdB id (outK K) b = true ∧
      ∀ t ∈ termTargets b.term, P t) (f : Nat) {l : String} (hl : P l) {ri ro : Regs}
    (h : ∀ s, s ∉ K → ri s = ro s) (m : MemoryState) :
    SameRun (jmp T call L f l [] ri m) (jmp T call R f l [] ro m) := by
  refine ⟨jr_out hb f l hl [] (fun _ h => by cases h) ri ro m (rr_outK.2 h),
    jr_out (fun l hl => ?_) f l hl [] (fun _ h => by cases h) ro ri m (rr_outK.2 fun s hs => (h s hs).symm)⟩
  obtain ⟨h1, h2⟩ := hb l hl
  exact ⟨h1.symm, fun b hb => h2 b (h1 ▸ hb)⟩

/-! ## The check -/

theorem icmp_eq_val {w : Nat} (x y : BitVec w) :
    (LLVM.Int.val x).icmp (LLVM.Int.val y) LLVM.IntPred.eq = LLVM.Int.val (if x = y then 1#1 else 0#1) := by
  simp only [LLVM.Int.icmp, LLVM.IntPred.eval, Id.run]
  by_cases h : x = y
  · subst h; simp
  · have : (x == y) = false := by simpa using h
    simp only [this, h, ite_false]; rfl

theorem bvOfNat_iff {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) : BitVec.ofNat w a = BitVec.ofNat w b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg BitVec.toNat h
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

theorem and_bits (p q : Prop) [Decidable p] [Decidable q] :
    (LLVM.Int.val (if p then 1#1 else 0#1)).and (LLVM.Int.val (if q then 1#1 else 0#1)) =
      LLVM.Int.val (if p ∧ q then 1#1 else 0#1) := by
  by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq, ite_true, ite_false, and_true, and_false, true_and, false_and] <;>
    decide

/-- **The run of the check** on an object with the count `c` and `s` fields. -/
theorem hdr_chk {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) (regs : Regs) {a c s n : Nat} (ha : a + 8 < 2 ^ 64) (h0 : a ≠ 0)
    (hx0 : regs "x0" = some (.addr (.val ⟨UInt64.ofNat a⟩))) (m : MemoryState) (hc : ScalarAt m a 4 c)
    (hs : ScalarAt m (a + 6) 1 s) (hn : n < 256) :
    ∃ regsK, execOps T call (hdrOps n) (regs, ({ m with depth := m.depth + 1 } : MemoryState)) =
        .ok (regsK, { m with depth := m.depth + 1 }) ∧
      regsK "k9" = some (.int 1 (.val (if c = 1 ∧ s = n then 1#1 else 0#1))) ∧
      ∀ t, t ∉ ["k1", "k2", "k3", "k5", "k6", "k7", "k8", "k9"] → regsK t = regs t := by
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 by omega)
  have hL := load_depth_i32' hT (a := ⟨UInt64.ofNat a⟩) (m := m) (w := c)
    (by rw [hP]; exact h0) (by rw [hP]; exact hc)
  have hL6 := load_depth_i8 hT8 (m := m) (a := a + 6) (w := s) (by omega) hs
  have hc32 : c < 2 ^ 32 := by have := hc.1; simpa using this
  have hs8 : s < 2 ^ 8 := by have := hs.1; simpa using this
  have hpr : LLVM.IntPred.fromNat 0 = some LLVM.IntPred.eq := rfl
  have h1 : BitVec.ofInt 32 1 = BitVec.ofNat 32 1 := rfl
  have h2 : BitVec.ofInt 8 (n : Nat) = BitVec.ofNat 8 n := BitVec.ofInt_natCast _ _
  have hg6 := ptr_add6 (a := a) (by omega)
  simp only [hdrOps, execOps_cons, execOps_nil, execOp, hx0, hL, Interp.bind_ok, Interp.pure_eq, Regs.int, regs_set_apply,
    String.reduceEq, ↓reduceIte, ↓reduceDIte, hpr, hg6, hL6, h1, h2, icmp_eq_val, binopSem, and_bits,
    bvOfNat_iff hc32 (show 1 < 2 ^ 32 by decide), bvOfNat_iff hs8 (show n < 2 ^ 8 by omega)]
  refine ⟨_, rfl, by simp only [regs_set_apply, ↓reduceIte], fun t ht => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
  simp only [regs_set_apply, ht, ite_false]

/-! ## The argument of a reset -/

/-- The fields in the mask `M` of a reset of `n` fields exist in an object with `len` fields. -/
def MaskOK (n M len : Nat) : Prop := ∀ i, i < n → M.testBit i = true → i < len

instance (n M len : Nat) : Decidable (MaskOK n M len) := by unfold MaskOK; infer_instance

/-- The argument `a` of a reset of `n` fields with the mask `M`, and the fields `Lz` in the mask: a box, or a counted object
    with a constructor tag. The object may have another number of fields than `n`. -/
def RShape (G : List CEnt) (m : MemoryState) (a n M : Nat) (Lz : List Nat) : Prop :=
  (a % 2 = 1 ∧ Lz = []) ∨ ∃ g ∈ G, ∃ tg, a = g.a ∧ BytesVal m (g.a + 7) 1 tg ∧ tg < 245 ∧ MaskOK n M g.ws.length ∧
    Lz = selK g M true (List.range n)

/-- **The λpure values that a reset takes**: a constructor value that has the fields in the mask, or a number that is a box
    with a constructor tag. -/
def RArg (n M : Nat) (v : IVal) : Prop :=
  (∃ ci os, v = .ctor ci os [] ∧ ci.cidx < 245 ∧ MaskOK n M os.length) ∨
    ∃ k, v = .num k ∧ k < 245 ∧ MaskOK n M 0

/-- The values that a reset of `n` fields with the mask `M` takes, as a check: a constructor that has the fields in the
    mask, or a number that is a box of a constructor without fields. A reuse of an object takes the values with
    `n = 0`. -/
def skArg (n M : Nat) : IVal → Bool
  | .ctor _ os _ => decide (MaskOK n M os.length)
  | .num k => decide (k < 245) && decide (MaskOK n M 0)
  | _ => false

theorem RArg.skArg {n M : Nat} {v : IVal} (h : RArg n M v) : skArg n M v = true := by
  rcases h with ⟨ci, os, rfl, -, h⟩ | ⟨k, rfl, h1, h2⟩
  · simpa [Proof.skArg] using h
  · simp [Proof.skArg, h1, h2]

/-- An argument that passes the check, if its constructor has a small tag and no scalar fields. -/
theorem skArg.rarg {n M : Nat} {v : IVal} (h : Proof.skArg n M v = true)
    (hc : ∀ ci os sc, v = .ctor ci os sc → ci.cidx < 245 ∧ sc = []) : RArg n M v := by
  cases v with
  | ctor ci os sc =>
    obtain ⟨h1, rfl⟩ := hc ci os sc rfl
    exact .inl ⟨ci, os, rfl, h1, by simpa [Proof.skArg] using h⟩
  | num k => simp only [Proof.skArg, Bool.and_eq_true, decide_eq_true_eq] at h; exact .inr ⟨k, rfl, h⟩
  | _ => cases h

/-- The fields in the mask, by their indices. -/
theorem selK_eq_filterM {g : CEnt} {n M : Nat} (hn : MaskOK n M g.ws.length) :
    ListRel (fun i a => ∃ h : i < g.ws.length, a = g.ws[i]) ((List.range n).filter M.testBit)
      (selK g M true (List.range n)) := by
  have key : ∀ ks : List Nat, (∀ k ∈ ks, M.testBit k = true → k < g.ws.length) →
      ListRel (fun i a => ∃ h : i < g.ws.length, a = g.ws[i]) (ks.filter M.testBit) (selK g M true ks) := by
    intro ks
    induction ks with
    | nil => intro _; exact .nil
    | cons k ks ih =>
      intro hk
      have ih' := ih fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')
      by_cases hb : M.testBit k = true
      · have hkl := hk k List.mem_cons_self hb
        have e1 : selK g M true (k :: ks) = g.ws[k] :: selK g M true ks := by
          simp [selK, hb, List.getElem?_eq_getElem hkl]
        rw [e1, List.filter_cons_of_pos hb]
        exact .cons ⟨hkl, rfl⟩ ih'
      · have e1 : selK g M true (k :: ks) = selK g M true ks := by simp [selK, hb]
        rw [e1, List.filter_cons_of_neg hb]
        exact ih'
  exact key _ fun k hk => hn k (by simpa using hk)

/-- Without fields the mask is empty. -/
theorem filter_maskOK {n M : Nat} (h : MaskOK n M 0) : (List.range n).filter M.testBit = [] := by
  rw [List.filter_eq_nil_iff]
  intro i hi hb
  exact absurd (h i (by simpa using hi) hb) (Nat.not_lt_zero _)

/-- The number of fields in the header. -/
theorem CObj.sizeAt {m : MemoryState} {e : CEnt} {n : Nat} (h : CObj m e n) : ScalarAt m (e.a + 6) 1 e.ws.length :=
  h.obj.scalarAt (by omega) (by have := h.size; omega) h.other

/-! ## The reset with the check -/

/-- **The emitted reset of `n` fields with the mask `M` and the check of the header.** A box is no object, so it gives no
    token; an object with the count `1` and `n` fields gives its memory; any other object is released. -/
def resetMLitH (name : String) (n M : Nat) : MFunc :=
  { name, params := [MTy.ptr], ret := MTy.ptr,
    blocks := { label := "entry", args := [("x0", MTy.ptr)],
                ops := #[MOp.cast "v1" "ptrtoint" MTy.ptr (MTy.i 64) "x0", MOp.const "c2" (MTy.i 64) 1,
                         MOp.binop "k10" "and" (MTy.i 64) "v1" "c2", MOp.icmp "v3" 0 (MTy.i 64) "k10" "c2"],
                term := MTerm.condBr "v3" "box" [] "chk" [] } ::
              { label := "box", args := [], ops := #[MOp.cast "k11" "inttoptr" (MTy.i 64) MTy.ptr "c2"],
                term := MTerm.ret ("k11", MTy.ptr) } ::
              { label := "chk", args := [], ops := (hdrOps n).toArray, term := MTerm.condBr "k9" "uniq" [] "shared" [] } ::
              (resetMLitG name n M).blocks.tail }

/-- The registers of the entry and of the check. -/
def hdrK : List String := ["v1", "c2", "v3", "k1", "k2", "k3", "k5", "k6", "k7", "k8", "k9", "k10", "k11"]

/-- The entry block: the low bit of the address. -/
theorem resetH_entry (regs : Regs) {a : Nat} (ha : a < 2 ^ 64) (hx0 : regs "x0" = some (.addr (.val ⟨UInt64.ofNat a⟩)))
    (m : MemoryState) :
    ∃ regsE, execOps T call [MOp.cast "v1" "ptrtoint" MTy.ptr (MTy.i 64) "x0", MOp.const "c2" (MTy.i 64) 1,
        MOp.binop "k10" "and" (MTy.i 64) "v1" "c2", MOp.icmp "v3" 0 (MTy.i 64) "k10" "c2"] (regs, m) = .ok (regsE, m) ∧
      regsE "v3" = some (.int 1 (.val (if a % 2 = 1 then 1#1 else 0#1))) ∧ regsE "c2" = some (.int 64 (.val 1#64)) ∧
      ∀ s, s ∉ hdrK → regsE s = regs s := by
  have hP : (UInt64.ofNat a).toBitVec.toNat = a := UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 by omega)
  have hpr : LLVM.IntPred.fromNat 0 = some LLVM.IntPred.eq := rfl
  have h1 : BitVec.ofInt 64 1 = 1#64 := rfl
  have hand : ∀ x y : BitVec 64, (LLVM.Int.val x).and (LLVM.Int.val y) = LLVM.Int.val (x &&& y) := fun _ _ => rfl
  have hbit : ((UInt64.ofNat a).toBitVec &&& 1#64 = 1#64) ↔ a % 2 = 1 := by
    have := lowbit_and (UInt64.ofNat a).toBitVec
    rw [hP] at this
    rw [← beq_iff_eq, this]; simp
  simp only [execOps_cons, execOps_nil, execOp, castSem, hx0, Interp.bind_ok, Interp.pure_eq, Regs.int, regs_set_apply,
    String.reduceEq, ↓reduceIte, ↓reduceDIte, hpr, h1, binopSem, LLVM.Ptr.toInt_val, hand, icmp_eq_val, hbit]
  refine ⟨_, rfl, by simp only [regs_set_apply, ↓reduceIte], by simp only [regs_set_apply, String.reduceEq, ↓reduceIte],
    fun t ht => ?_⟩
  simp only [hdrK, List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
  simp only [regs_set_apply, ht, ite_false]

/-- **The run on a box**: no token. -/
theorem resetMLitH_odd (name : String) (n M : Nat) {a : Nat} (ha : a < 2 ^ 64) (hodd : a % 2 = 1) (m : MemoryState)
    (f : Nat) : runFuncCFG T call (f + 2) (resetMLitH name n M) #[.addr (.val ⟨UInt64.ofNat a⟩)] m =
      .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth, #[.addr (.val (ptrAt 1))]) := by
  obtain ⟨regsE, hE, h3, hc2, -⟩ := resetH_entry (T := T) (call := call)
    (Regs.set (fun _ => none) "x0" (.addr (.val ⟨UInt64.ofNat a⟩))) ha (Regs.set_same _ _ _) { m with depth := m.depth + 1 }
  have hpf : ∀ mm : MemoryState, mm.ptrFromInt (.val 1#64) = .val (ptrAt 1) :=
    fun mm => by simpa using ptrFromInt_ofInt mm (a := 1) (by decide)
  have h11 : ((1#1 : BitVec 1) = 1) = True := by decide
  simp only [hodd, ite_true] at h3
  simp only [runFuncCFG, resetMLitH, bindArgs, Option.map, runFrom, hE, Interp.bind_ok, h3, h11, ite_true, blockOf,
    List.find?, String.reduceBEq, List.mapM_nil, Option.pure_def, bindInto, execOps_cons, execOps_nil, execOp, hc2, castSem,
    ↓reduceDIte, hpf, Regs.set_same, Interp.pure_eq]

/-! ### The blocks after the check -/

theorem good_a (c : Nat) : s!"a{c}" ∉ hdrK := by
  have h : ∀ t, t.toList.head? ≠ some 'a' → s!"a{c}" ≠ t := fun t ht e => ht (by rw [← e]; rfl)
  simp only [hdrK, List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h _ (by decide)

theorem good_v {c : Nat} (hc : 4 ≤ c) : s!"v{c}" ∉ hdrK := by
  have h : ∀ t, t.toList.head? ≠ some 'v' → s!"v{c}" ≠ t := fun t ht e => ht (by rw [← e]; rfl)
  have h1 : s!"v{c}" ≠ "v1" := by
    rw [← show s!"v{1}" = "v1" by simp only [toString]; rfl]; exact v_ne_v (by omega)
  have h3 : s!"v{c}" ≠ "v3" := by
    rw [← show s!"v{3}" = "v3" by simp only [toString]; rfl]; exact v_ne_v (by omega)
  simp only [hdrK, List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨h1, ?_, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h _ (by decide)

theorem good_c {c : Nat} (hc : 4 ≤ c) : s!"c{c}" ∉ hdrK := by
  have h : ∀ t, t.toList.head? ≠ some 'c' → s!"c{c}" ≠ t := fun t ht e => ht (by rw [← e]; rfl)
  have h2 : s!"c{c}" ≠ "c2" := by
    rw [← show s!"c{2}" = "c2" by simp only [toString]; rfl]; exact c_ne_c (by omega)
  simp only [hdrK, List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨?_, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h _ (by decide)

theorem good_x0 : "x0" ∉ hdrK := by decide

theorem rmNext_le (b : Bool) (M : Nat) : ∀ (ks : List Nat) (c : Nat), c ≤ rmNext b M ks c
  | [], c => Nat.le_refl _
  | k :: ks, c => by
    simp only [rmNext]
    split
    · exact Nat.le_trans (by omega) (rmNext_le b M ks (c + 3))
    · exact rmNext_le b M ks c

theorem good_rmOps (f : String) (b : Bool) (M : Nat) : ∀ (ks : List Nat) {c : Nat}, 4 ≤ c →
    (rmOps f b M ks c).all (gdOp id (outK hdrK)) = true
  | [], _, _ => rfl
  | k :: ks, c, hc => by
    simp only [rmOps]
    split
    · simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, gdOp, opReads, opWrites,
        Option.all_some, List.map_cons, List.map_nil, gd_outK]
      exact ⟨⟨⟨good_x0, good_a c⟩, ⟨good_a c, good_v (by omega)⟩, good_v (by omega), good_v (by omega)⟩,
        good_rmOps f b M ks (by omega)⟩
    · exact good_rmOps f b M ks hc

/-- The two blocks after the check are those of `resetMLitG`, and they use no register of the check. -/
theorem resetH_blocks (name : String) (n M : Nat) (q : Int) : ∀ l, l = "uniq" ∨ l = "shared" →
    blockOf (resetMLitH name n M).blocks l = blockOf (resetMLitG name n M q).blocks l ∧
      ∀ b, blockOf (resetMLitG name n M q).blocks l = some b → gdB id (outK hdrK) b = true ∧
        ∀ t ∈ termTargets b.term, t = "uniq" ∨ t = "shared" := by
  have hu := rmNext_le false M (List.range n) 4
  have hs := rmNext_le true M (List.range n) (rmNext false M (List.range n) 4 + 2)
  rintro l (rfl | rfl)
  · simp only [resetMLitH, resetMLitG, blockOf, List.find?, String.reduceBEq, List.tail_cons, Option.some.injEq, true_and]
    rintro b rfl
    refine ⟨?_, fun t ht => by cases ht⟩
    simp only [gdB, List.all_nil, List.all_append, List.all_cons, Bool.and_eq_true, Bool.true_and, Bool.and_true, gdOp,
      opReads, opWrites, Option.all_some, Option.all_none, gd_outK, termReads]
    exact ⟨⟨good_rmOps _ _ _ _ (by omega), good_c hu, ⟨good_x0, good_a _⟩, good_c hu, good_a _⟩, good_x0⟩
  · simp only [resetMLitH, resetMLitG, blockOf, List.find?, String.reduceBEq, List.tail_cons, Option.some.injEq, true_and]
    rintro b rfl
    refine ⟨?_, fun t ht => by cases ht⟩
    simp only [gdB, List.all_nil, List.all_append, List.all_cons, Bool.and_eq_true, Bool.true_and, Bool.and_true, gdOp,
      opReads, opWrites, Option.all_some, List.map_cons, List.map_nil, gd_outK, termReads]
    exact ⟨⟨good_rmOps _ _ _ _ (by omega), ⟨good_x0, good_v (by omega)⟩, good_c (by omega), good_c (by omega),
      good_v (by omega)⟩, good_v (by omega)⟩

/-- **The run on an object** with the count `c` and `s` fields is that of the text without the check, which compares the
    count with `1` if `s = n`, and with `0` if not. -/
theorem resetMLitH_run {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) (name : String) {n : Nat} (M : Nat) (hn : n < 256) {a c s : Nat}
    (ha : a + 8 < 2 ^ 64) (h0 : a ≠ 0) (heven : a % 2 = 0) (m : MemoryState) (hc : ScalarAt m a 4 c)
    (hs : ScalarAt m (a + 6) 1 s) (hc0 : c ≠ 0) (f : Nat) :
    SameRun (runFuncCFG T call (f + 3) (resetMLitH name n M) #[.addr (.val ⟨UInt64.ofNat a⟩)] m)
      (runFuncCFG T call (f + 2) (resetMLitG name n M (if s = n then 1 else 0)) #[.addr (.val ⟨UInt64.ofNat a⟩)] m) := by
  let regs0 : Regs := Regs.set (fun _ => none) "x0" (.addr (.val ⟨UInt64.ofNat a⟩))
  have hx : regs0 "x0" = some (.addr (.val ⟨UInt64.ofNat a⟩)) := Regs.set_same _ _ _
  obtain ⟨regsE, hE, h3, -, hkE⟩ := resetH_entry (T := T) (call := call) regs0 (by omega) hx { m with depth := m.depth + 1 }
  obtain ⟨regsK, hK, h9, hkK⟩ := hdr_chk (call := call) hT8 hT regsE ha h0 ((hkE _ good_x0).trans hx) m hc hs hn
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 by omega)
  have hL := load_depth_i32' hT (a := ⟨UInt64.ofNat a⟩) (m := m) (w := c)
    (by rw [hP]; exact h0) (by rw [hP]; exact hc)
  have hc32 : c < 2 ^ 32 := by have := hc.1; simpa using this
  have he : ¬ a % 2 = 1 := by omega
  simp only [he, ite_false] at h3
  -- the run without the check
  let q : Nat := if s = n then 1 else 0
  have hq : ((if s = n then 1 else 0 : Int)) = (q : Nat) := by simp only [q]; split <;> rfl
  have hq2 : q < 2 ^ 32 := by simp only [q]; split <;> decide
  have hcq : c = q ↔ c = 1 ∧ s = n := by
    simp only [q]; split
    · rename_i h; simp [h]
    · rename_i h; simp [h, hc0]
  rw [hq]
  let regsG : Regs := ((regs0.set "v1" (.int 32 (.val (BitVec.ofNat 32 c)))).set "c2"
    (.int 32 (.val (BitVec.ofNat 32 q)))).set "v3" (.int 1 (.val (if c = 1 ∧ s = n then 1#1 else 0#1)))
  have hG : execOps T call [MOp.load "v1" (MTy.i 32) "x0", MOp.const "c2" (MTy.i 32) (q : Nat),
      MOp.icmp "v3" 0 (MTy.i 32) "v1" "c2"] (regs0, ({ m with depth := m.depth + 1 } : MemoryState)) =
        .ok (regsG, { m with depth := m.depth + 1 }) := by
    have hpr : LLVM.IntPred.fromNat 0 = some LLVM.IntPred.eq := rfl
    have h2 : BitVec.ofInt 32 (q : Nat) = BitVec.ofNat 32 q := BitVec.ofInt_natCast _ _
    simp only [execOps_cons, execOps_nil, execOp, hx, hL, Interp.bind_ok, Interp.pure_eq, Regs.int, regs_set_apply,
      String.reduceEq, ↓reduceIte, ↓reduceDIte, hpr, h2, icmp_eq_val, bvOfNat_iff hc32 hq2, hcq, regsG]
  have hag : ∀ t, t ∉ hdrK → regsK t = regsG t := fun t ht => by
    rw [hkK t fun h => ht (by simp only [hdrK, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; grind), hkE t ht]
    simp only [hdrK, List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
    simp only [regsG, regs_set_apply, ht, ite_false]
  have h01 : ((0#1 : BitVec 1) = 1) = False := by decide
  have h11 : ((1#1 : BitVec 1) = 1) = True := by decide
  have eH : runFuncCFG T call (f + 3) (resetMLitH name n M) #[.addr (.val ⟨UInt64.ofNat a⟩)] m =
      (jmp T call (resetMLitH name n M).blocks (f + 1) (if c = 1 ∧ s = n then "uniq" else "shared") [] regsK
        { m with depth := m.depth + 1 } >>= fun r => .ok (r.2.popFrame m.depth, #[r.1])) := by
    have hbk : blockOf (resetMLitH name n M).blocks "chk" =
        some ⟨"chk", [], (hdrOps n).toArray, MTerm.condBr "k9" "uniq" [] "shared" []⟩ := by
      simp only [resetMLitH, blockOf, List.find?, String.reduceBEq]
    show (runFrom T call (resetMLitH name n M).blocks (f + 2 + 1) _ _ regs0 { m with depth := m.depth + 1 } >>= _) = _
    rw [runFrom_jmp]
    show ((execOps T call [_, _, _, _] _ >>= _) >>= _) = _
    rw [hE]
    simp only [Interp.bind_ok, termExit, h3, h01, ite_false]
    congr 1
    show jmp T call _ (f + 1 + 1) "chk" [] regsE _ = _
    unfold jmp
    rw [hbk]
    simp only [List.mapM_nil, Option.pure_def, bindInto]
    rw [runFrom_jmp, hK]
    simp only [Interp.bind_ok, termExit, h9]
    by_cases h : c = 1 ∧ s = n
    · simp only [h, and_self, ite_true, h11]; rfl
    · simp only [h, ite_false, h01]; rfl
  have eG : runFuncCFG T call (f + 2) (resetMLitG name n M (q : Nat)) #[.addr (.val ⟨UInt64.ofNat a⟩)] m =
      (jmp T call (resetMLitG name n M (q : Nat)).blocks (f + 1) (if c = 1 ∧ s = n then "uniq" else "shared") [] regsG
        { m with depth := m.depth + 1 } >>= fun r => .ok (r.2.popFrame m.depth, #[r.1])) := by
    show (runFrom T call (resetMLitG name n M (q : Nat)).blocks (f + 1 + 1) _ _ regs0 { m with depth := m.depth + 1 } >>= _) = _
    rw [runFrom_jmp]
    show ((execOps T call [_, _, _] _ >>= _) >>= _) = _
    rw [hG]
    simp only [Interp.bind_ok, termExit, regsG, regs_set_apply, ↓reduceIte]
    congr 1
    by_cases h : c = 1 ∧ s = n
    · simp only [h, and_self, ite_true, h11]
    · simp only [h, ite_false, h01]
  rw [eH, eG]
  exact (jmp_out (resetH_blocks name n M _) (f + 1) (by split <;> simp) hag _).bind _

end PureVeir.Proof
