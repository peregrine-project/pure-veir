module

public import PureVeir.Proof.VarState
import all Veir.Interpreter.Memory
import all Veir.Data.Pointer.Basic

/-!
# Specifications of the emitter's primitive generators

Weakest-precondition form: for a postcondition `Q`, the precondition under which the generator
establishes `Q`. Names: `fresh p` at counter `n` is `p ++ toString n`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- The name `p ++ toString n`. -/
abbrev nm (p : String) (n : Nat) : String := p ++ toString n

theorem digitFree_c : DigitFree "c" := by simp [DigitFree]
theorem digitFree_v : DigitFree "v" := by simp [DigitFree]
theorem digitFree_a : DigitFree "a" := by simp [DigitFree]
theorem digitFree_o : DigitFree "o" := by simp [DigitFree]
theorem digitFree_f : DigitFree "f" := by simp [DigitFree]
theorem digitFree_x : DigitFree "x" := by simp [DigitFree]

/-- The integer constant `v` of width `w`. -/
abbrev cInt (w : Nat) (v : Int) : RuntimeValue := .int w (.val (BitVec.ofInt w v))

theorem constI_spec (w : Nat) (v : Int) (Q : String → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (constI w v)
      (fun n r m => Q (nm "c" n) (n + 1) (r.set (nm "c" n) (cInt w v)) m) Q := by
  unfold constI
  refine Triple.conseq (Triple.bind (Triple.fresh _) fun c =>
    Triple.bind (Triple.emit _ _) fun _ => Triple.pure c Q) ?_ (fun _ _ _ _ h => h)
  intro n r m h
  exact OkOrFail.ok h

theorem ptrFromInt_ofInt (m : MemoryState) {a : Nat} (ha : a < 2 ^ 64) :
    m.ptrFromInt (.val (BitVec.ofInt 64 (a : Int))) = .val (ptrAt a) := by
  simp only [MemoryState.ptrFromInt, MemoryState.decode, ptrAt]
  congr 2

/-- `lean_box k`. -/
theorem boxConst_spec {k : Nat} (hk : boxWord k < 2 ^ 64)
    (Q : String → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (boxConst k)
      (fun n r m => Q (nm "v" (n + 1)) (n + 2)
        ((r.set (nm "c" n) (cInt 64 (boxWord k))).set (nm "v" (n + 1))
          (.addr (.val (ptrAt (boxWord k))))) m) Q := by
  unfold boxConst
  refine Triple.conseq (Triple.bind (constI_spec _ _ _) fun c =>
    Triple.bind (Triple.fresh _) fun r => Triple.bind (Triple.emit _ _) fun _ =>
      Triple.pure r Q) ?_ (fun _ _ _ _ h => h)
  intro n r m h
  simp only [execOp, Regs.set_same, castSem, dite_true]
  rw [ptrFromInt_ofInt m hk]
  exact OkOrFail.ok h

/-- The pointer of `getelementptr i8 p[off]`. -/
def gepPtr (p : Pointer) (off : Int) : Pointer := ⟨UInt64.ofInt ((p.address.toNat : Int) + off)⟩

theorem gepPtr_eq {p : Pointer} {off : Nat} (h : p.address.toNat + off < 2 ^ 64) :
    gepPtr p off = ptrAt (p.address.toNat + off) := by
  simp only [gepPtr, ptrAt]
  congr 1
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat_of_lt' h]
  simp only [UInt64.ofInt, UInt64.toNat_ofNat']
  omega


theorem OkOrFail.fail' {γ : Type} {op : Option OperationPtr} {Q : γ → Prop} :
    OkOrFail (Interp.fail op : Interp γ) Q := .inl ⟨op, rfl⟩

theorem gepSem_val (p : Pointer) (off : Int) : gepSem (.val p) off = .val (gepPtr p off) := rfl

/-- `p + off` for `off ≠ 0`: a `getelementptr`. -/
theorem at_spec {p : String} {off : Nat} (hoff : off ≠ 0)
    (Q : String → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (at_ p off)
      (fun n r m => ∀ P, r p = some (.addr P) →
        Q (nm "a" n) (n + 1) (r.set (nm "a" n) (.addr (gepSem P off))) m) Q := by
  unfold at_
  have : (off == 0) = false := by simpa using hoff
  simp only [this, Bool.false_eq_true, ite_false]
  refine Triple.conseq (Triple.bind (Triple.fresh _) fun c =>
    Triple.bind (Triple.emit _ _) fun _ => Triple.pure c Q) ?_ (fun _ _ _ _ h => h)
  intro n r m h
  simp only [execOp]
  split
  · rename_i P hP
    exact OkOrFail.ok (h P hP)
  · exact OkOrFail.fail'

/-- A load at `p + off`. -/
theorem loadAt_spec {ty : MTy} {p : String} {off : Nat} (hoff : off ≠ 0)
    (Q : String → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (loadAt ty p off)
      (fun n r m => ∃ P, r p = some (.addr (.val P)) ∧
        OkOrFail (m.llvmLoad (gepPtr P off) (T ty)) fun rv =>
          Q (nm "v" (n + 1)) (n + 2)
            ((r.set (nm "a" n) (.addr (.val (gepPtr P off)))).set (nm "v" (n + 1)) rv) m) Q := by
  unfold loadAt
  refine Triple.conseq (Triple.bind (at_spec hoff _) fun q =>
    Triple.bind (Triple.fresh _) fun r => Triple.bind (Triple.emit _ _) fun _ =>
      Triple.pure r Q) ?_ (fun _ _ _ _ h => h)
  rintro n r m ⟨P, hP, hl⟩ P' hP'
  rw [hP] at hP'; cases hP'
  simp only [execOp, Regs.set_same, gepSem_val]
  exact hl.bind fun rv hrv => by
    simp only [Interp.pure_eq]; exact OkOrFail.ok hrv

/-- A store of the value `v` at `p + off`. -/
theorem storeAt_spec {v : String} {ty : MTy} {p : String} {off : Nat} (hoff : off ≠ 0)
    (Q : Unit → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (storeAt v ty p off)
      (fun n r m => ∃ P, r p = some (.addr (.val P)) ∧ ∃ val,
        (r.set (nm "a" n) (.addr (.val (gepPtr P off)))) v = some val ∧
        OkOrFail (m.llvmStore (gepPtr P off) val) fun m' =>
          Q () (n + 1) (r.set (nm "a" n) (.addr (.val (gepPtr P off)))) m') Q := by
  unfold storeAt
  refine Triple.conseq (Triple.bind (at_spec hoff _) fun q => Triple.emit _ Q) ?_
    (fun _ _ _ _ h => h)
  rintro n r m ⟨P, hP, val, hv, hs⟩ P' hP'
  rw [hP] at hP'; cases hP'
  simp only [execOp, Regs.set_same, gepSem_val, hv]
  exact hs.bind fun m' hm' => by simp only [Interp.pure_eq]; exact OkOrFail.ok hm'

theorem bitVec_ofInt_natCast (w n : Nat) : BitVec.ofInt w (n : Int) = BitVec.ofNat w n := by
  simp

theorem alloc_ne_ub (m : MemoryState) (n : UInt64) (fr : Option Nat) (op : Option OperationPtr) :
    m.alloc n fr ≠ .ub op := by
  unfold MemoryState.alloc
  dsimp only
  split <;> intro h <;> cases h

theorem execOp_call1 {regs : Regs} {m : MemoryState} {r a f : String} {ty rty : MTy}
    {v : RuntimeValue} (hv : regs a = some v) :
    execOp T call (.call r rty f [(a, ty)]) (regs, m) = (do
      let (m', rs) ← call (sym f) #[v] m
      match rs.toList with
      | [rv] => return (regs.set r rv, m')
      | _ => .fail none) := by
  simp [execOp, hv]; rfl

/-- `pg_alloc(bytes)` and the header store. `hcall`: the oracle runs `pgAlloc` at
    `pg_alloc` (`RuntimeLink.interpretSym_pg_alloc`). -/
theorem allocObj_spec (hcall : ∀ args m, call (sym "pg_alloc") args m = pgAlloc args m)
    {bytes tag other : Nat} (Q : String → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (allocObj bytes tag other)
      (fun n r m => ∀ m₁ P, m.alloc (UInt64.ofNat bytes) none = .ok (m₁, P) →
        OkOrFail (m₁.llvmStore P (cInt 64 (headerWord tag other))) fun m₂ =>
          Q (nm "o" (n + 1)) (n + 3)
            (((r.set (nm "c" n) (cInt 64 bytes)).set (nm "o" (n + 1)) (.addr (.val P))).set
              (nm "c" (n + 2)) (cInt 64 (headerWord tag other))) m₂) Q := by
  unfold allocObj
  refine Triple.conseq (Triple.bind (constI_spec _ _ _) fun c =>
    Triple.bind (Triple.fresh _) fun p => Triple.bind (Triple.emit _ _) fun _ =>
    Triple.bind (constI_spec _ _ _) fun h => Triple.bind (Triple.emit _ _) fun _ =>
      Triple.pure p Q) ?_ (fun _ _ _ _ h => h)
  intro n r m h
  rw [execOp_call1 (Regs.set_same _ _ _), hcall]
  simp only [cInt, bitVec_ofInt_natCast, pgAlloc_eq]
  cases ha : m.alloc (UInt64.ofNat bytes) none with
  | ok res =>
    obtain ⟨m₁, P⟩ := res
    simp only [Interp.bind_ok, Interp.pure_eq]
    apply OkOrFail.ok
    have hne : nm "o" (n + 1) ≠ nm "c" (n + 1 + 1) := fun he => by
      have := fresh_ne digitFree_o digitFree_c he; omega
    simp only [execOp, Regs.set_other _ _ hne, Regs.set_same]
    have h1 := h m₁ P ha
    simp only [cInt, bitVec_ofInt_natCast] at h1
    exact h1.bind fun m₂ hm₂ => by simp only [Interp.pure_eq]; exact OkOrFail.ok hm₂
  | ub op => exact absurd ha (alloc_ne_ub m _ _ op)
  | fail op => exact OkOrFail.fail'

/-! ## Allocation as a clause -/

/-- **The specification of an allocator for the code-level simulation**: a request of `n` bytes
    (`n < 2 ^ 64`) fails, or returns a pointer `p` to a new heap object of `n` bytes placed as
    `AllocAt` states (appended to the memory, aligned, above the arena, disjoint from the live
    objects); the
    address is the allocator's choice. -/
def AllocSpecN (A : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)) :
    Prop :=
  ∀ (n : Nat) (m : MemoryState), n < 2 ^ 64 →
    OkOrFail (A #[.int 64 (.val (BitVec.ofNat 64 n))] m) fun r =>
      ∃ m₁ P, r = (m₁, #[.addr (.val P)]) ∧ AllocAt m (UInt64.ofNat n).toNat m₁ P

/-- **VeIR's allocation (the bump heap) meets the specification**. -/
theorem pgAlloc_specN : AllocSpecN pgAlloc := by
  intro n m _
  rw [pgAlloc_eq]
  cases ha : m.alloc (UInt64.ofNat n) none with
  | ok res =>
    obtain ⟨m₁, P⟩ := res
    simp only [Interp.bind_ok, Interp.pure_eq]
    exact OkOrFail.ok ⟨m₁, P, rfl, allocAt_of_alloc ha⟩
  | ub op => exact absurd ha (alloc_ne_ub m _ _ op)
  | fail op => exact OkOrFail.fail'

/-- An oracle that runs VeIR's allocation at `pg_alloc` meets the specification there. -/
theorem allocSpecN_of_eq (hcall : ∀ args m, call (sym "pg_alloc") args m = pgAlloc args m) :
    AllocSpecN (call (sym "pg_alloc")) := by
  intro n m hn
  rw [hcall]
  exact pgAlloc_specN n m hn

/-- `allocObj_spec` for every allocator meeting `AllocSpecN`: the precondition holds for every
    new object that the allocator may return. -/
theorem allocObj_specN (hA : AllocSpecN (call (sym "pg_alloc")))
    {bytes tag other : Nat} (hb : bytes < 2 ^ 64) (Q : String → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (allocObj bytes tag other)
      (fun n r m => ∀ m₁ P, AllocAt m (UInt64.ofNat bytes).toNat m₁ P →
        OkOrFail (m₁.llvmStore P (cInt 64 (headerWord tag other))) fun m₂ =>
          Q (nm "o" (n + 1)) (n + 3)
            (((r.set (nm "c" n) (cInt 64 bytes)).set (nm "o" (n + 1)) (.addr (.val P))).set
              (nm "c" (n + 2)) (cInt 64 (headerWord tag other))) m₂) Q := by
  unfold allocObj
  refine Triple.conseq (Triple.bind (constI_spec _ _ _) fun c =>
    Triple.bind (Triple.fresh _) fun p => Triple.bind (Triple.emit _ _) fun _ =>
    Triple.bind (constI_spec _ _ _) fun h => Triple.bind (Triple.emit _ _) fun _ =>
      Triple.pure p Q) ?_ (fun _ _ _ _ h => h)
  intro n r m h
  rw [execOp_call1 (Regs.set_same _ _ _)]
  simp only [cInt, bitVec_ofInt_natCast]
  rcases hA bytes m hb with ⟨op, hf⟩ | ⟨res, hres, m₁, P, rfl, hat⟩
  · rw [hf]; exact OkOrFail.fail'
  · rw [hres]
    simp only [Interp.bind_ok, Interp.pure_eq]
    apply OkOrFail.ok
    have hne : nm "o" (n + 1) ≠ nm "c" (n + 1 + 1) := fun he => by
      have := fresh_ne digitFree_o digitFree_c he; omega
    simp only [execOp, Regs.set_other _ _ hne, Regs.set_same]
    have h1 := h m₁ P hat
    simp only [cInt, bitVec_ofInt_natCast] at h1
    exact h1.bind fun m₂ hm₂ => by simp only [Interp.pure_eq]; exact OkOrFail.ok hm₂

end PureVeir.Proof
