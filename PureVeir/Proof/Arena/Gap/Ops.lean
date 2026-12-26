module

public import PureVeir.Proof.Arena.Gap.Pad
public import PureVeir.Proof.RCPap
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.Pointer.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The code of a constructor and of a partial application with a gap

The texts of `allocObj_spec` (`GenOps.lean`), `ctorOps_spec` (`RCCtor.lean`) and `papOps_spec`
(`RCClo.lean`) for an oracle whose `pg_alloc` allocates in the memory with a gap: the code runs as
`allocCtor`, `allocPap` on that memory.
-/

@[expose] public section

namespace PureVeir.Proof.Arena.Gap

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} [PadC]

theorem allocObj_spec (hcall : ∀ args m, call (sym "pg_alloc") args m = pgAlloc args (pad m))
    {bytes tag other : Nat} (Q : String → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (allocObj bytes tag other)
      (fun n r m => ∀ m₁ P, (pad m).alloc (UInt64.ofNat bytes) none = .ok (m₁, P) →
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
  cases ha : (pad m).alloc (UInt64.ofNat bytes) none with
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
  | ub op => exact absurd ha (alloc_ne_ub (pad m) _ _ op)
  | fail op => exact OkOrFail.fail'

/-- **The constructor code on any memory**: `genLet env (.ctor i args) .obj`, with the fields
    object variables holding the pointers `qs`, runs as `allocCtor m₁ i qs`, the result register
    (a new name) holding the new object. -/
theorem ctorOps_spec (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a (pad m))
    {env : Compiler.Env} {i : CtorInfo} {args : Array (Arg .impure)} {n₀ : Nat} {regs₀ : Regs}
    {m₁ : MemoryState} {qs : List Pointer} (hO : ∀ k (hk : k < args.size), ObjArg env args[k])
    (hsz : args.size = i.size) (hb : ctorBytes i.size i.usize i.ssize < 2 ^ 64)
    (hne : (i.size == 0 && i.usize == 0 && i.ssize == 0) = false) :
    Triple ctx T call (genLet env (.ctor i args) .obj)
      (fun n regs m => n = n₀ ∧ regs = regs₀ ∧ pad m = m₁ ∧ ArgsRegs env n₀ regs₀ args qs)
      (fun r n regs m => n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
        ∃ P, regs r = some (.addr (.val P)) ∧ allocCtor m₁ i qs = .ok (m, P)) := by
  simp only [genLet]
  have hc : (args.size != i.size) = false := by simp [hsz]
  simp only [hc, Bool.false_eq_true, ite_false, hne, coerce]
  refine Triple.bind (Triple.conseq (allocObj_spec hcall
    (fun p n regs m => CtorLoopE i n₀ regs₀ m₁ qs args.size p 0 n regs m ∧ ArgsRegs env n₀ regs₀ args qs))
    ?_ (fun _ _ _ _ h => h)) fun p => ?_
  · rintro n regs m ⟨rfl, rfl, rfl, hA⟩ m₂ P ha
    obtain ⟨hm1, hlt, -, -, h64k⟩ := alloc_ok ha
    have hbn : (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat =
        ctorBytes i.size i.usize i.ssize := UInt64.toNat_ofNat_of_lt' hb
    rw [hbn] at hlt
    have hcb : ctorBytes i.size i.usize i.ssize = 8 + 8 * i.size + 8 * i.usize + i.ssize := rfl
    have hlive : LiveHolds m₂ P.address.toNat (ctorBytes i.size i.usize i.ssize) := by
      refine ⟨⟨P.address, (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat, true, none⟩,
        by rw [hm1]; exact Array.mem_push_self, rfl, Nat.le_refl _, ?_, ?_⟩
      · simp only [hbn]; omega
      · simp only [hbn]; omega
    have hP : P = ptrAt P.address.toNat := by show P = ⟨UInt64.ofNat P.address.toNat⟩; simp
    obtain ⟨m₃, hm₃⟩ := llvmStore_i64_ok (hlive.sub (Nat.le_refl _) (by omega)) (by omega)
      (BitVec.ofInt 64 (headerWord i.cidx i.size))
    rw [← hP] at hm₃
    rw [hm₃]
    have ho3 := (MemoryState.llvmStore_objects hm₃).1
    refine OkOrFail.ok ⟨⟨(P, m₃, m₂), ha, hm₃, by omega,
      oldName_new digitFree_o |>.mono (by omega), ?_, ?_,
      (hlive.congr ho3).sub (Nat.le_refl _) (by dsimp only; unfold ctorObjOff; omega),
      by dsimp only; omega, by simp; rfl⟩, hA⟩
    · have hne' : nm "o" (n + 1) ≠ nm "c" (n + 2) := fun he => by
        have := fresh_ne digitFree_o digitFree_c he; omega
      rw [Regs.set_other _ _ hne', Regs.set_same]
    · exact ((AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans
        (AgreeBelow.set digitFree_o (by omega) _)).trans (AgreeBelow.set digitFree_c (by omega) _)
  · refine Triple.bind (Triple.forRange (fun k n regs m => CtorLoopE i n₀ regs₀ m₁ qs args.size p k n regs m ∧
      ArgsRegs env n₀ regs₀ args qs) args.size _ fun k hk => ?_) fun _ => ?_
    · refine Triple.conseq (Triple.exists (ι := Pointer × MemoryState × MemoryState)
        (P := fun X n regs m => (m₁.alloc (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)) none =
            .ok (X.2.2, X.1) ∧ X.2.2.llvmStore X.1 (cInt 64 (headerWord i.cidx i.size)) = .ok X.2.1) ∧
          (FieldInvE n₀ regs₀ X.2.1 p X.1 qs args.size k n regs m ∧ ArgsRegs env n₀ regs₀ args qs))
        (Q := fun X r n regs m => (m₁.alloc (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)) none =
            .ok (X.2.2, X.1) ∧ X.2.2.llvmStore X.1 (cInt 64 (headerWord i.cidx i.size)) = .ok X.2.1) ∧
          (r = .yield PUnit.unit ∧ FieldInvE n₀ regs₀ X.2.1 p X.1 qs args.size (k + 1) n regs m ∧
            ArgsRegs env n₀ regs₀ args qs))
        fun X => Triple.conseq (Triple.frame _ (fieldBodyE_spec (ctx := ctx) (T := T) (call := call)
            (mh := X.2.1) (p := p) (P := X.1) k hk.upper (hO k hk.upper)))
          (fun n r m h => ⟨h.2, h.1⟩) (fun _ _ _ _ h => ⟨h.2, h.1⟩)) ?_ ?_
      · rintro n r m ⟨⟨X, h1, h2, h3⟩, hA⟩
        exact ⟨X, ⟨h1, h2⟩, h3, hA⟩
      · rintro a n r m ⟨X, ⟨h1, h2⟩, rfl, h3, hA⟩
        exact ⟨rfl, ⟨X, h1, h2, h3⟩, hA⟩
    · refine Triple.conseq (Triple.pure p _) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨⟨⟨P, mh, m₂⟩, ha, hh, hn0, hp, hpP, hag0, -, -, hsw⟩, hA⟩
      refine ⟨hn0, hp, hag0, P, hpP, ?_⟩
      have htake : qs.take args.size = qs := List.take_of_length_le (by rw [hA.1]; exact Nat.le_refl _)
      rw [htake] at hsw
      simp only [allocCtor, ha, Interp.bind_ok]
      simp only [cInt, bitVec_ofInt_natCast] at hh
      rw [hh]; simp only [Interp.bind_ok, hsw]; rfl

/-- **The code of `pap` on any memory**: `genLet env (.pap f args) .obj`, for a declaration `f`
    with more parameters than `args`, the arguments object variables holding the pointers `qs`,
    runs as `allocPap m₁ (sym s) |ps| qs` with `s` the closure symbol of `f`, the result register
    (a new name) holding the new object (the closure analogue of `ctorOps_spec`). -/
theorem papOps_spec (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a (pad m))
    {Pg : IProg} (hprog : ctx.prog = Pg) {env : Compiler.Env} {f : Name} {fd : Decl .impure}
    {ps : List RTy} {rt : RTy} (hsig : SigT Pg f fd ps rt) {args : Array (Arg .impure)}
    {n₀ : Nat} {regs₀ : Regs} {m₁ : MemoryState} {qs : List Pointer}
    (hO : ∀ k (hk : k < args.size), ObjArg env args[k]) (hlt : args.size < ps.length)
    (hnf : args.size < 65536) :
    Triple ctx T call (genLet env (.pap f args) .obj)
      (fun n regs m => n = n₀ ∧ regs = regs₀ ∧ pad m = m₁ ∧ ArgsRegs env n₀ regs₀ args qs)
      (fun r n regs m => n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
        ∃ P, regs r = some (.addr (.val P)) ∧
          allocPap m₁ (sym (mangle (nameStr f) ++ "._clo")) ps.length qs = .ok (m, P)) := by
  simp only [genLet]
  refine Triple.bind_det (sigOf_runT hprog hsig) ?_
  dsimp only
  split
  · rename_i hge; exact absurd hge (by simp; omega)
  have hadd : ∀ (g : Name) (Q : Unit → Nat → Regs → MemoryState → Prop),
      Triple ctx T call (addRef g) (Q ()) Q := fun g Q => by unfold addRef; exact Triple.modifyMod _ Q
  have haddc : ∀ (g : Name) (Q : Unit → Nat → Regs → MemoryState → Prop),
      Triple ctx T call (addClo g) (Q ()) Q := fun g Q => by unfold addClo; exact Triple.modifyMod _ Q
  refine Triple.bind (hadd f (fun _ => _)) fun _ => Triple.bind (haddc f (fun _ => _)) fun _ => ?_
  let s := mangle (nameStr f) ++ "._clo"
  -- the state after the allocation and the persistent header
  let A : String → Nat → Regs → MemoryState → Prop := fun p n regs m =>
    ∃ (P : Pointer) (m₂ : MemoryState), m₁.alloc (UInt64.ofNat (cloObjOff args.size)) none = .ok (m₂, P) ∧
      m₂.llvmStore P (.int 64 (.val (BitVec.ofNat 64 (headerWord cloTag 0)))) = .ok m ∧
      regs p = some (.addr (.val P)) ∧ OldName n p ∧ n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧
      LiveHolds m P.address.toNat (cloObjOff args.size) ∧ 0 < P.address.toNat ∧
      ArgsRegs env n₀ regs₀ args qs
  refine Triple.bind (Triple.conseq (allocObj_spec hcall A) ?_ (fun _ _ _ _ h => h)) fun p => ?_
  · rintro n regs m ⟨rfl, rfl, rfl, hA⟩ m₂ P ha
    obtain ⟨hm1, hlt64, -, -, h64k⟩ := alloc_ok ha
    have hbn : (UInt64.ofNat (cloObjOff args.size)).toNat = cloObjOff args.size :=
      UInt64.toNat_ofNat_of_lt' (by unfold cloObjOff; simp only [UInt64.size]; omega)
    rw [hbn] at hlt64
    have hlive : LiveHolds m₂ P.address.toNat (cloObjOff args.size) := by
      refine ⟨⟨P.address, (UInt64.ofNat (cloObjOff args.size)).toNat, true, none⟩,
        by rw [hm1]; exact Array.mem_push_self, rfl, Nat.le_refl _, ?_, ?_⟩
      · simp only [hbn]; unfold cloObjOff at *; omega
      · simp only [hbn]; unfold cloObjOff at *; omega
    have hP : P = ptrAt P.address.toNat := by show P = ⟨UInt64.ofNat P.address.toNat⟩; simp
    obtain ⟨m₃, hm₃⟩ := llvmStore_i64_ok (hlive.sub (Nat.le_refl _) (by unfold cloObjOff; omega))
      (by omega) (BitVec.ofInt 64 (headerWord cloTag 0))
    rw [← hP] at hm₃
    simp only [cInt]
    rw [hm₃]
    have ho3 := (MemoryState.llvmStore_objects hm₃).1
    refine OkOrFail.ok ⟨P, m₂, ha, by simpa [bitVec_ofInt_natCast] using hm₃, ?_,
      oldName_new digitFree_o |>.mono (by omega), by omega, ?_, hlive.congr ho3, by omega, hA⟩
    · have hne' : nm "o" (n + 1) ≠ nm "c" (n + 2) := fun he => by
        have := fresh_ne digitFree_o digitFree_c he; omega
      rw [Regs.set_other _ _ hne', Regs.set_same]
    · exact ((AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans
        (AgreeBelow.set digitFree_o (by omega) _)).trans (AgreeBelow.set digitFree_c (by omega) _)
  -- the loop invariant: the header steps done, `k` arguments stored
  let I : Nat → Nat → Regs → MemoryState → Prop := fun k n regs m =>
    ∃ X : Pointer × MemoryState, PapHeadE m₁ s ps.length args.size X.1 X.2 ∧
      CloInvE n₀ regs₀ X.2 p X.1 qs args.size k n regs m ∧ ArgsRegs env n₀ regs₀ args qs
  have key : Triple ctx T call (papHead p s ps.length args.size >>= fun _ =>
      (forIn' [:args.size] PUnit.unit (fun k h _ => do
        let a ← argAs env args[k] .obj
        storeAt a .ptr p (cloObjOff k)
        pure (ForInStep.yield PUnit.unit)) >>= fun _ => coerce p .obj .obj))
      (A p)
      (fun r n regs m => n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
        ∃ P, regs r = some (.addr (.val P)) ∧ allocPap m₁ (sym s) ps.length qs = .ok (m, P)) := by
    refine Triple.bind (Triple.of_run (papHead_run p s ps.length args.size) (A p) (fun _ => I 0) ?_)
      fun _ => ?_
    · rintro n regs m ⟨P, m₂, ha, hh, hpP, hold, hn0, hag0, hlive, hpos, hA⟩
      have hlt64 := hlive.lt
      cases hfp : m.pointerToGlobal (sym s) with
      | none =>
        refine .inl ⟨none, ?_⟩
        simp [papHeadOps, execOps_cons, execOp, hfp]
      | some fp =>
        rw [papHead_exec hpP hold hfp]
        have h8 : P.address.toNat + 8 < 2 ^ 64 := by unfold cloObjOff at hlt64; omega
        have h16 : P.address.toNat + 16 < 2 ^ 64 := by unfold cloObjOff at hlt64; omega
        have h18 : P.address.toNat + 18 < 2 ^ 64 := by unfold cloObjOff at hlt64; omega
        rw [gepPtr_eq h8, gepPtr_eq h16, gepPtr_eq h18]
        obtain ⟨m₃, hm₃⟩ := llvmStore_ptr_ok (hlive.sub (a' := P.address.toNat + 8) (n' := 8)
          (by omega) (by unfold cloObjOff; omega)) (by omega) fp
        rw [hm₃]
        have ho3 := (MemoryState.llvmStore_objects hm₃).1
        obtain ⟨m₄, hm₄⟩ := llvmStore_i16_ok ((hlive.congr ho3).sub (a' := P.address.toNat + 16) (n' := 2)
          (by omega) (by unfold cloObjOff; omega)) (by omega) (BitVec.ofInt 16 ps.length)
        simp only [cInt, Interp.bind_ok]
        rw [hm₄]
        have ho4 := (MemoryState.llvmStore_objects hm₄).1
        obtain ⟨m₅, hm₅⟩ := llvmStore_i16_ok (((hlive.congr ho3).congr ho4).sub
          (a' := P.address.toNat + 18) (n' := 2) (by omega) (by unfold cloObjOff; omega)) (by omega)
          (BitVec.ofInt 16 args.size)
        simp only [Interp.bind_ok]
        rw [hm₅]
        have ho5 := (MemoryState.llvmStore_objects hm₅).1
        refine OkOrFail.ok ⟨(P, m₅), ⟨m₂, m, fp, m₃, m₄, ha, hh, hfp, hm₃,
          by simpa [bitVec_ofInt_natCast, cloArityOff] using hm₄,
          by simpa [bitVec_ofInt_natCast, cloNumFixedOff] using hm₅⟩,
          ⟨by omega, hold.mono (by omega), ?_, ?_, ((hlive.congr ho3).congr ho4).congr ho5, hpos, rfl⟩, hA⟩
        · simp only [papRegs]
          rw [Regs.set_other _ _ (hold.ne digitFree_a (by omega)), Regs.set_other _ _ (hold.ne digitFree_c (by omega)),
            Regs.set_other _ _ (hold.ne digitFree_a (by omega)), Regs.set_other _ _ (hold.ne digitFree_c (by omega)),
            Regs.set_other _ _ (hold.ne digitFree_a (by omega)), Regs.set_other _ _ (hold.ne digitFree_f' (by omega))]
          exact hpP
        · simp only [papRegs]
          exact (((((hag0.trans (AgreeBelow.set digitFree_f' (by omega) _)).trans
            (AgreeBelow.set digitFree_a (by omega) _)).trans (AgreeBelow.set digitFree_c (by omega) _)).trans
            (AgreeBelow.set digitFree_a (by omega) _)).trans (AgreeBelow.set digitFree_c (by omega) _)).trans
            (AgreeBelow.set digitFree_a (by omega) _)
    refine Triple.bind (Triple.forRange I args.size _ fun k hk => ?_) fun _ => ?_
    · refine Triple.conseq (Triple.exists (ι := Pointer × MemoryState)
        (P := fun X n regs m => PapHeadE m₁ s ps.length args.size X.1 X.2 ∧
          (CloInvE n₀ regs₀ X.2 p X.1 qs args.size k n regs m ∧ ArgsRegs env n₀ regs₀ args qs))
        (Q := fun X r n regs m => PapHeadE m₁ s ps.length args.size X.1 X.2 ∧
          (r = .yield PUnit.unit ∧ CloInvE n₀ regs₀ X.2 p X.1 qs args.size (k + 1) n regs m ∧
            ArgsRegs env n₀ regs₀ args qs))
        fun X => Triple.conseq (Triple.frame _ (cloBodyE_spec (ctx := ctx) (T := T) (call := call)
            (mh := X.2) (p := p) (P := X.1) k hk.upper (hO k hk.upper)))
          (fun n r m h => ⟨h.2, h.1⟩) (fun _ _ _ _ h => ⟨h.2, h.1⟩)) ?_ ?_
      · rintro n r m ⟨X, h1, h2, h3⟩
        exact ⟨X, h1, h2, h3⟩
      · rintro a n r m ⟨X, h1, rfl, h2, h3⟩
        exact ⟨rfl, X, h1, h2, h3⟩
    · simp only [coerce]
      refine Triple.conseq (Triple.pure p _) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨⟨P, mh⟩, ⟨m₂, m₃, fp, m₄, m₅, ha, hh, hfp, h3, h4, h5⟩,
        ⟨hn0, hp, hpP, hag0, -, -, hsw⟩, hA⟩
      refine ⟨hn0, hp, hag0, P, hpP, ?_⟩
      have htake : qs.take args.size = qs := List.take_of_length_le (Nat.le_of_eq hA.1)
      rw [htake] at hsw
      have hql : qs.length = args.size := hA.1
      simp only [allocPap, hql, ha, Interp.bind_ok, hh, hfp, h3, h4, h5, hsw]
      rfl
  exact key

end PureVeir.Proof.Arena.Gap
