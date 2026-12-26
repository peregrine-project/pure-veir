module

public import PureVeir.Proof.InlineDec.DecLit
public import PureVeir.Proof.SimLinkBlocks
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic

/-!
# The inline fast path of `pg_dec` run in the split function

The blocks that `splitDec` makes at a call `r = pg_dec(p)` with prefix `n` (`decTest`, `decObjB`,
`decDecrB`, `decLowB`, `decSlowB`), run from the box test with the blocks found by label
(`DecBlocks`): on a box (`inl_box`), on an even address by the outcome of the load of the count
(`inl_fail`, `inl_ub`, `inl_poison`, `inl_zero`, `inl_one`, `inl_decr`, `inl_other`). In each case
the run reaches the block `n ++ "done"` with registers that differ from the entry's only at fresh
names (`RegsAg`), or stops with the load's or the store's outcome.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- The blocks of the inline path with prefix `n` at the call `r = pg_dec(p)`, found by label in
    `bs`; `D` is the block `n ++ "done"` (no arguments). -/
structure DecBlocks (bs : List MBlock) (n r p : String) (D : MBlock) : Prop where
  obj : blockOf bs (n ++ "obj") = some (decObjB n p)
  decr : blockOf bs (n ++ "decr") = some (decDecrB n p)
  low : blockOf bs (n ++ "low") = some (decLowB n)
  slow : blockOf bs (n ++ "slow") = some (decSlowB n r p)
  done : blockOf bs (n ++ "done") = some D
  dargs : D.args = []

theorem RegsAg.refl (X : String → Prop) (r : Regs) : RegsAg X r r := fun _ _ => rfl

theorem RegsAg.trans {X : String → Prop} {a b c : Regs} (h1 : RegsAg X a b) (h2 : RegsAg X b c) :
    RegsAg X a c := fun s hs => (h1 s hs).trans (h2 s hs)

/-- The condition of the fresh names: every name `n ++ t` is in `X`, `p` is not. -/
structure FreshCtx (X : String → Prop) (n p : String) : Prop where
  fresh : ∀ t, X (n ++ t)
  arg : ¬ X p

theorem FreshCtx.ne {X : String → Prop} {n p : String} (h : FreshCtx X n p) (t : String) :
    p ≠ n ++ t := fun he => h.arg (he ▸ h.fresh t)

theorem str_ne {n : String} {t₁ t₂ : String} (h : t₁ ≠ t₂) : n ++ t₁ ≠ n ++ t₂ :=
  fun he => h ((String.append_right_inj _).mp he)

/-- The registers after the box test. -/
def testRegs (ri : Regs) (n : String) (a : Pointer) (b : Bool) : Regs :=
  (((ri.set (n ++ "i") (.int 64 (.val a.address.toBitVec))).set (n ++ "c1")
    (.int 64 (.val (BitVec.ofInt 64 1)))).set (n ++ "lo")
    (.int 64 (.val (a.address.toBitVec &&& BitVec.ofInt 64 1)))).set (n ++ "s") (.int 1 (.val (BitVec.ofBool b)))

theorem testRegs_ag {X : String → Prop} {ri : Regs} {n p : String} (hx : FreshCtx X n p)
    (a : Pointer) (b : Bool) : RegsAg X (testRegs ri n a b) ri :=
  (((RegsAg.refl X ri).set_left (hx.fresh _) _).set_left (hx.fresh _) _ |>.set_left (hx.fresh _) _)
    |>.set_left (hx.fresh _) _

theorem execOps_test {X : String → Prop} {ri : Regs} {n p : String} (hx : FreshCtx X n p)
    {a : Pointer} (hp : ri p = some (.addr (.val a))) (m : MemoryState) :
    execOps T call (decTest n p) (ri, m) =
      .ok (testRegs ri n a (a.address.toBitVec &&& 1#64 == 1#64), m) := by
  have h1 : n ++ "c1" ≠ n ++ "i" := str_ne (by decide)
  have h2 : n ++ "lo" ≠ n ++ "i" := str_ne (by decide)
  have h3 : n ++ "lo" ≠ n ++ "c1" := str_ne (by decide)
  have h4 : n ++ "i" ≠ n ++ "c1" := str_ne (by decide)
  simp [decTest, execOps, execOp, regs_set_apply, castSem, binopSem, Regs.int, LLVM.IntPred.fromNat,
    LLVM.Int.and, LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, hp, testRegs, h1, h2, h3, h4,
    LLVM.Ptr.toInt_val]

/-- The box test, then the jump of its `condBr`. -/
theorem inl_test {X : String → Prop} {bs : List MBlock} {n r p : String} {D : MBlock}
    (hb : DecBlocks bs n r p D) (hx : FreshCtx X n p) {ri : Regs} {a : Pointer}
    (hp : ri p = some (.addr (.val a))) (m : MemoryState) (F : Nat) :
    runFrom T call bs (F + 1) (decTest n p)
        (.condBr (n ++ "s") (n ++ "done") [] (n ++ "obj") []) ri m =
      if a.address.toNat % 2 = 1 then
        runFrom T call bs F D.ops.toList D.term (testRegs ri n a true) m
      else runFrom T call bs F (decObjB n p).ops.toList (decObjB n p).term (testRegs ri n a false) m := by
  rw [runFrom_succ, execOps_test hx hp, Interp.bind_ok]
  have hs : (testRegs ri n a (a.address.toBitVec &&& 1#64 == 1#64)) (n ++ "s") =
      some (.int 1 (.val (BitVec.ofBool (a.address.toBitVec &&& 1#64 == 1#64)))) := by
    simp [testRegs]
  simp only [termExit, hs, Interp.bind_ok]
  rw [lowbit_and]
  by_cases ha : a.address.toNat % 2 = 1
  · have ha' : a.address.toBitVec.toNat % 2 = 1 := by simpa using ha
    simp [ha, ha', hb.done, hb.dargs, bindInto]
  · have ha' : ¬ a.address.toBitVec.toNat % 2 = 1 := by simpa using ha
    simp [ha, ha', hb.obj, decObjB, mkBlock, bindInto]

/-- The registers after the load of the count and the comparison `1 < m_rc`. -/
def objRegs (ri : Regs) (n : String) (v : RuntimeValue) (g : LLVM.Int 1) : Regs :=
  ((ri.set (n ++ "rc") v).set (n ++ "o32") (.int 32 (.val (BitVec.ofInt 32 1)))).set (n ++ "gt")
    (.int 1 g)

theorem objRegs_ag {X : String → Prop} {ri : Regs} {n p : String} (hx : FreshCtx X n p)
    (v : RuntimeValue) (g : LLVM.Int 1) : RegsAg X (objRegs ri n v g) ri :=
  (((RegsAg.refl X ri).set_left (hx.fresh _) _).set_left (hx.fresh _) _).set_left (hx.fresh _) _

/-- The block `obj` when the load of the count does not succeed. -/
theorem inl_obj_bad {bs : List MBlock} {n p : String} {R : Regs} {a : Pointer}
    (hp : R p = some (.addr (.val a))) (m : MemoryState) (F : Nat) {x : Interp RuntimeValue}
    (hL : m.llvmLoad a (T (.i 32)) = x) (hx : ∀ v, x ≠ .ok v) :
    RefR Eq (runFrom T call bs (F + 1) (decObjB n p).ops.toList (decObjB n p).term R m)
      (x >>= fun _ => (Interp.fail none : Interp (RuntimeValue × MemoryState))) := by
  rw [runFrom_succ]
  simp only [decObjB, mkBlock, List.toList_toArray, execOps_cons, execOp, hp, hL]
  cases x with
  | ok v => exact absurd rfl (hx v)
  | ub o => exact rfl
  | fail o => exact trivial

/-- The block `obj` when the count is poison. -/
theorem inl_obj_poison {bs : List MBlock} {n p : String} {R : Regs} {a : Pointer}
    (hp : R p = some (.addr (.val a))) (m : MemoryState) (F : Nat)
    (hL : m.llvmLoad a (T (.i 32)) = .ok (.int 32 .poison)) :
    runFrom T call bs (F + 1) (decObjB n p).ops.toList (decObjB n p).term R m = .ub none := by
  rw [runFrom_succ]
  simp [decObjB, mkBlock, execOps, execOp, hp, hL, regs_set_apply, Regs.int, LLVM.IntPred.fromNat,
    LLVM.Int.icmp, Id.run, termExit]

/-- The block `obj` when the loaded value is not an `i32`. -/
theorem inl_obj_other {bs : List MBlock} {n p : String} {R : Regs} {a : Pointer}
    (hp : R p = some (.addr (.val a))) (m : MemoryState) (F : Nat) {v : RuntimeValue}
    (hL : m.llvmLoad a (T (.i 32)) = .ok v) (hv : ∀ x, v ≠ .int 32 x) :
    runFrom T call bs (F + 1) (decObjB n p).ops.toList (decObjB n p).term R m = .fail none := by
  rw [runFrom_succ]
  have : Regs.int ((R.set (n ++ "rc") v).set (n ++ "o32") (.int 32 (.val 1#32)))
      (n ++ "rc") 32 = none := by
    simp only [Regs.int, regs_set_apply]
    simp only [show (n ++ "rc" = n ++ "o32") = False from propext ⟨fun h => absurd ((String.append_right_inj _).mp h) (by decide), False.elim⟩, ite_false, ite_true]
    split
    · rename_i w' x' he
      split
      · rename_i hw; subst hw; exact absurd (Option.some.inj he) (hv x')
      · rfl
    · rfl
  simp [decObjB, mkBlock, execOps, execOp, hp, hL, this]

/-- The block `obj` with a count `bv`: to `decr` when `1 < bv`, else to `low`. -/
theorem inl_obj_val {bs : List MBlock} {n r p : String} {D : MBlock} (hb : DecBlocks bs n r p D)
    {R : Regs} {a : Pointer} (hp : R p = some (.addr (.val a))) (m : MemoryState) (F : Nat)
    {bv : BitVec 32} (hL : m.llvmLoad a (T (.i 32)) = .ok (.int 32 (.val bv))) :
    runFrom T call bs (F + 1) (decObjB n p).ops.toList (decObjB n p).term R m =
      if (1#32).ult bv then
        runFrom T call bs F (decDecrB n p).ops.toList (decDecrB n p).term
          (objRegs R n (.int 32 (.val bv)) (.val (BitVec.ofBool true))) m
      else runFrom T call bs F (decLowB n).ops.toList (decLowB n).term
          (objRegs R n (.int 32 (.val bv)) (.val (BitVec.ofBool false))) m := by
  rw [runFrom_succ]
  by_cases hu : (1#32).ult bv
  · simp [decObjB, mkBlock, execOps, execOp, hp, hL, regs_set_apply, Regs.int, LLVM.IntPred.fromNat,
      LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, termExit, hu, hb.decr, bindInto, objRegs, decDecrB]
  · simp [decObjB, mkBlock, execOps, execOp, hp, hL, regs_set_apply, Regs.int, LLVM.IntPred.fromNat,
      LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, termExit, hu, hb.low, bindInto, objRegs, decLowB]

/-- The block `decr`: the store of `bv - 1`, then `done`. -/
theorem inl_decr {bs : List MBlock} {n r p : String} {D : MBlock} (hb : DecBlocks bs n r p D)
    {R : Regs} {a : Pointer} {bv : BitVec 32} (hp : R p = some (.addr (.val a)))
    (hrc : R (n ++ "rc") = some (.int 32 (.val bv)))
    (ho : R (n ++ "o32") = some (.int 32 (.val 1#32))) (hpn : p ≠ n ++ "rc1") (m : MemoryState)
    (G : Nat) :
    runFrom T call bs (G + 1) (decDecrB n p).ops.toList (decDecrB n p).term R m =
      (m.llvmStore a (.int 32 (.val (bv - 1#32))) >>= fun m' =>
        runFrom T call bs G D.ops.toList D.term (R.set (n ++ "rc1") (.int 32 (.val (bv - 1#32)))) m') := by
  rw [runFrom_succ]
  have hp' : (R.set (n ++ "rc1") (.int 32 (.val (bv - 1#32)))) p = some (.addr (.val a)) := by
    rw [Regs.set_other _ _ hpn]; exact hp
  cases hs : m.llvmStore a (.int 32 (.val (bv - 1#32))) with
  | ok m' =>
    simp [decDecrB, mkBlock, execOps, execOp, Regs.int_of hrc, Regs.int_of ho, binopSem, LLVM.Int.sub,
      Id.run, hp', hs, termExit, hb.done, hb.dargs, bindInto]
  | ub o =>
    simp [decDecrB, mkBlock, execOps, execOp, Regs.int_of hrc, Regs.int_of ho, binopSem, LLVM.Int.sub,
      Id.run, hp', hs]
  | fail o =>
    simp [decDecrB, mkBlock, execOps, execOp, Regs.int_of hrc, Regs.int_of ho, binopSem, LLVM.Int.sub,
      Id.run, hp', hs]

/-- The block `low`: to `slow` when the count is `1`, else to `done`. -/
theorem inl_low {bs : List MBlock} {n r p : String} {D : MBlock} (hb : DecBlocks bs n r p D)
    {R : Regs} {bv : BitVec 32} (hrc : R (n ++ "rc") = some (.int 32 (.val bv)))
    (ho : R (n ++ "o32") = some (.int 32 (.val 1#32))) (m : MemoryState) (G : Nat) :
    runFrom T call bs (G + 1) (decLowB n).ops.toList (decLowB n).term R m =
      if bv = 1#32 then
        runFrom T call bs G (decSlowB n r p).ops.toList (decSlowB n r p).term
          (R.set (n ++ "one") (.int 1 (.val (BitVec.ofBool true)))) m
      else runFrom T call bs G D.ops.toList D.term
          (R.set (n ++ "one") (.int 1 (.val (BitVec.ofBool false)))) m := by
  rw [runFrom_succ]
  by_cases h1 : bv = 1#32
  · subst h1
    simp [decLowB, mkBlock, execOps, execOp, Regs.int_of hrc, Regs.int_of ho, LLVM.IntPred.fromNat,
      LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, termExit, hb.slow, bindInto, decSlowB]
  · have h1' : (bv == 1#32) = false := by simpa using h1
    simp [decLowB, mkBlock, execOps, execOp, Regs.int_of hrc, Regs.int_of ho, LLVM.IntPred.fromNat,
      LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, termExit, hb.done, hb.dargs, bindInto, h1, h1']

/-- The block `slow`: the call of `pg_dec`, then `done`. -/
theorem inl_slow {bs : List MBlock} {n r p : String} {D : MBlock} (hb : DecBlocks bs n r p D)
    (R : Regs) (m : MemoryState) (H : Nat) :
    runFrom T call bs (H + 1) (decSlowB n r p).ops.toList (decSlowB n r p).term R m =
      (execOp T call (.call r .ptr "pg_dec" [(p, .ptr)]) (R, m) >>= fun s =>
        runFrom T call bs H D.ops.toList D.term s.1 s.2) := by
  rw [runFrom_succ]
  simp only [decSlowB, mkBlock, List.toList_toArray, execOps_cons, execOps_nil]
  cases execOp T call (.call r .ptr "pg_dec" [(p, .ptr)]) (R, m) with
  | ok s =>
    obtain ⟨R', m'⟩ := s
    simp [termExit, hb.done, hb.dargs, bindInto, execOps_nil]
  | ub o => rfl
  | fail o => rfl

end PureVeir.Proof
