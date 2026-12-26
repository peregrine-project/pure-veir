module

public import PureVeir.Proof.InlineDec.Path
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic

/-!
# One inline path of `pg_dec` against the call it replaces

`decSite`: from registers that agree outside `X` and a memory without live frames above the
depth (`NLA`), the inline path from its box test refines the call `r = pg_dec(p)` followed by the
original continuation `K`, whenever the block `done` refines `K` (`hK`, at every smaller fuel).
The oracle runs the owned-only `decFnLit` at `pg_dec` (`hdec`, the form of `knotRC_rt`) and keeps the depth
and `NLA` (`OracleNLA`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

variable {T : MTy → TypeAttr} {call : CallOracle}

theorem RefR.of_fail_right {α β : Type} {R : α → β → Prop} {x : Interp α} {o : Option OperationPtr}
    (h : RefR Eq x (.fail o)) (y : Interp β) : RefR R x y := by
  cases x with
  | fail _ => trivial
  | _ => exact h.elim

theorem RefR.of_eq_ub {α : Type} {x y : Interp α} {o : Option OperationPtr}
    (h : RefR Eq x (.ub o)) (hy : y = .ub o) : RefR Eq x y := hy ▸ h

/-- A refinement whose right side, when it succeeds, has the property `P`. -/
theorem RefR.and_ok {α β : Type} {R : α → β → Prop} {P : β → Prop} {x : Interp α} {y : Interp β}
    (h : RefR R x y) (hP : ∀ b, y = .ok b → P b) : RefR (fun a b => R a b ∧ P b) x y := by
  cases x with
  | fail _ => trivial
  | ub _ => cases y with
    | ub _ => exact h
    | _ => exact h.elim
  | ok a => cases y with
    | ok b => exact ⟨h, hP b rfl⟩
    | _ => exact h.elim

theorem bv32_cases (bv : BitVec 32) :
    (1#32).ult bv = true ∧ bv ≠ 0#32 ∧ bv ≠ 1#32 ∨ ((1#32).ult bv = false ∧ (bv = 0#32 ∨ bv = 1#32)) := by
  have hlt : (1#32).ult bv = decide (1 < bv.toNat) := by
    simp [BitVec.ult]
  by_cases h : 1 < bv.toNat
  · left
    refine ⟨by simp [hlt, h], fun he => by subst he; simp at h, fun he => by subst he; simp at h⟩
  · right
    refine ⟨by simp [hlt, h], ?_⟩
    have : bv.toNat = 0 ∨ bv.toNat = 1 := by omega
    rcases this with h0 | h1
    · left; apply BitVec.eq_of_toNat_eq; simpa using h0
    · right; apply BitVec.eq_of_toNat_eq; simpa using h1

/-- The call `r = pg_dec(p)` on a register holding `v`, under an oracle running `decFnLit`. -/
theorem execOp_dec {ro : Regs} {r p : String} {v : RuntimeValue} (hv : ro p = some v) (fd : Nat)
    (hdec : ∀ a m, call (sym "pg_dec") a m = runFuncCFG T call (fd + 6) decFnLit a m)
    (m : MemoryState) :
    execOp T call (.call r .ptr "pg_dec" [(p, .ptr)]) (ro, m) =
      (runFuncCFG T call (fd + 6) decFnLit #[v] m >>= fun q =>
        match q.2.toList with
        | [rv] => Interp.ok (ro.set r rv, q.1)
        | _ => Interp.fail none) := by
  simp [execOp, hv, hdec]
  rfl

set_option maxHeartbeats 1000000 in
/-- **One inline path of `pg_dec` refines the call it replaces.** -/
theorem decSite {X : String → Prop} {bs : List MBlock} {n r p : String} {D : MBlock}
    (hb : DecBlocks bs n r p D) (hx : FreshCtx X n p) (hrX : X r) (fd : Nat)
    (hdec : ∀ a m, call (sym "pg_dec") a m = runFuncCFG T call (fd + 6) decFnLit a m)
    (hc : OracleNLA call) {ri ro : Regs} (hag : RegsAg X ri ro) {m : MemoryState} (hm : NLA m)
    (F : Nat) (K : Regs → MemoryState → Interp (RuntimeValue × MemoryState))
    (hK : ∀ G ≤ F, ∀ ri' ro' m', RegsAg X ri' ro' → NLA m' →
      RefR Eq (runFrom T call bs G D.ops.toList D.term ri' m') (K ro' m')) :
    RefR Eq (runFrom T call bs (F + 1) (decTest n p)
        (.condBr (n ++ "s") (n ++ "done") [] (n ++ "obj") []) ri m)
      (execOp T call (.call r .ptr "pg_dec" [(p, .ptr)]) (ro, m) >>= fun s => K s.1 s.2) := by
  have hpe : ri p = ro p := hag p hx.arg
  have hagr : ∀ (R : Regs) (v : RuntimeValue), RegsAg X R ri → RegsAg X R (ro.set r v) :=
    fun R v h => h.trans (hag.set_right hrX v)
  cases hv : ro p with
  | none =>
    have : runFrom T call bs (F + 1) (decTest n p)
        (.condBr (n ++ "s") (n ++ "done") [] (n ++ "obj") []) ri m = .fail none := by
      rw [runFrom_succ]; simp [decTest, execOps, execOp, hpe, hv]
    rw [this]; trivial
  | some v =>
    rw [execOp_dec hv fd hdec]
    cases v with
    | addr q =>
      cases q with
      | poison =>
        have : runFrom T call bs (F + 1) (decTest n p)
            (.condBr (n ++ "s") (n ++ "done") [] (n ++ "obj") []) ri m = .ub none := by
          rw [runFrom_succ]
          simp [decTest, execOps, execOp, hpe, hv, regs_set_apply, castSem, binopSem, Regs.int,
            LLVM.IntPred.fromNat, LLVM.Int.and, LLVM.Int.icmp, Id.run, termExit, LLVM.Ptr.toInt_poison]
        rw [this, show fd + 6 = (fd + 4) + 2 by omega, decLit_ptr_poison]
        exact rfl
      | val a =>
        have hp : ri p = some (.addr (.val a)) := hpe.trans hv
        rw [inl_test hb hx hp m F]
        by_cases hodd : a.address.toNat % 2 = 1
        · rw [if_pos hodd, show fd + 6 = (fd + 3) + 3 by omega, decFnLit_box a m _ hodd]
          simp only [Interp.bind_ok]
          rw [callMem_nla hm]
          exact hK F (Nat.le_refl F) _ _ m (hagr _ _ (testRegs_ag hx a true)) hm
        · have heven : a.address.toNat % 2 = 0 := by omega
          rw [if_neg hodd]
          have hR4p : testRegs ri n a false p = some (.addr (.val a)) := by
            simp only [testRegs, regs_set_apply]
            simp [hx.ne, hp]
          have hR4ag : RegsAg X (testRegs ri n a false) ri := testRegs_ag hx a false
          generalize testRegs ri n a false = R4 at hR4p hR4ag ⊢
          cases F with
          | zero => rw [runFrom_zero]; trivial
          | succ F' =>
            cases hL : m.llvmLoad a (T (.i 32)) with
            | fail o =>
              exact RefR.of_fail_right (by
                have := inl_obj_bad (call := call) (bs := bs) (n := n) hR4p m F' hL
                  (fun v h => by cases h)
                simpa using this) _
            | ub o =>
              have h1 := inl_obj_bad (call := call) (bs := bs) (n := n) hR4p m F' hL (fun v h => by cases h)
              refine RefR.of_eq_ub (o := o) (by simpa using h1) ?_
              rw [show fd + 6 = (fd + 3) + 3 by omega, decLit_ub a m _ heven hL]
              rfl
            | ok v =>
              cases v with
              | int w x =>
                by_cases hw : w = 32
                · subst hw
                  cases x with
                  | poison =>
                    rw [inl_obj_poison hR4p m F' hL, show fd + 6 = (fd + 3) + 3 by omega,
                      decLit_poison a m _ heven hL]
                    exact rfl
                  | val bv =>
                    rw [inl_obj_val hb hR4p m F' hL]
                    rcases bv32_cases bv with ⟨hu, h0, h1⟩ | ⟨hu, h01⟩
                    · -- the decrement
                      rw [if_pos hu, decLit_decr a m fd heven h0 h1 hL]
                      cases F' with
                      | zero => rw [runFrom_zero]; trivial
                      | succ G =>
                        have hR5p : objRegs R4 n (.int 32 (.val bv)) (.val (BitVec.ofBool true)) p =
                            some (.addr (.val a)) := by
                          simp only [objRegs, regs_set_apply]; simp [hx.ne, hR4p]
                        have hR5rc : objRegs R4 n (.int 32 (.val bv)) (.val (BitVec.ofBool true))
                            (n ++ "rc") = some (.int 32 (.val bv)) := by
                          simp [objRegs, regs_set_apply]
                        have hR5o : objRegs R4 n (.int 32 (.val bv)) (.val (BitVec.ofBool true))
                            (n ++ "o32") = some (.int 32 (.val 1#32)) := by
                          simp [objRegs, regs_set_apply]
                        rw [inl_decr hb hR5p hR5rc hR5o (hx.ne _) m G]
                        cases hS : m.llvmStore a (.int 32 (.val (bv - 1#32))) with
                        | ok m' =>
                          obtain ⟨ho, -, -, hd⟩ := MemoryState.llvmStore_objects hS
                          have hm' : NLA m' := hm.of_objects ho hd
                          have hpop : ({ m' with depth := m.depth + 1 } : MemoryState).popFrame m.depth = m' := by
                            rw [← hd]; exact popFrame_depth_nla hm'
                          simp only [Interp.bind_ok, Interp.map, hpop]
                          refine hK G (by omega) _ _ m' (hagr _ _ ?_) hm'
                          exact ((RegsAg.refl X _).set_left (hx.fresh _) _).trans
                            ((objRegs_ag hx _ _).trans hR4ag)
                        | ub o => exact rfl
                        | fail o => trivial
                    · rw [if_neg (by simp [hu])]
                      cases F' with
                      | zero => rw [runFrom_zero]; trivial
                      | succ G =>
                        have hR6rc : objRegs R4 n (.int 32 (.val bv)) (.val (BitVec.ofBool false))
                            (n ++ "rc") = some (.int 32 (.val bv)) := by
                          simp [objRegs, regs_set_apply]
                        have hR6o : objRegs R4 n (.int 32 (.val bv)) (.val (BitVec.ofBool false))
                            (n ++ "o32") = some (.int 32 (.val 1#32)) := by
                          simp [objRegs, regs_set_apply]
                        rw [inl_low hb hR6rc hR6o m G]
                        rcases h01 with h0 | h1
                        · -- count 0: nothing to do
                          subst h0
                          rw [if_neg (by decide), show fd + 6 = (fd + 2) + 4 by omega,
                            decLit_zero' a m _ heven hL]
                          simp only [Interp.bind_ok]
                          rw [callMem_nla hm]
                          refine hK G (by omega) _ _ m (hagr _ _ ?_) hm
                          exact ((RegsAg.refl X _).set_left (hx.fresh _) _).trans
                            ((objRegs_ag hx _ _).trans hR4ag)
                        · -- count 1: the call, on both sides
                          subst h1
                          rw [if_pos rfl]
                          cases G with
                          | zero => rw [runFrom_zero]; trivial
                          | succ H =>
                            rw [inl_slow hb _ m H, ← execOp_dec hv fd hdec m]
                            have hR7 : RegsAg X ((objRegs R4 n (.int 32 (.val 1#32))
                                (.val (BitVec.ofBool false))).set (n ++ "one")
                                (.int 1 (.val (BitVec.ofBool true)))) ro :=
                              (((RegsAg.refl X _).set_left (hx.fresh _) _).trans
                                ((objRegs_ag hx _ _).trans hR4ag)).trans hag
                            have hop := execOp_ag (T := T) (call := call) hR7 m
                              (.call r .ptr "pg_dec" [(p, .ptr)]) (by simp [opReads, hx.arg])
                            refine RefR.bind (hop.and_ok (P := fun b => NLA b.2) fun b hb' => ?_)
                              fun a b ⟨⟨hab, hme⟩, hnb⟩ => ?_
                            · obtain ⟨b1, b2⟩ := b
                              exact (execOp_nla hc _ hb' hm).1
                            · rw [hme]
                              exact hK H (by omega) _ _ _ hab hnb
                · rw [inl_obj_other hR4p m F' hL (fun x' h => by cases h; exact hw rfl)]
                  trivial
              | _ =>
                rw [inl_obj_other hR4p m F' hL (fun x' h => by cases h)]
                trivial
    | _ =>
      have : runFrom T call bs (F + 1) (decTest n p)
          (.condBr (n ++ "s") (n ++ "done") [] (n ++ "obj") []) ri m = .fail none := by
        rw [runFrom_succ]; simp [decTest, execOps, execOp, hpe, hv, castSem]
      rw [this]; trivial

end PureVeir.Proof
