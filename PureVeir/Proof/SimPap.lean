module

public import PureVeir.Proof.SimClo
import all Veir.Interpreter.Memory

/-!
# Closure allocation: `pap f ys`

The emitter allocates `cloObjOff |ys|` bytes, stores the header `headerWord 245 0`, the code
pointer `addressof @f._clo` at offset 8, the arity and the number of captured arguments as `i16`
at offsets 16 and 18, and the arguments at `cloObjOff k`; the memory is that of the run-time model
`allocPap`, and `alloc_pap_spec` gives the relation of `pap f vs`. The loop over the arguments is
the straight-line simulation field loop (`FieldInv`, `fieldStep`, `fieldBody_spec`) at the closure offsets.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- The invariant of the loop over the captured arguments of a closure (the straight-line simulation `FieldInv` at
    the offsets `cloObjOff k`) after `k` arguments: the object pointer `P` in register `p`,
    the registers of `regs₀` kept, and the memory the header store `mh` followed by the stores of
    `k` pointers `qs` realising the first `k` argument values in `m₀`. -/
def CloInv (R : RtCtx) (env : Compiler.Env) (ρ : IEnv) (args : Array (Arg .impure))
    (vs : List IVal) (n₀ : Nat) (regs₀ : Regs) (m₀ mh : MemoryState) (p : String) (P : Pointer)
    (k : Nat) : Nat → Regs → MemoryState → Prop :=
  fun n regs m => n₀ ≤ n ∧ OldName n p ∧ regs p = some (.addr (.val P)) ∧
    AgreeBelow n₀ regs₀ regs ∧ VarState R m₀ env ρ regs₀ ∧ NamesBelow env n₀ ∧ RhoFC ρ ∧
    argVals ρ args = .ok vs ∧ LiveHolds mh P.address.toNat (cloObjOff args.size) ∧
    0 < P.address.toNat ∧
    ∃ qs : List Pointer, qs.length = k ∧
      (∀ j (h1 : j < qs.length) (h2 : j < vs.length), RObj R m₀ vs[j] qs[j].address.toNat) ∧
      storeWords mh (P.address.toNat + cloObjOff 0) qs = .ok m

theorem cloStep {R : RtCtx} {env : Compiler.Env} {ρ : IEnv} {args : Array (Arg .impure)}
    {vs : List IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ mh : MemoryState} {p : String} {P : Pointer}
    {k : Nat} (hk : k < args.size) {n n' : Nat} {regs regs' : Regs} {m : MemoryState}
    {an : String} {q : Pointer}
    (hI : CloInv R env ρ args vs n₀ regs₀ m₀ mh p P k n regs m) (hnn : n ≤ n')
    (hag : AgreeBelow n regs regs') (han : OldName n' an)
    (hq : regs' an = some (.addr (.val q)))
    (hrel : ∀ h : k < vs.length, RObj R m₀ vs[k] q.address.toNat) :
    ∃ P', regs' p = some (.addr (.val P')) ∧ ∃ val,
      (regs'.set (nm "a" n') (.addr (.val (gepPtr P' (cloObjOff k))))) an = some val ∧
      OkOrFail (m.llvmStore (gepPtr P' (cloObjOff k)) val) fun m' =>
        (ForInStep.yield PUnit.unit = ForInStep.yield PUnit.unit ∧
          CloInv R env ρ args vs n₀ regs₀ m₀ mh p P (k + 1) (n' + 1)
            (regs'.set (nm "a" n') (.addr (.val (gepPtr P' (cloObjOff k))))) m') := by
  obtain ⟨hn0, hp, hpP, hag0, hvs, hnb, hfc, hargs, hlive, hpos, qs, hqs, hqrel, hsw⟩ := hI
  have hpP' : regs' p = some (.addr (.val P)) := by rw [hag p hp]; exact hpP
  refine ⟨P, hpP', .addr (.val q), ?_, ?_⟩
  · rw [Regs.set_other _ _ (han.ne digitFree_a (Nat.le_refl _))]; exact hq
  have hlt : P.address.toNat + 24 + 8 * args.size < 2 ^ 64 := by
    have := hlive.lt; unfold cloObjOff at this; omega
  have hoff : P.address.toNat + cloObjOff k + 8 ≤ P.address.toNat + cloObjOff args.size := by
    unfold cloObjOff; omega
  rw [gepPtr_eq (by unfold cloObjOff; omega)]
  obtain ⟨ho, -, -, -⟩ := storeWords_spec qs hsw (by rw [hqs]; unfold cloObjOff; omega)
  have hl8 : LiveHolds m (P.address.toNat + cloObjOff k) 8 :=
    (hlive.congr ho).sub (by unfold cloObjOff; omega) hoff
  obtain ⟨m', hm'⟩ := llvmStore_ptr_ok hl8 (by unfold cloObjOff; omega) q
  rw [hm']
  refine OkOrFail.ok ⟨rfl, by omega, hp.mono (by omega), ?_, ?_, hvs, hnb, hfc, hargs, hlive, hpos,
    qs ++ [q], by simp [hqs], ?_, ?_⟩
  · rw [Regs.set_other _ _ (hp.ne digitFree_a hnn)]; exact hpP'
  · exact (hag0.trans (hag.mono hn0)).trans (AgreeBelow.set digitFree_a (by omega) _)
  · intro j h1 h2
    simp only [List.length_append, List.length_cons, List.length_nil] at h1
    by_cases hj : j < qs.length
    · rw [List.getElem_append_left hj]; exact hqrel j hj h2
    · have : j = k := by omega
      subst this
      rw [List.getElem_append_right (by omega)]
      simp only [hqs, Nat.sub_self, List.getElem_cons_zero]
      exact hrel h2
  · rw [storeWords_append, hsw]
    simp only [Interp.bind_ok, hqs]
    rw [show P.address.toNat + cloObjOff 0 + 8 * k = P.address.toNat + cloObjOff k by
      unfold cloObjOff; omega]
    exact hm'


/-- One iteration of the loop over the captured arguments. -/
theorem cloBody_spec {R : RtCtx} {env : Compiler.Env} {ρ : IEnv} {args : Array (Arg .impure)}
    {vs : List IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ mh : MemoryState} {p : String} {P : Pointer}
    (hobj : ∀ k (hk : k < args.size), ObjArg env args[k]) (k : Nat) (hk : k < args.size) :
    Triple ctx T call (do
        let a ← argAs env args[k] .obj
        storeAt a .ptr p (cloObjOff k)
        pure (ForInStep.yield PUnit.unit))
      (CloInv R env ρ args vs n₀ regs₀ m₀ mh p P k)
      (fun r n regs m => r = .yield PUnit.unit ∧
        CloInv R env ρ args vs n₀ regs₀ m₀ mh p P (k + 1) n regs m) := by
  refine Triple.conseq (Triple.bind (argAs_spec (hobj k hk) _) fun a =>
    Triple.bind (storeAt_spec (by unfold cloObjOff; omega) _) fun _ =>
      Triple.pure (ForInStep.yield PUnit.unit) _) ?_ (fun _ _ _ _ h => h)
  intro n regs m hI
  have hI' := hI
  obtain ⟨hn0, hp, hpP, hag0, hvs, hnb, hfc, hargs, -⟩ := hI'
  obtain ⟨hvl, hget⟩ := argVals_get hargs
  have hkv : k < vs.length := by omega
  constructor
  · intro x hx s hs
    have hfind := argVal_fvar (hx ▸ hget k hk hkv)
    obtain ⟨s', t, rv, hs', hrv, hrel⟩ := hvs x _ hfind (hfc x _ hfind)
    rw [hs] at hs'; cases hs'
    have hold : OldName n₀ s := hnb x s .obj hs
    match rv, hrel with
    | .addr (.val q), hrel =>
      exact cloStep hk hI (Nat.le_refl _) (AgreeBelow.refl _ _) (hold.mono hn0)
        (by rw [hag0 s hold]; exact hrv) (fun _ => hrel)
  · intro hnf
    have hv : vs[k] = .erased := by
      have := hget k hk hkv
      cases ha : args[k] with
      | fvar x => exact absurd ha (hnf x)
      | erased =>
        rw [ha] at this; simp only [argVal] at this
        injection this with h; exact h.symm
      | type e h => cases h
    refine cloStep hk hI (by omega)
      ((AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _))
      (oldName_new digitFree_v) (Regs.set_same _ _ _) (fun _ => ?_)
    rw [hv]
    show RObj R m₀ .erased (ptrAt (boxWord 0)).address.toNat
    rw [ptrAt_address (by decide), RObj]



/-! ## The header of a closure -/

/-- The emitter's code after the allocation: the code pointer, the arity, the number of captured
    arguments. -/
def papHead (p s : String) (ar nf : Nat) : GenM Unit := do
  let fn ← PureVeir.Compiler.fresh "f"; emit (.addressof fn s)
  storeAt fn .ptr p cloFunOff
  storeAt (← constI 16 ar) (.i 16) p cloArityOff
  storeAt (← constI 16 nf) (.i 16) p cloNumFixedOff

def papHeadOps (p s : String) (ar nf n : Nat) : List MOp :=
  [.addressof (nm "f" n) s, .gep (nm "a" (n + 1)) p ((8 : Nat) : Int), .store (nm "f" n) .ptr (nm "a" (n + 1)),
   .const (nm "c" (n + 2)) (.i 16) ar, .gep (nm "a" (n + 3)) p ((16 : Nat) : Int),
   .store (nm "c" (n + 2)) (.i 16) (nm "a" (n + 3)),
   .const (nm "c" (n + 4)) (.i 16) nf, .gep (nm "a" (n + 5)) p ((18 : Nat) : Int),
   .store (nm "c" (n + 4)) (.i 16) (nm "a" (n + 5))]

theorem papHead_run (p s : String) (ar nf : Nat) (fs : FnState) (ms : ModState) :
    papHead p s ar nf ctx fs ms =
      .ok (((), { fs with next := fs.next + 6, ops := fs.ops ++ (papHeadOps p s ar nf fs.next).toArray }), ms) := by
  simp only [papHead, papHeadOps]
  rfl

theorem Triple.of_run {g : GenM Unit} {c : Nat} {ops : Nat → List MOp}
    (hrun : ∀ fs ms, g ctx fs ms =
      .ok (((), { fs with next := fs.next + c, ops := fs.ops ++ (ops fs.next).toArray }), ms))
    (P : Nat → Regs → MemoryState → Prop) (Q : Unit → Nat → Regs → MemoryState → Prop)
    (h : ∀ n r m, P n r m → OkOrFail (execOps T call (ops n) (r, m)) fun s => Q () (n + c) s.1 s.2) :
    Triple ctx T call g P Q := by
  intro fs ms a fs' ms' hr
  rw [hrun] at hr; cases hr
  exact ⟨rfl, rfl, rfl, by simp, ops fs.next, rfl, fun regs m hp => h _ _ _ hp⟩

theorem digitFree_f' : DigitFree "f" := by simp [DigitFree]

/-- The registers after the header operations. -/
def papRegs (regs : Regs) (n : Nat) (P fp : Pointer) (ar nf : Nat) : Regs :=
  (((((regs.set (nm "f" n) (.addr (.val fp))).set (nm "a" (n + 1)) (.addr (.val (gepPtr P ((8 : Nat) : Int))))).set
    (nm "c" (n + 2)) (cInt 16 ar)).set (nm "a" (n + 3)) (.addr (.val (gepPtr P ((16 : Nat) : Int))))).set
    (nm "c" (n + 4)) (cInt 16 nf)).set (nm "a" (n + 5)) (.addr (.val (gepPtr P ((18 : Nat) : Int))))

theorem papHead_exec {regs : Regs} {m : MemoryState} {p s : String} {ar nf n : Nat} {P fp : Pointer}
    (hp : regs p = some (.addr (.val P))) (hold : OldName n p)
    (hfp : m.pointerToGlobal (sym s) = some fp) :
    execOps T call (papHeadOps p s ar nf n) (regs, m) = (do
      let m3 ← m.llvmStore (gepPtr P ((8 : Nat) : Int)) (.addr (.val fp))
      let m4 ← m3.llvmStore (gepPtr P ((16 : Nat) : Int)) (cInt 16 ar)
      let m5 ← m4.llvmStore (gepPtr P ((18 : Nat) : Int)) (cInt 16 nf)
      pure (papRegs regs n P fp ar nf, m5)) := by
  have d01 : nm "f" n ≠ nm "a" (n + 1) := nm_ne digitFree_f' digitFree_a (by omega)
  have d02 : nm "f" n ≠ nm "c" (n + 2) := nm_ne digitFree_f' digitFree_c (by omega)
  have d03 : nm "f" n ≠ nm "a" (n + 3) := nm_ne digitFree_f' digitFree_a (by omega)
  have d04 : nm "f" n ≠ nm "c" (n + 4) := nm_ne digitFree_f' digitFree_c (by omega)
  have d05 : nm "f" n ≠ nm "a" (n + 5) := nm_ne digitFree_f' digitFree_a (by omega)
  have d10 : nm "a" (n + 1) ≠ nm "f" n := nm_ne digitFree_a digitFree_f' (by omega)
  have d12 : nm "a" (n + 1) ≠ nm "c" (n + 2) := nm_ne digitFree_a digitFree_c (by omega)
  have d13 : nm "a" (n + 1) ≠ nm "a" (n + 3) := nm_ne digitFree_a digitFree_a (by omega)
  have d14 : nm "a" (n + 1) ≠ nm "c" (n + 4) := nm_ne digitFree_a digitFree_c (by omega)
  have d15 : nm "a" (n + 1) ≠ nm "a" (n + 5) := nm_ne digitFree_a digitFree_a (by omega)
  have d20 : nm "c" (n + 2) ≠ nm "f" n := nm_ne digitFree_c digitFree_f' (by omega)
  have d21 : nm "c" (n + 2) ≠ nm "a" (n + 1) := nm_ne digitFree_c digitFree_a (by omega)
  have d23 : nm "c" (n + 2) ≠ nm "a" (n + 3) := nm_ne digitFree_c digitFree_a (by omega)
  have d24 : nm "c" (n + 2) ≠ nm "c" (n + 4) := nm_ne digitFree_c digitFree_c (by omega)
  have d25 : nm "c" (n + 2) ≠ nm "a" (n + 5) := nm_ne digitFree_c digitFree_a (by omega)
  have d30 : nm "a" (n + 3) ≠ nm "f" n := nm_ne digitFree_a digitFree_f' (by omega)
  have d31 : nm "a" (n + 3) ≠ nm "a" (n + 1) := nm_ne digitFree_a digitFree_a (by omega)
  have d32 : nm "a" (n + 3) ≠ nm "c" (n + 2) := nm_ne digitFree_a digitFree_c (by omega)
  have d34 : nm "a" (n + 3) ≠ nm "c" (n + 4) := nm_ne digitFree_a digitFree_c (by omega)
  have d35 : nm "a" (n + 3) ≠ nm "a" (n + 5) := nm_ne digitFree_a digitFree_a (by omega)
  have d40 : nm "c" (n + 4) ≠ nm "f" n := nm_ne digitFree_c digitFree_f' (by omega)
  have d41 : nm "c" (n + 4) ≠ nm "a" (n + 1) := nm_ne digitFree_c digitFree_a (by omega)
  have d42 : nm "c" (n + 4) ≠ nm "c" (n + 2) := nm_ne digitFree_c digitFree_c (by omega)
  have d43 : nm "c" (n + 4) ≠ nm "a" (n + 3) := nm_ne digitFree_c digitFree_a (by omega)
  have d45 : nm "c" (n + 4) ≠ nm "a" (n + 5) := nm_ne digitFree_c digitFree_a (by omega)
  have d50 : nm "a" (n + 5) ≠ nm "f" n := nm_ne digitFree_a digitFree_f' (by omega)
  have d51 : nm "a" (n + 5) ≠ nm "a" (n + 1) := nm_ne digitFree_a digitFree_a (by omega)
  have d52 : nm "a" (n + 5) ≠ nm "c" (n + 2) := nm_ne digitFree_a digitFree_c (by omega)
  have d53 : nm "a" (n + 5) ≠ nm "a" (n + 3) := nm_ne digitFree_a digitFree_a (by omega)
  have d54 : nm "a" (n + 5) ≠ nm "c" (n + 4) := nm_ne digitFree_a digitFree_c (by omega)
  have q0 : p ≠ nm "f" n := hold.ne digitFree_f' (by omega)
  have q1 : p ≠ nm "a" (n + 1) := hold.ne digitFree_a (by omega)
  have q2 : p ≠ nm "c" (n + 2) := hold.ne digitFree_c (by omega)
  have q3 : p ≠ nm "a" (n + 3) := hold.ne digitFree_a (by omega)
  have q4 : p ≠ nm "c" (n + 4) := hold.ne digitFree_c (by omega)
  have q5 : p ≠ nm "a" (n + 5) := hold.ne digitFree_a (by omega)
  simp only [papHeadOps, execOps_cons, execOps_nil, execOp, hfp, Interp.bind_ok, Regs.set_same,
    gepSem_val, hp, Regs.set_other _ _ d01, Regs.set_other _ _ d02, Regs.set_other _ _ d03, Regs.set_other _ _ d04, Regs.set_other _ _ d05, Regs.set_other _ _ d10, Regs.set_other _ _ d12, Regs.set_other _ _ d13, Regs.set_other _ _ d14, Regs.set_other _ _ d15, Regs.set_other _ _ d20, Regs.set_other _ _ d21, Regs.set_other _ _ d23, Regs.set_other _ _ d24, Regs.set_other _ _ d25, Regs.set_other _ _ d30, Regs.set_other _ _ d31, Regs.set_other _ _ d32, Regs.set_other _ _ d34, Regs.set_other _ _ d35, Regs.set_other _ _ d40, Regs.set_other _ _ d41, Regs.set_other _ _ d42, Regs.set_other _ _ d43, Regs.set_other _ _ d45, Regs.set_other _ _ d50, Regs.set_other _ _ d51, Regs.set_other _ _ d52, Regs.set_other _ _ d53, Regs.set_other _ _ d54, Regs.set_other _ _ q0, Regs.set_other _ _ q1, Regs.set_other _ _ q2, Regs.set_other _ _ q3, Regs.set_other _ _ q4, Regs.set_other _ _ q5]
  cases m.llvmStore (gepPtr P ((8 : Nat) : Int)) (.addr (.val fp)) with
  | ok m3 =>
    simp only [Interp.bind_ok, Interp.pure_eq, pure_bind, papHeadOps, execOps_cons, execOps_nil, execOp, hfp, Interp.bind_ok, Regs.set_same,
    gepSem_val, hp, Regs.set_other _ _ d01, Regs.set_other _ _ d02, Regs.set_other _ _ d03, Regs.set_other _ _ d04, Regs.set_other _ _ d05, Regs.set_other _ _ d10, Regs.set_other _ _ d12, Regs.set_other _ _ d13, Regs.set_other _ _ d14, Regs.set_other _ _ d15, Regs.set_other _ _ d20, Regs.set_other _ _ d21, Regs.set_other _ _ d23, Regs.set_other _ _ d24, Regs.set_other _ _ d25, Regs.set_other _ _ d30, Regs.set_other _ _ d31, Regs.set_other _ _ d32, Regs.set_other _ _ d34, Regs.set_other _ _ d35, Regs.set_other _ _ d40, Regs.set_other _ _ d41, Regs.set_other _ _ d42, Regs.set_other _ _ d43, Regs.set_other _ _ d45, Regs.set_other _ _ d50, Regs.set_other _ _ d51, Regs.set_other _ _ d52, Regs.set_other _ _ d53, Regs.set_other _ _ d54, Regs.set_other _ _ q0, Regs.set_other _ _ q1, Regs.set_other _ _ q2, Regs.set_other _ _ q3, Regs.set_other _ _ q4, Regs.set_other _ _ q5]
    cases m3.llvmStore (gepPtr P ((16 : Nat) : Int)) (cInt 16 ar) with
    | ok m4 =>
      simp only [Interp.bind_ok, Interp.pure_eq, pure_bind, papHeadOps, execOps_cons, execOps_nil, execOp, hfp, Interp.bind_ok, Regs.set_same,
    gepSem_val, hp, Regs.set_other _ _ d01, Regs.set_other _ _ d02, Regs.set_other _ _ d03, Regs.set_other _ _ d04, Regs.set_other _ _ d05, Regs.set_other _ _ d10, Regs.set_other _ _ d12, Regs.set_other _ _ d13, Regs.set_other _ _ d14, Regs.set_other _ _ d15, Regs.set_other _ _ d20, Regs.set_other _ _ d21, Regs.set_other _ _ d23, Regs.set_other _ _ d24, Regs.set_other _ _ d25, Regs.set_other _ _ d30, Regs.set_other _ _ d31, Regs.set_other _ _ d32, Regs.set_other _ _ d34, Regs.set_other _ _ d35, Regs.set_other _ _ d40, Regs.set_other _ _ d41, Regs.set_other _ _ d42, Regs.set_other _ _ d43, Regs.set_other _ _ d45, Regs.set_other _ _ d50, Regs.set_other _ _ d51, Regs.set_other _ _ d52, Regs.set_other _ _ d53, Regs.set_other _ _ d54, Regs.set_other _ _ q0, Regs.set_other _ _ q1, Regs.set_other _ _ q2, Regs.set_other _ _ q3, Regs.set_other _ _ q4, Regs.set_other _ _ q5]
      cases m4.llvmStore (gepPtr P ((18 : Nat) : Int)) (cInt 16 nf) with
      | ok m5 => simp only [Interp.bind_ok, Interp.pure_eq, execOps_nil]; rfl
      | ub _ => rfl
      | fail _ => rfl
    | ub _ => rfl
    | fail _ => rfl
  | ub _ => rfl
  | fail _ => rfl

theorem evalLet_pap_inv {Pg : IProg} {kf : Nat} {ρ : IEnv} {f : Name} {args : Array (Arg .impure)}
    {w : IVal} (h : evalLet Pg kf ρ (.pap f args) = .ok w) :
    ∃ vs ar, argVals ρ args = .ok vs ∧ Pg.arity? f = some ar ∧ vs.length < ar ∧ w = .pap f vs := by
  match kf, h with
  | 0, h => simp [evalLet] at h
  | kf + 1, h =>
    simp only [evalLet] at h
    cases hv : argVals ρ args with
    | stuck => rw [hv] at h; cases h
    | timeout => rw [hv] at h; cases h
    | ok vs =>
      rw [hv] at h
      simp only [Res.bind_ok] at h
      cases ha : Pg.arity? f with
      | none => rw [ha] at h; cases h
      | some ar =>
        rw [ha] at h
        simp only at h
        split at h
        · rename_i hlt; cases h; exact ⟨vs, ar, rfl, rfl, hlt, rfl⟩
        · cases h

/-- The memories of the allocation of a closure and of its header stores. -/
structure PapHead where
  vs : List IVal
  P : Pointer
  fp : Pointer
  m1 : MemoryState
  m2 : MemoryState
  m3 : MemoryState
  m4 : MemoryState
  mh : MemoryState
  deriving Inhabited

/-- The allocation and the header stores of a closure, and the source facts. -/
def PapFacts (R : RtCtx) (f : Name) (args : Array (Arg .impure)) (w : IVal) (m₀ : MemoryState)
    (X : PapHead) : Prop :=
  HeapInv m₀ ∧ w = .pap f X.vs ∧ X.vs.length = args.size ∧ X.vs.length < R.arity f ∧
    (∀ fp, m₀.pointerToGlobal (R.cloSym f) = some fp → m₀.globalAt? fp = some (R.cloSym f)) ∧
    AllocAt m₀ (UInt64.ofNat (cloObjOff args.size)).toNat X.m1 X.P ∧
    X.m1.llvmStore X.P (cInt 64 (headerWord cloTag 0)) = .ok X.m2 ∧
    X.m2.pointerToGlobal (R.cloSym f) = some X.fp ∧
    X.m2.llvmStore (ptrAt (X.P.address.toNat + cloFunOff)) (.addr (.val X.fp)) = .ok X.m3 ∧
    X.m3.llvmStore (ptrAt (X.P.address.toNat + cloArityOff)) (.int 16 (.val (BitVec.ofNat 16 (R.arity f)))) = .ok X.m4 ∧
    X.m4.llvmStore (ptrAt (X.P.address.toNat + cloNumFixedOff)) (.int 16 (.val (BitVec.ofNat 16 args.size))) = .ok X.mh

/-- The state of the loop over the captured arguments of `pap f args`. -/
def PapLoop (R : RtCtx) (env : Compiler.Env) (ρ : IEnv) (f : Name) (args : Array (Arg .impure))
    (w : IVal) (n₀ : Nat) (regs₀ : Regs) (m₀ : MemoryState) (p : String) (k : Nat) :
    Nat → Regs → MemoryState → Prop :=
  fun n regs m => ∃ X : PapHead, PapFacts R f args w m₀ X ∧
    CloInv R env ρ args X.vs n₀ regs₀ m₀ X.mh p X.P k n regs m

/-- The state after `allocObj`: the allocation and the header store, the source facts. -/
def PapAlloc (R : RtCtx) (env : Compiler.Env) (ρ : IEnv) (f : Name) (args : Array (Arg .impure))
    (w : IVal) (n₀ : Nat) (regs₀ : Regs) (m₀ : MemoryState) (p : String) :
    Nat → Regs → MemoryState → Prop :=
  fun n regs m => ∃ (vs : List IVal) (P : Pointer) (m1 : MemoryState), HeapInv m₀ ∧
    w = .pap f vs ∧ vs.length = args.size ∧ vs.length < R.arity f ∧ argVals ρ args = .ok vs ∧
    (∀ fp, m₀.pointerToGlobal (R.cloSym f) = some fp → m₀.globalAt? fp = some (R.cloSym f)) ∧
    AllocAt m₀ (UInt64.ofNat (cloObjOff args.size)).toNat m1 P ∧
    m1.llvmStore P (cInt 64 (headerWord cloTag 0)) = .ok m ∧
    regs p = some (.addr (.val P)) ∧ OldName n p ∧ n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧
    VarState R m₀ env ρ regs₀ ∧ NamesBelow env n₀ ∧ RhoFC ρ

theorem papHead_spec {R : RtCtx} {env : Compiler.Env} {ρ : IEnv} {f : Name}
    {args : Array (Arg .impure)} {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {p s : String}
    (hclo : R.cloSym f = sym s) (har : R.arity f < 2 ^ 16) :
    Triple ctx T call (papHead p s (R.arity f) args.size)
      (PapAlloc R env ρ f args w n₀ regs₀ m₀ p) (fun _ => PapLoop R env ρ f args w n₀ regs₀ m₀ p 0) := by
  refine Triple.of_run (papHead_run p s (R.arity f) args.size) _ _ ?_
  rintro n regs m ⟨vs, P, m1, hinv, hw, hvl, hlt, hargs, hres, ha, hh, hp, hold, hn0, hag0, hvs, hnb, hfc⟩
  obtain ⟨hm1, hlt64, -, -, h64k⟩ := id ha
  have hbn : (UInt64.ofNat (cloObjOff args.size)).toNat = cloObjOff args.size :=
    UInt64.toNat_ofNat_of_lt' (by unfold cloObjOff; simp only [UInt64.size]; omega)
  rw [hbn] at hlt64
  have hlive : LiveHolds m P.address.toNat (cloObjOff args.size) := by
    refine LiveHolds.congr (MemoryState.llvmStore_objects hh).1 ?_
    refine ⟨⟨P.address, (UInt64.ofNat (cloObjOff args.size)).toNat, true, none⟩,
      by rw [hm1]; exact Array.mem_push_self, rfl, Nat.le_refl _, ?_, ?_⟩
    · simp only [hbn]; unfold cloObjOff at *; omega
    · simp only [hbn]; unfold cloObjOff at *; omega
  cases hfp : m.pointerToGlobal (sym s) with
  | none =>
    refine .inl ⟨none, ?_⟩
    simp [papHeadOps, execOps_cons, execOp, hfp]
  | some fp =>
    rw [papHead_exec hp hold hfp]
    have h8 : P.address.toNat + 8 < 2 ^ 64 := by unfold cloObjOff at hlt64; omega
    have h16 : P.address.toNat + 16 < 2 ^ 64 := by unfold cloObjOff at hlt64; omega
    have h18 : P.address.toNat + 18 < 2 ^ 64 := by unfold cloObjOff at hlt64; omega
    rw [gepPtr_eq h8, gepPtr_eq h16, gepPtr_eq h18]
    obtain ⟨m3, hm3⟩ := llvmStore_ptr_ok (a := P.address.toNat + 8)
      (hlive.sub (by omega) (by unfold cloObjOff; omega))
      (by omega) fp
    have hlive3 := hlive.congr (MemoryState.llvmStore_objects hm3).1
    obtain ⟨m4, hm4⟩ := llvmStore_int_ok (w := 16) (a := P.address.toNat + 16) (by simp) (hlive3.sub (by omega)
      (by unfold cloObjOff; omega)) (by omega) (BitVec.ofInt 16 (R.arity f))
    have hlive4 := hlive3.congr (MemoryState.llvmStore_objects hm4).1
    obtain ⟨mh, hmh⟩ := llvmStore_int_ok (w := 16) (a := P.address.toNat + 18) (by simp) (hlive4.sub (by omega)
      (by unfold cloObjOff; omega)) (by omega) (BitVec.ofInt 16 args.size)
    have hliveh := hlive4.congr (MemoryState.llvmStore_objects hmh).1
    simp only [cInt]
    rw [hm3, Interp.bind_ok, hm4, Interp.bind_ok, hmh, Interp.bind_ok]
    refine OkOrFail.ok ⟨⟨vs, P, fp, m1, m, m3, m4, mh⟩, ⟨hinv, hw, hvl, hlt, hres, ha, hh, by rw [hclo]; exact hfp,
      hm3, by rw [← bitVec_ofInt_natCast]; exact hm4, by rw [← bitVec_ofInt_natCast]; exact hmh⟩, ?_⟩
    have hagP : AgreeBelow n regs (papRegs regs n P fp (R.arity f) args.size) :=
      (((((AgreeBelow.set digitFree_f' (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_a (by omega) _)).trans
        (AgreeBelow.set digitFree_c (by omega) _)).trans (AgreeBelow.set digitFree_a (by omega) _)).trans
        (AgreeBelow.set digitFree_c (by omega) _)).trans (AgreeBelow.set digitFree_a (by omega) _)
    exact ⟨show n₀ ≤ n + 6 by omega, hold.mono (by omega), (hagP p hold).trans hp,
      hag0.trans (hagP.mono hn0), hvs, hnb, hfc, hargs, hliveh,
      show 0 < P.address.toNat by omega, [], rfl, fun j h1 => absurd h1 (by simp), rfl⟩

/-- `let x := pap f ys` at an object binder: the closure object realises `pap f vs`., for every allocator meeting `AllocSpecN` -/
theorem sim_papN {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {f : Name}
    {args : Array (Arg .impure)} {d : Decl .impure}
    (hA : AllocSpecN (call (sym "pg_alloc")))
    (hobj : ∀ k (hk : k < args.size), ObjArg env args[k]) (hctx : ctx.prog = Pg)
    (hsig : ObjSig Pg f d) (hclo : R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (hRf : R.arity f = d.params.size) (har : R.arity f < 2 ^ 16) :
    Triple ctx T call (genLet env (.pap f args) .obj)
      (fun n regs m => SemPre R Pg kf ρ env (.pap f args) w n₀ regs₀ m₀ n regs m ∧
        NamesBelow env n₀ ∧ RhoFC ρ ∧
        ∀ fp, m₀.pointerToGlobal (R.cloSym f) = some fp → m₀.globalAt? fp = some (R.cloSym f))
      (LetPost R n₀ regs₀ m₀ .obj w) := by
  simp only [genLet]
  refine Triple.bind_det (sigOf_run hctx hsig) ?_
  dsimp only
  split
  · exact Triple.throwM_bind
  · rename_i hge
    have hlt' : args.size < d.params.size := by simp at hge; omega
    have hadd : ∀ (g : Name) (Q : Unit → Nat → Regs → MemoryState → Prop),
        Triple ctx T call (addRef g) (Q ()) Q := fun g Q => by unfold addRef; exact Triple.modifyMod _ Q
    have haddc : ∀ (g : Name) (Q : Unit → Nat → Regs → MemoryState → Prop),
        Triple ctx T call (addClo g) (Q ()) Q := fun g Q => by unfold addClo; exact Triple.modifyMod _ Q
    refine Triple.bind (hadd f (fun _ => _)) fun _ => Triple.bind (haddc f (fun _ => _)) fun _ => ?_
    refine Triple.bind (Triple.conseq (allocObj_specN hA (by unfold cloObjOff; omega) (PapAlloc R env ρ f args w n₀ regs₀ m₀)) ?_
      (fun _ _ _ _ h => h)) fun p => ?_
    · rintro n regs m ⟨⟨rfl, rfl, rfl, hvs, hinv, hsrc⟩, hnb, hfc, hres⟩ m₁ P ha
      obtain ⟨vs, ar, hargs, har', hvlt, rfl⟩ := evalLet_pap_inv hsrc
      have hard : ar = R.arity f := by
        rw [hRf]; obtain ⟨hd, -⟩ := hsig; simp [IProg.arity?, hd] at har'; exact har'.symm
      subst hard
      have hvl : vs.length = args.size := (argVals_get hargs).1
      obtain ⟨hm1, hlt64, -, -, h64k⟩ := id ha
      have hbn : (UInt64.ofNat (cloObjOff args.size)).toNat = cloObjOff args.size :=
        UInt64.toNat_ofNat_of_lt' (by unfold cloObjOff; simp only [UInt64.size]; omega)
      rw [hbn] at hlt64
      have hlive : LiveHolds m₁ P.address.toNat (cloObjOff args.size) := by
        refine ⟨⟨P.address, (UInt64.ofNat (cloObjOff args.size)).toNat, true, none⟩,
          by rw [hm1]; exact Array.mem_push_self, rfl, Nat.le_refl _, ?_, ?_⟩
        · simp only [hbn]; unfold cloObjOff at *; omega
        · simp only [hbn]; unfold cloObjOff at *; omega
      have hP : P = ptrAt P.address.toNat := by show P = ⟨UInt64.ofNat P.address.toNat⟩; simp
      obtain ⟨m₂, hm₂⟩ := llvmStore_i64_ok (hlive.sub (Nat.le_refl _) (by unfold cloObjOff; omega))
        (by omega) (BitVec.ofInt 64 (headerWord cloTag 0))
      rw [← hP] at hm₂
      simp only [cInt]
      rw [hm₂]
      refine OkOrFail.ok ⟨vs, P, m₁, hinv, rfl, hvl, hvlt, hargs, hres, ha, hm₂, ?_,
        oldName_new digitFree_o |>.mono (by omega), by omega, ?_, hvs, hnb, hfc⟩
      · have hne' : nm "o" (n + 1) ≠ nm "c" (n + 2) := fun he => by
          have := fresh_ne digitFree_o digitFree_c he; omega
        rw [Regs.set_other _ _ hne', Regs.set_same]
      · exact ((AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans
          (AgreeBelow.set digitFree_o (by omega) _)).trans (AgreeBelow.set digitFree_c (by omega) _)
    · have hlen : (d.params.toList.map fun _ => RTy.obj).length = R.arity f := by simp [hRf]
      have key : Triple ctx T call
          (papHead p (mangle (nameStr f) ++ "._clo") (d.params.toList.map fun _ => RTy.obj).length args.size >>=
            fun _ => (forIn' [:args.size] PUnit.unit (fun k h _ => do
              let a ← argAs env args[k] .obj
              storeAt a .ptr p (cloObjOff k)
              pure (ForInStep.yield PUnit.unit)) >>= fun _ => coerce p .obj .obj))
          (PapAlloc R env ρ f args w n₀ regs₀ m₀ p) (LetPost R n₀ regs₀ m₀ .obj w) := by
        rw [hlen]
        refine Triple.bind (papHead_spec hclo har) fun _ => ?_
        refine Triple.bind (Triple.forRange (PapLoop R env ρ f args w n₀ regs₀ m₀ p) args.size _
          fun k hk => ?_) fun _ => ?_
        · refine Triple.conseq (Triple.exists (ι := PapHead)
            (P := fun X n regs m => PapFacts R f args w m₀ X ∧
              CloInv R env ρ args X.vs n₀ regs₀ m₀ X.mh p X.P k n regs m)
            (Q := fun X r n regs m => PapFacts R f args w m₀ X ∧ (r = .yield PUnit.unit ∧
              CloInv R env ρ args X.vs n₀ regs₀ m₀ X.mh p X.P (k + 1) n regs m))
            fun X => Triple.conseq (Triple.frame _ (cloBody_spec (R := R) (env := env) (ρ := ρ)
                (args := args) (vs := X.vs) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₀) (mh := X.mh)
                (p := p) (P := X.P) hobj k hk.upper))
              (fun n r m h => ⟨h.2, h.1⟩) (fun _ _ _ _ h => ⟨h.2, h.1⟩)) ?_ ?_
          · rintro n r m ⟨X, h1, h2⟩; exact ⟨X, h1, h2⟩
          · rintro a n r m ⟨X, h1, rfl, h2⟩; exact ⟨rfl, X, h1, h2⟩
        · simp only [coerce]
          refine Triple.conseq (Triple.pure p _) ?_ (fun _ _ _ _ h => h)
          rintro n regs m ⟨X, ⟨hinv, rfl, hvl, hlt, hres, ha, hh, hfp, h3, h4, h5⟩, hn0, hp, hpP, hag0,
            -, -, -, -, -, -, qs, hqs, hqrel, hsw⟩
          simp only [cInt, bitVec_ofInt_natCast] at hh
          rw [← hqs] at ha h5
          obtain ⟨hext, hinv', hrel⟩ := alloc_pap_specAt hinv hres har (by rw [hvl, hqs])
            (by omega) (fun k h1 h2 => hqrel k h2 h1) hlt ha hh hfp h3 h4 h5 hsw
          exact ⟨hn0, hp, hag0, hext, hinv', _, hpP, hrel⟩
      simp only [papHead, bind_assoc] at key
      exact key

/-- `let x := pap f ys` at an object binder: the closure object realises `pap f vs`. -/
theorem sim_pap {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {f : Name}
    {args : Array (Arg .impure)} {d : Decl .impure}
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hobj : ∀ k (hk : k < args.size), ObjArg env args[k]) (hctx : ctx.prog = Pg)
    (hsig : ObjSig Pg f d) (hclo : R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (hRf : R.arity f = d.params.size) (har : R.arity f < 2 ^ 16) :
    Triple ctx T call (genLet env (.pap f args) .obj)
      (fun n regs m => SemPre R Pg kf ρ env (.pap f args) w n₀ regs₀ m₀ n regs m ∧
        NamesBelow env n₀ ∧ RhoFC ρ ∧
        ∀ fp, m₀.pointerToGlobal (R.cloSym f) = some fp → m₀.globalAt? fp = some (R.cloSym f))
      (LetPost R n₀ regs₀ m₀ .obj w) :=
  sim_papN (allocSpecN_of_eq hcall) hobj hctx hsig hclo hRf har

end PureVeir.Proof
