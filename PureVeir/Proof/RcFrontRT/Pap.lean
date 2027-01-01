module

public import PureVeir.Proof.RcFrontRT.RulesA
public import PureVeir.Proof.RCClo
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# Partial applications, for runs that return

* `papOps_spec`: the code of `pap` returns if the allocation returns and the memory has the closure symbol. The second premise is needed:
  the code reads the address of `f._clo`.
* `pap_room`: a closure takes its `cell`.
* **`sim_pap_cntJ`**: the rule `let y := pap f xs`, with a budget of one reference and the bytes of the closure (`papCost`).
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open PureVeir.Proof.RcMain.Free
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- One reference and the bytes of a closure with `n` captured arguments. -/
def papCost (n : Nat) : Bud := ⟨1, cell (cloObjOff n)⟩

/-- One iteration of the loop over the captured arguments. -/
theorem cloBodyE_spec {env : Compiler.Env} {args : Array (Arg .impure)} {n₀ : Nat} {regs₀ : Regs}
    {qs : List Pointer} {mh : MemoryState} {p : String}
    {P : Pointer} (k : Nat) (hk : k < args.size) (hobj : ObjArg env args[k]) :
    Triple ctx T call (do
        let a ← argAs env args[k] .obj
        storeAt a .ptr p (cloObjOff k)
        pure (ForInStep.yield PUnit.unit))
      (fun n regs m => CloInvE n₀ regs₀ mh p P qs args.size k n regs m ∧ ArgsRegs env n₀ regs₀ args qs)
      (fun r n regs m => r = .yield PUnit.unit ∧ CloInvE n₀ regs₀ mh p P qs args.size (k + 1) n regs m ∧
        ArgsRegs env n₀ regs₀ args qs) := by
  refine Triple.conseq (Triple.bind (argAs_spec hobj _) fun a =>
    Triple.bind (storeAt_spec (by unfold cloObjOff; omega) _) fun _ =>
      Triple.pure (ForInStep.yield PUnit.unit) _) ?_ (fun _ _ _ _ h => h)
  intro n regs m ⟨hI, hA⟩
  have hA₀ := hA
  obtain ⟨hql, hA'⟩ := hA
  have hkq : k < qs.length := by omega
  obtain ⟨x, s, hx, hs, hold, hrs⟩ := hA' k hk hkq
  obtain ⟨hn0, hp, hpP, hag0, hlive, hpos, hsw⟩ := hI
  refine ⟨fun x' hx' s' hs' => ?_, fun hnf => absurd hx (hnf x)⟩
  rw [hx] at hx'; cases hx'
  rw [hs] at hs'; cases hs'
  have hrs' : regs s = some (.addr (.val qs[k])) := by rw [hag0 s hold]; exact hrs
  refine ⟨P, hpP, .addr (.val qs[k]), ?_, ?_⟩
  · rw [Regs.set_other _ _ ((hold.mono hn0).ne digitFree_a (Nat.le_refl _))]; exact hrs'
  have hlt : P.address.toNat + 24 + 8 * args.size < 2 ^ 64 := by
    have := hlive.lt; unfold cloObjOff at this; omega
  have hoff : P.address.toNat + cloObjOff k + 8 ≤ P.address.toNat + cloObjOff args.size := by
    unfold cloObjOff; omega
  rw [gepPtr_eq (by unfold cloObjOff; omega)]
  have htk : (qs.take k).length = k := by simp; omega
  obtain ⟨ho, -, -, -⟩ := storeWords_spec (qs.take k) hsw (by rw [htk]; unfold cloObjOff; omega)
  obtain ⟨m', hm'⟩ := llvmStore_ptr_ok ((hlive.congr ho).sub (by unfold cloObjOff; omega) hoff)
    (by unfold cloObjOff; omega) qs[k]
  rw [hm']
  refine OkOrFail.ok ⟨rfl, ⟨by omega, hp.mono (by omega), ?_, ?_, hlive, hpos, ?_⟩, hA₀⟩
  · rw [Regs.set_other _ _ (hp.ne digitFree_a (Nat.le_refl _))]; exact hpP
  · exact hag0.trans (AgreeBelow.set digitFree_a (by omega) _)
  · rw [List.take_add_one, List.getElem?_eq_getElem hkq, Option.toList_some, storeWords_append, hsw]
    simp only [Interp.bind_ok, htk]
    rw [show P.address.toNat + cloObjOff 0 + 8 * k = P.address.toNat + cloObjOff k by unfold cloObjOff; omega]
    exact hm'

/-- A symbol that resolves, resolves after an allocation and a store. -/
theorem pointerToGlobal_alloc {m₁ m₂ m₃ : MemoryState} {n : UInt64} {P Q : Pointer} {v : RuntimeValue} {s : ByteArray}
    (h : ∃ fp, m₁.pointerToGlobal s = some fp) (ha : m₁.alloc n none = .ok (m₂, P)) (hs : m₂.llvmStore Q v = .ok m₃) :
    ∃ fp, m₃.pointerToGlobal s = some fp := by
  obtain ⟨hm, -⟩ := alloc_ok ha
  obtain ⟨ho, hg, -⟩ := MemoryState.llvmStore_objects hs
  obtain ⟨fp, h⟩ := h
  have hg' : m₃.globals = m₁.globals := by rw [hg, hm]
  unfold MemoryState.pointerToGlobal at h ⊢
  rw [hg']
  cases hi : m₁.globals[s]? with
  | none => rw [hi] at h; cases h
  | some i =>
    cases hj : m₁.objects[i]? with
    | none => simp [hi, hj] at h
    | some o =>
      have hlt := (Array.getElem?_eq_some_iff.mp hj).1
      exact ⟨⟨o.base⟩, by simp [ho, hm, Array.getElem?_push_lt hlt, (Array.getElem?_eq_some_iff.mp hj).2]⟩

/-- **The code of `pap` returns**, with the result of `allocPap`, if the allocation returns and the closure symbol resolves. -/
theorem papOps_spec (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {Pg : IProg} (hprog : ctx.prog = Pg) {env : Compiler.Env} {f : Name} {fd : Decl .impure}
    {ps : List RTy} {rt : RTy} (hsig : SigT Pg f fd ps rt) {args : Array (Arg .impure)}
    {n₀ : Nat} {regs₀ : Regs} {m₁ : MemoryState} {qs : List Pointer}
    (hO : ∀ k (hk : k < args.size), ObjArg env args[k]) (hlt : args.size < ps.length)
    (hnf : args.size < 65536) :
    Triple ctx T call (genLet env (.pap f args) .obj)
      (fun n regs m => n = n₀ ∧ regs = regs₀ ∧ m = m₁ ∧ ArgsRegs env n₀ regs₀ args qs ∧
        (∃ m₂ P, m₁.alloc (UInt64.ofNat (cloObjOff args.size)) none = .ok (m₂, P)) ∧
        ∃ fp, m₁.pointerToGlobal (sym (mangle (nameStr f) ++ "._clo")) = some fp)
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
      ArgsRegs env n₀ regs₀ args qs ∧ ∃ fp, m.pointerToGlobal (sym s) = some fp
  refine Triple.bind (Triple.conseq (allocObj_spec hcall A) ?_ (fun _ _ _ _ h => h)) fun p => ?_
  · rintro n regs m ⟨rfl, rfl, rfl, hA, ⟨m₂, P, ha⟩, hfp⟩
    refine ⟨m₂, P, ha, ?_⟩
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
      oldName_new digitFree_o |>.mono (by omega), by omega, ?_, hlive.congr ho3, by omega, hA, pointerToGlobal_alloc hfp ha hm₃⟩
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
    · rintro n regs m ⟨P, m₂, ha, hh, hpP, hold, hn0, hag0, hlive, hpos, hA, fp, hfp⟩
      have hlt64 := hlive.lt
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

/-- **A closure takes its cell**, and it has no frame. -/
theorem pap_room {lim c d : Nat} {m m' : MemoryState} {s : ByteArray} {ar : Nat} {qs : List Pointer} {P : Pointer}
    (hr : Room lim (cell (cloObjOff qs.length) + c) m) (ha : Arena d m)
    (h : allocPap m s ar qs = .ok (m', P)) (hlen : qs.length < 65536) : Room lim c m' ∧ Arena d m' := by
  have hobj := (allocPap_facts h hlen).1
  simp only [allocPap] at h
  obtain ⟨⟨m1, p1⟩, hal, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m2, hs, h⟩ := Interp.bind_eq_ok h
  simp only at hs h
  cases hfp : m2.pointerToGlobal s with
  | none => rw [hfp] at h; exact absurd h (by simp)
  | some fp =>
    rw [hfp] at h
    simp only at h
    obtain ⟨m3, h3, h⟩ := Interp.bind_eq_ok h
    obtain ⟨m4, h4, h⟩ := Interp.bind_eq_ok h
    obtain ⟨m5, h5, h⟩ := Interp.bind_eq_ok h
    obtain ⟨m6, h6, h⟩ := Interp.bind_eq_ok h
    simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hbn : (UInt64.ofNat (cloObjOff qs.length)).toNat = cloObjOff qs.length :=
      UInt64.toNat_ofNat_of_lt' (by unfold cloObjOff; simp only [UInt64.size]; omega)
    obtain ⟨m1', p1', hal', hr1⟩ := alloc_room (n := UInt64.ofNat (cloObjOff qs.length)) (by rw [hbn]; exact hr)
    rw [hal] at hal'; cases hal'
    obtain ⟨hm1, -⟩ := alloc_ok hal
    obtain ⟨-, -, l2, d2⟩ := MemoryState.llvmStore_objects hs
    obtain ⟨-, -, l3, d3⟩ := MemoryState.llvmStore_objects h3
    obtain ⟨-, -, l4, d4⟩ := MemoryState.llvmStore_objects h4
    obtain ⟨-, -, l5, d5⟩ := MemoryState.llvmStore_objects h5
    have ho : m6.objects = m1.objects := by rw [hobj, hm1, hbn]
    exact ⟨hr1.congr ho (by rw [storeWords_heapLimit qs h6, l5, l4, l3, l2]),
      ha.push (by rw [storeWords_depth qs h6, d5, d4, d3, d2, hm1]) hobj rfl⟩

namespace Tok

attribute [local instance] rankAny

/-- The lemmas about `Held` carry an argument that they do not use. -/
local instance livePap : PureVeir.Proof.RcMain.Live.LiveB := ⟨False, 0⟩

variable {Φ : List MBlock → Prop} [NumM] [LiveB] [LimB] [BorB]

/-- **The rule of a partial application**: `let y := pap f xs; init y` takes one reference and the bytes of the closure; the references of
    `xs` move into it. The symbol of the closure has to be in the start memory `M`. -/
theorem sim_pap_cntJ (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {Pg : IProg} (hprog : ctx.prog = Pg) {M : MemoryState} {U : List CEnt}
    {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {W : List (FVarId × Nat)} {Tx : List Nat} {B : Bud}
    {d : LetDecl .impure} {k : Code .impure} {f : Name} {fd : Decl .impure} {ps : List RTy}
    {rt : RTy} {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal}
    (hval : d.value = .pap f args) (hty : rtyOf d.type = .ok .obj) (hsig : SigT Pg f fd ps rt)
    (hclo : R.cloSym f = sym (mangle (nameStr f) ++ "._clo")) (hRf : R.arity f = ps.length)
    (har : R.arity f < 2 ^ 16) (hsym : (M.globals[R.cloSym f]?).isSome)
    (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) (hlt : xs.length < ps.length)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hyY : d.fvarId ∉ BorB.Y) (hyW : d.fvarId ∉ W.map Prod.fst)
    (hB : papCost xs.length ≤ B) {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, .pap f vs) :: ρ)
        (d.fvarId :: O) V W Tx (B - papCost xs.length)) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d (RC.mkInit d.fvarId
        (RC.initWord cloTag 0 (cloObjOff args.size)) k)))
      (CntPre R M U env ρ (xs ++ O) V W Tx B) Q := by
  have hasz : args.size = xs.length := by
    rw [← Array.length_toList, hargs, List.length_map]
  have hnf : args.size < 65536 := by omega
  have hak : ∀ j (hj : j < args.size), ∃ hj' : j < xs.length, args[j] = .fvar xs[j] := by
    intro j hj
    have hj' : j < xs.length := by omega
    refine ⟨hj', ?_⟩
    rw [← Array.getElem_toList]
    simp [hargs]
  have hO : ∀ j (hj : j < args.size), ObjArg env args[j] := by
    intro j hj
    obtain ⟨hj', he⟩ := hak j hj
    rw [he]
    obtain ⟨q, hq⟩ := hxo _ (List.getElem_mem hj')
    intro s t hst; rw [hq] at hst; cases hst; rfl
  have hBb : cell (cloObjOff args.size) + (B.b - cell (cloObjOff args.size)) ≤ B.b := by
    have := hB.2; simp only [papCost, ← hasz] at this; omega
  obtain ⟨hxvl, hxvg⟩ := listRel_get hxv
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f' args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧
        CntPre R M U env ρ (xs ++ O) V W Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    -- the facts of the start state
    let Fx : List Pointer → Prop := fun qs => ∃ (Lxs L' Bw : List Nat) (m₀ : MemoryState)
      (D : List Nat) (G K : List CEnt),
      qs = Lxs.map (fun p => (⟨UInt64.ofNat p⟩ : Pointer)) ∧ NamesBelow env n₀ ∧
      ListRel (VarAddr env regs₀) xs Lxs ∧ ListRel (VarAddr env regs₀) O L' ∧
      ListRel (VarAddr env regs₀) V Bw ∧ CountViewD (U.map CEnt.a) D m₀ m₁ ∧ HeapInv m₀ ∧
      VS R M (xs ++ O) V W env ρ regs₀ K G m₀ ∧ CHeap K U m₁ G (Lxs ++ (L' ++ Tx)) ∧
      CClosed G (Lxs ++ (L' ++ Tx)) ∧ Fits G (Lxs ++ (L' ++ Tx)) B m₁ ∧
      (∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ (Lxs ++ (L' ++ Tx)) ++ G.flatMap CEnt.ws)
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m => ∃ qs : List Pointer,
      (n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
        ∃ P, regs r = some (.addr (.val P)) ∧
          allocPap m₁ (sym (mangle (nameStr f) ++ "._clo")) ps.length qs = .ok (m, P)) ∧ Fx qs
    refine CTripleJ.bind (Q' := fun bs r n regs m => Mid r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      refine Triple.conseq (Triple.exists (ι := List Pointer)
        (P := fun qs n regs m => (n = n₀ ∧ regs = regs₀ ∧ m = m₁ ∧ ArgsRegs env n₀ regs₀ args qs ∧
          (∃ m₂ P, m₁.alloc (UInt64.ofNat (cloObjOff args.size)) none = .ok (m₂, P)) ∧
          ∃ fp, m₁.pointerToGlobal (sym (mangle (nameStr f) ++ "._clo")) = some fp) ∧ Fx qs)
        (Q := fun qs r n regs m => (n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
          ∃ P, regs r = some (.addr (.val P)) ∧
            allocPap m₁ (sym (mangle (nameStr f) ++ "._clo")) ps.length qs = .ok (m, P)) ∧ Fx qs)
        fun qs => Triple.frame _ (papOps_spec hcall hprog hsig hO (by omega) hnf)) ?_
        (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, hnb, L, Bw, hL, hV, m₀, D, G, K, hv, hinv, hvs, hch, hcl, hbud, hBw⟩
      obtain ⟨Lxs, L', rfl, hLx, hLO⟩ := listRel_append_split hL
      obtain ⟨hlx, hgx⟩ := listRel_get hLx
      have hbn : (UInt64.ofNat (cloObjOff args.size)).toNat = cloObjOff args.size :=
        UInt64.toNat_ofNat_of_lt' (by unfold cloObjOff; simp only [UInt64.size]; omega)
      obtain ⟨m₂, P, hal, -⟩ := alloc_room (n := UInt64.ofNat (cloObjOff args.size)) (by rw [hbn]; exact hbud.room.sub hBb)
      have hfp : ∃ fp, m.pointerToGlobal (sym (mangle (nameStr f) ++ "._clo")) = some fp := by
        rw [← hv.pointerToGlobal, ← hclo]
        rw [← hvs.2.1.globals] at hsym
        obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hsym
        obtain ⟨o, ho, -⟩ := hvs.gl.1 _ _ hi
        exact ⟨⟨o.base⟩, by simp [MemoryState.pointerToGlobal, hi, ho]⟩
      refine ⟨Lxs.map (fun p => (⟨UInt64.ofNat p⟩ : Pointer)), ⟨rfl, rfl, rfl, ?_, ⟨m₂, P, hal⟩, hfp⟩,
        Lxs, L', Bw, m₀, D, G, K, rfl, hnb, hLx, hLO, hV, hv, hinv, hvs, ?_, ?_, ?_, ?_⟩
      · refine ⟨by simp [hasz, ← hlx], fun j hj hj' => ?_⟩
        obtain ⟨hjx, hja⟩ := hak j hj
        have hjl : j < Lxs.length := by omega
        obtain ⟨q, hq, hrq, hlt⟩ := hgx j hjx hjl
        exact ⟨xs[j], q, hja, hq, hnb _ _ _ hq, by simp [hrq]⟩
      · rwa [List.append_assoc] at hch
      · rwa [List.append_assoc] at hcl
      · rwa [List.append_assoc] at hbud
      · intro p hp; have := hBw p hp; rwa [List.append_assoc Lxs L' Tx] at this
    · rw [hval]
      change CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) }
        (.inc d.fvarId (RC.initWord cloTag 0 (cloObjOff args.size)) false true k rfl)) _ Q
      rw [genCode]
      refine CTripleJ.bind_var fun st hst => ?_
      have hst' : st = (r, .obj) := by simp at hst; exact hst.symm
      subst hst'
      simp only [Bool.not_false, Bool.and_self, ite_true]
      rw [ite_eq_left (show (RTy.obj == RTy.obj) = true from rfl)]
      refine CTripleJ.bind (Q' := fun bs h n regs m => OkOrFail
          (execOp T call (.store h (.i 64) r) (regs, m))
          (fun s => CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) }
            ((d.fvarId, .pap f vs) :: ρ) (d.fvarId :: O) V W Tx (B - papCost xs.length) bs n s.1 s.2))
        (fun bs => Triple.conseq (constI_spec 64 _ _) ?_ (fun _ _ _ _ h => h)) fun h => ?_
      rotate_left
      · refine CTripleJ.bind (Q' := fun bs _ n regs m => CntPreE R M
          { env with vars := env.vars.insert d.fvarId (r, .obj) }
          ((d.fvarId, .pap f vs) :: ρ) (d.fvarId :: O) V W Tx (B - papCost xs.length) bs n regs m)
          (fun bs => Triple.emit _ (fun _ n regs m => CntPreE R M
            { env with vars := env.vars.insert d.fvarId (r, .obj) }
            ((d.fvarId, .pap f vs) :: ρ) (d.fvarId :: O) V W Tx (B - papCost xs.length) bs n regs m)) fun _ => ?_
        exact CTripleJ.conseq (ihk r) (fun _ _ _ _ h => h) (fun _ _ h => h)
      rintro n regs m ⟨qs, ⟨hle, hold, hag, P, hrP, hal⟩, Lxs, L', Bw, m₀, D, G, K, rfl, hnb, hLx, hLO,
        hV, hv, hinv, hvs, hch, hcl, hbud, hBw⟩
      have hne_rc : r ≠ nm "c" n := hold.ne digitFree_c (Nat.le_refl _)
      simp only [execOp, Regs.set_same, Regs.set_other _ _ hne_rc, hrP]
      obtain ⟨hlx, hgx⟩ := listRel_get hLx
      have hLlt : ∀ p ∈ Lxs, p < 2 ^ 64 := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        obtain ⟨q, -, -, hlt⟩ := hgx j (by omega) hj
        exact hlt
      have hlen : (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)).length = args.size := by
        rw [List.length_map, ← hlx, hasz]
      have hlenq : (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)).length < 65536 := by omega
      have hws : (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)).map (·.address.toNat) = Lxs :=
        map_ptr_toNat Lxs hLlt
      obtain ⟨hobj, hlt64, -, -, h64k, -, -, -, -, -⟩ := allocPap_facts hal hlenq
      have hlive : LiveHolds m P.address.toNat 8 :=
        ⟨_, by rw [hobj]; exact Array.mem_push_self, rfl, Nat.le_refl _,
          by simp; unfold cloObjOff; omega, by simp; unfold cloObjOff at hlt64 ⊢; omega⟩
      obtain ⟨m'', hst⟩ := llvmStore_i64_ok hlive (by omega)
        (BitVec.ofNat 64 (RC.initWord cloTag 0 (cloObjOff args.size)))
      have hP : P = ptrAt P.address.toNat := by show P = ⟨UInt64.ofNat P.address.toNat⟩; simp
      simp only [cInt, bitVec_ofInt_natCast]
      rw [hP, hst]
      simp only [Interp.bind_ok, Interp.pure_eq]
      refine OkOrFail.ok ?_
      dsimp only
      have hst' : m.llvmStore (ptrAt P.address.toNat) (.int 64 (.val (BitVec.ofNat 64
          (RC.initWord cloTag 0 (cloObjOff (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)).length))))) =
          .ok m'' := by rw [hlen]; exact hst
      -- the counted heap with the new closure
      rw [← hws] at hch hcl
      obtain ⟨hch', hcl', htot⟩ := RcMain.Free.Reu.CHeapX.allocClo hch hcl hal hlenq hst'
      rw [hws] at hch hcl htot
      -- the view, with the heap limit of the memory
      let m₀s : MemoryState := { m₀ with heapLimit := m₁.heapLimit }
      have hvs' : CountViewD (U.map CEnt.a) D m₀s m₁ := ⟨hv.size, hv.objects, hv.globals, hv.bytes⟩
      have hexs : Extends m₀ m₀s := ⟨fun _ _ h _ => h, fun _ _ => rfl, fun _ _ h => h, rfl⟩
      have hvss : VS R M (xs ++ O) V W env ρ regs₀ K G m₀s :=
        hvs.ext hv (fun e he => ⟨_, hch.obj e he⟩) hnb hexs
      -- the captured values on the view
      have hrel : ∀ j (h1 : j < vs.length) (h2 : j < (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)).length),
          RObj R m₀s vs[j] (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer))[j].address.toNat := by
        intro j h1 h2
        have hjx : j < xs.length := by omega
        have hjl : j < Lxs.length := by simpa using h2
        obtain ⟨hf, hfc⟩ := hxvg j hjx h1
        obtain ⟨q, hq, hrq, -⟩ := hgx j hjx hjl
        obtain ⟨s', t', rv, hs', hr', hrel'⟩ := hvss.1 _ _ (.inl (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem hjx)))) hf hfc
        rw [hq] at hs'
        simp only [Option.some.injEq, Prod.mk.injEq] at hs'
        obtain ⟨rfl, rfl⟩ := hs'
        rw [hrq] at hr'
        simp only [Option.some.injEq] at hr'
        subst hr'
        simp only [List.getElem_map]
        exact hrel'
      have hal' : allocPap m₁ (R.cloSym f) (R.arity f) (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)) =
          .ok (m, P) := by rw [hclo, hRf]; exact hal
      obtain ⟨m₀', hv'', hinv', hext, hrv, -, -, -⟩ := papInit_view hvs' rfl (show HeapInv m₀s from hinv)
        (fun fp hp => globalAt_of_globalsOK hvss.gl hp) har
        (by omega : vs.length = (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)).length) hlenq hrel
        (by omega : vs.length < R.arity f) hal' hst'
      have hag' : AgreeBelow n₀ regs₀ (regs.set (nm "c" n)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord cloTag 0 (cloObjOff args.size)))))) :=
        hag.trans (AgreeBelow.set digitFree_c hle _)
      have hrP' : (regs.set (nm "c" n)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord cloTag 0 (cloObjOff args.size)))))) r =
          some (.addr (.val P)) := by rw [Regs.set_other _ _ hne_rc]; exact hrP
      have hrv' : Rv R m₀' .obj (.pap f vs) (.addr (.val P)) := hrv
      let e := cloEnt m₁ (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)) P
      have hews : e.ws = Lxs := hws
      have hvsn := (hvss.sub (fun z hz => hz.imp (List.mem_append_right _) id) : VS R M O V W env ρ regs₀ K G m₀s).let
        (x := d.fvarId) (G' := e :: G) hvs' (fun e he => ⟨_, hch.obj e he⟩)
        hnb hext hag' hrP' hrv' hyY hyW (fun e he => List.mem_cons_of_mem _ he)
      refine ⟨e :: U, namesBelow_let hnb (by omega : n₀ ≤ n + 1) (hold.mono (by omega)),
        P.address.toNat :: L', Bw, .cons ⟨r, by simp, by rw [hrP']; simp, UInt64.toNat_lt _⟩
          (listRel_imp_mem hLO fun z hz p h => h.let (hyO' z hz) hnb hag'),
        listRel_imp_mem hV fun z hz p h => h.let (hyV' z hz) hnb hag',
        m₀', _, e :: G, K, hv'', hinv', hvsn, hch', hcl', ?_, ?_⟩
      · obtain ⟨hr1, ha1⟩ := pap_room (c := B.b - cell (cloObjOff args.size))
          (by rw [hlen]; exact hbud.room.sub hBb) hbud.arena hal hlenq
        obtain ⟨ho2, -, hl2, hd2⟩ := MemoryState.llvmStore_objects hst
        refine ⟨?_, by simpa only [papCost, Bud.sub_b, hasz] using hr1.congr ho2 hl2, ha1.congr hd2 ho2⟩
        have h1 := hbud.refs
        have h2 := hB.1
        simp only [papCost, Bud.sub_r] at h2 ⊢
        change total (e :: G) (P.address.toNat :: (L' ++ Tx)) + _ < _
        rw [htot]; omega
      · intro p hp
        refine (hBw p hp).imp id fun h1 => ?_
        rw [List.flatMap_cons, hews]
        simp only [List.mem_append, List.mem_cons] at h1 ⊢
        grind only

end Tok

end PureVeir.Proof.RcRet
