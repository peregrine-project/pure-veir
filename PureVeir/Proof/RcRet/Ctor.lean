module

public import PureVeir.Proof.RcRet.Fits
public import PureVeir.Proof.RCCtorRule
public import PureVeir.Proof.RCJoinRules
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The code of a constructor and of an argument list, for runs that return

The text of `allocObj_spec` (`GenOps.lean`), `fieldBodyE_spec`, `ctorOps_spec` (`RCCtor.lean`) and `argsObj_spec`
(`RCCall.lean`); the allocation must be known to return. `ctor_room`: a constructor object takes its `cell`.
`JpC` is the record of a join point with a budget of references and bytes.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open PureVeir.Proof.RcMain.Free
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- One reference and the bytes of the object. -/
def ctorCost (i : CtorInfo) : Bud := ⟨1, cell (ctorBytes i.size i.usize i.ssize)⟩

/-- **A join point**, as `PureVeir.Proof.JpC`, with a budget of references and bytes. -/
structure JpC where
  j : FVarId
  l : String
  envD : Compiler.Env
  ρ' : IEnv
  xs : List FVarId
  body : Code .impure
  own : List FVarId
  Bj : List IVal → Bud
  Pre : List IVal → Prop

/-- `pg_alloc(bytes)` that returns, and the header store. -/
theorem allocObj_spec (hcall : ∀ args m, call (sym "pg_alloc") args m = pgAlloc args m)
    {bytes tag other : Nat} (Q : String → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (allocObj bytes tag other)
      (fun n r m => ∃ m₁ P, m.alloc (UInt64.ofNat bytes) none = .ok (m₁, P) ∧
        OkOrFail (m₁.llvmStore P (cInt 64 (headerWord tag other))) fun m₂ =>
          Q (nm "o" (n + 1)) (n + 3)
            (((r.set (nm "c" n) (cInt 64 bytes)).set (nm "o" (n + 1)) (.addr (.val P))).set
              (nm "c" (n + 2)) (cInt 64 (headerWord tag other))) m₂) Q := by
  unfold allocObj
  refine Triple.conseq (Triple.bind (constI_spec _ _ _) fun c =>
    Triple.bind (Triple.fresh _) fun p => Triple.bind (Triple.emit _ _) fun _ =>
    Triple.bind (constI_spec _ _ _) fun h => Triple.bind (Triple.emit _ _) fun _ =>
      Triple.pure p Q) ?_ (fun _ _ _ _ h => h)
  rintro n r m ⟨m₁, P, ha, h1⟩
  rw [execOp_call1 (Regs.set_same _ _ _), hcall]
  simp only [cInt, bitVec_ofInt_natCast, pgAlloc_eq]
  rw [ha]
  simp only [Interp.bind_ok, Interp.pure_eq]
  apply OkOrFail.ok
  have hne : nm "o" (n + 1) ≠ nm "c" (n + 1 + 1) := fun he => by
    have := fresh_ne digitFree_o digitFree_c he; omega
  simp only [execOp, Regs.set_other _ _ hne, Regs.set_same]
  simp only [cInt, bitVec_ofInt_natCast] at h1
  exact h1.bind fun m₂ hm₂ => by simp only [Interp.pure_eq]; exact OkOrFail.ok hm₂

/-- One iteration of the field loop on any memory. -/
theorem fieldBodyE_spec {env : Compiler.Env} {args : Array (Arg .impure)} {n₀ : Nat} {regs₀ : Regs}
    {qs : List Pointer} {mh : MemoryState} {p : String}
    {P : Pointer} (k : Nat) (hk : k < args.size) (hobj : ObjArg env args[k]) :
    Triple ctx T call (do
        let a ← argAs env args[k] .obj
        storeAt a .ptr p (ctorObjOff k)
        pure (ForInStep.yield PUnit.unit))
      (fun n regs m => FieldInvE n₀ regs₀ mh p P qs args.size k n regs m ∧ ArgsRegs env n₀ regs₀ args qs)
      (fun r n regs m => r = .yield PUnit.unit ∧ FieldInvE n₀ regs₀ mh p P qs args.size (k + 1) n regs m ∧
        ArgsRegs env n₀ regs₀ args qs) := by
  refine Triple.conseq (Triple.bind (argAs_spec hobj _) fun a =>
    Triple.bind (storeAt_spec (by unfold ctorObjOff; omega) _) fun _ =>
      Triple.pure (ForInStep.yield PUnit.unit) _) ?_ (fun _ _ _ _ h => h)
  intro n regs m ⟨hI, hA⟩
  have hA₀ := hA
  obtain ⟨hql, hA'⟩ := hA
  have hkq : k < qs.length := by omega
  obtain ⟨x, s, hx, hs, hold, hrs⟩ := hA' k hk hkq
  obtain ⟨hn0, hp, hpP, hag0, hlive, hpos, hsw⟩ := hI
  constructor
  · intro x' hx' s' hs'
    rw [hx] at hx'; cases hx'
    rw [hs] at hs'; cases hs'
    have hrs' : regs s = some (.addr (.val qs[k])) := by rw [hag0 s hold]; exact hrs
    refine ⟨P, hpP, .addr (.val qs[k]), ?_, ?_⟩
    · rw [Regs.set_other _ _ ((hold.mono hn0).ne digitFree_a (Nat.le_refl _))]; exact hrs'
    have hlt : P.address.toNat + 8 + 8 * args.size < 2 ^ 64 := by
      have := hlive.lt; unfold ctorObjOff at this; omega
    have hoff : P.address.toNat + ctorObjOff k + 8 ≤ P.address.toNat + ctorObjOff args.size := by
      unfold ctorObjOff; omega
    rw [gepPtr_eq (by unfold ctorObjOff; omega)]
    have htk : (qs.take k).length = k := by simp; omega
    obtain ⟨ho, -, -, -⟩ := storeWords_spec (qs.take k) hsw (by rw [htk]; unfold ctorObjOff; omega)
    have hl8 : LiveHolds m (P.address.toNat + ctorObjOff k) 8 :=
      (hlive.congr ho).sub (by unfold ctorObjOff; omega) hoff
    obtain ⟨m', hm'⟩ := llvmStore_ptr_ok hl8 (by unfold ctorObjOff; omega) qs[k]
    rw [hm']
    refine OkOrFail.ok ⟨rfl, ⟨by omega, hp.mono (by omega), ?_, ?_, hlive, hpos, ?_⟩, hA₀⟩
    · rw [Regs.set_other _ _ (hp.ne digitFree_a (Nat.le_refl _))]; exact hpP
    · exact hag0.trans (AgreeBelow.set digitFree_a (by omega) _)
    · rw [List.take_add_one, List.getElem?_eq_getElem hkq, Option.toList_some, storeWords_append, hsw]
      simp only [Interp.bind_ok, htk]
      rw [show P.address.toNat + ctorObjOff 0 + 8 * k = P.address.toNat + ctorObjOff k by
        unfold ctorObjOff; omega]
      exact hm'
  · intro hnf
    exact absurd hx (hnf x)


/-- **The constructor code on any memory**: `genLet env (.ctor i args) .obj`, with the fields
    object variables holding the pointers `qs`, runs as `allocCtor m₁ i qs`, the result register
    (a new name) holding the new object. -/
theorem ctorOps_spec (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {env : Compiler.Env} {i : CtorInfo} {args : Array (Arg .impure)} {n₀ : Nat} {regs₀ : Regs}
    {m₁ : MemoryState} {qs : List Pointer} (hO : ∀ k (hk : k < args.size), ObjArg env args[k])
    (hsz : args.size = i.size) (hb : ctorBytes i.size i.usize i.ssize < 2 ^ 64)
    (hne : (i.size == 0 && i.usize == 0 && i.ssize == 0) = false) :
    Triple ctx T call (genLet env (.ctor i args) .obj)
      (fun n regs m => n = n₀ ∧ regs = regs₀ ∧ m = m₁ ∧ ArgsRegs env n₀ regs₀ args qs ∧
        ∃ m₂ P, m₁.alloc (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)) none = .ok (m₂, P))
      (fun r n regs m => n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
        ∃ P, regs r = some (.addr (.val P)) ∧ allocCtor m₁ i qs = .ok (m, P)) := by
  simp only [genLet]
  have hc : (args.size != i.size) = false := by simp [hsz]
  simp only [hc, Bool.false_eq_true, ite_false, hne, coerce]
  refine Triple.bind (Triple.conseq (allocObj_spec hcall
    (fun p n regs m => CtorLoopE i n₀ regs₀ m₁ qs args.size p 0 n regs m ∧ ArgsRegs env n₀ regs₀ args qs))
    ?_ (fun _ _ _ _ h => h)) fun p => ?_
  · rintro n regs m ⟨rfl, rfl, rfl, hA, m₂, P, ha⟩
    refine ⟨m₂, P, ha, ?_⟩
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
/-- The generator's argument list of object variables: their registers, no code. -/
theorem argsObj_spec {env : Compiler.Env} {n₀ : Nat} {regs₀ : Regs} {m₁ : MemoryState} :
    ∀ (xs : List FVarId) (ps : List RTy), xs.length = ps.length → (∀ t ∈ ps, t = .obj) →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) →
      Triple ctx T call
        (((xs.map Arg.fvar).zip ps).mapM fun x => do return (← argAs env x.1 x.2, x.2.mty))
        (fun n r m => n = n₀ ∧ r = regs₀ ∧ m = m₁)
        (fun names n r m => n = n₀ ∧ r = regs₀ ∧ m = m₁ ∧ ∃ qs : List String,
          names = qs.map (·, MTy.ptr) ∧ ListRel (fun x q => env.vars[x]? = some (q, .obj)) xs qs)
  | [], [], _, _, _ => by
    simp only [List.map_nil, List.zip_nil_left, List.mapM_nil]
    exact Triple.conseq (Triple.pure [] _) (fun n r m h => ⟨h.1, h.2.1, h.2.2, [], rfl, .nil⟩)
      (fun _ _ _ _ h => h)
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | x :: xs, t :: ps, hl, hps, hxo => by
    obtain ⟨q, hq⟩ := hxo x List.mem_cons_self
    obtain rfl : t = .obj := hps t List.mem_cons_self
    have ih := argsObj_spec (env := env) (n₀ := n₀) (regs₀ := regs₀) (m₁ := m₁) xs ps
      (by simpa using hl)
      (fun t ht => hps t (List.mem_cons_of_mem _ ht)) (fun y hy => hxo y (List.mem_cons_of_mem _ hy))
    have hty : ArgTy env (.fvar x) .obj :=
      ⟨fun x' hx' s t' hs => by cases hx'; rw [hq] at hs; cases hs; rfl, fun h => absurd rfl (h x)⟩
    simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons]
    refine Triple.conseq (Triple.bind (Triple.bind (argAs_specT hty _) fun s =>
        Triple.pure (s, RTy.obj.mty) _) fun b =>
      Triple.bind (Triple.frame (b = (q, MTy.ptr)) ih) fun bs =>
        Triple.conseq (Triple.pure (b :: bs) _) ?_ (fun _ _ _ _ h => h)) ?_ (fun _ _ _ _ h => h)
    · rintro n r m ⟨⟨h1, h2, h3, qs, rfl, hqs⟩, rfl⟩
      exact ⟨h1, h2, h3, q :: qs, rfl, .cons hq hqs⟩
    · rintro n r m ⟨h1, h2, h3⟩
      refine ⟨fun x' hx' s hs => ?_, fun h => absurd rfl (h x)⟩
      cases hx'
      rw [hq] at hs; cases hs
      exact ⟨⟨h1, h2, h3⟩, rfl⟩


theorem storeWords_depth : ∀ (qs : List Pointer) {m m' : MemoryState} {a : Nat},
    storeWords m a qs = .ok m' → m'.depth = m.depth
  | [], m, m', a, h => by simp only [storeWords] at h; cases h; rfl
  | q :: qs, m, m', a, h => by
    simp only [storeWords] at h
    obtain ⟨mA, hA, h⟩ := Interp.bind_eq_ok h
    rw [storeWords_depth qs h, (MemoryState.llvmStore_objects hA).2.2.2]

/-- **A constructor object takes its cell**, and it has no frame. -/
theorem ctor_room {lim c d : Nat} {m m' : MemoryState} {i : CtorInfo} {qs : List Pointer} {P : Pointer}
    (hr : Room lim (cell (ctorBytes i.size i.usize i.ssize) + c) m) (ha : Arena d m)
    (h : PureVeir.Proof.allocCtor m i qs = .ok (m', P)) (hlen : qs.length = i.size)
    (hb : ctorBytes i.size i.usize i.ssize < 2 ^ 64) : Room lim c m' ∧ Arena d m' := by
  simp only [PureVeir.Proof.allocCtor] at h
  obtain ⟨⟨m1, p1⟩, hal, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m2, hs, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m3, hw, h⟩ := Interp.bind_eq_ok h
  simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only at hs hw
  have hbn : (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat = ctorBytes i.size i.usize i.ssize :=
    UInt64.toNat_ofNat_of_lt' hb
  obtain ⟨m1', p1', hal', hr1⟩ := alloc_room (n := UInt64.ofNat (ctorBytes i.size i.usize i.ssize)) (by rw [hbn]; exact hr)
  rw [hal] at hal'; cases hal'
  obtain ⟨hm1, hlt, -, -, -⟩ := alloc_ok hal
  rw [hbn] at hlt
  obtain ⟨ho2, -, hl2, hd2⟩ := MemoryState.llvmStore_objects hs
  have hcb : ctorBytes i.size i.usize i.ssize = 8 + 8 * i.size + 8 * i.usize + i.ssize := rfl
  obtain ⟨ho3, -, -, -⟩ := storeWords_spec qs hw (by rw [hlen]; unfold ctorObjOff; omega)
  have hd3 := storeWords_depth qs hw
  have hl3 := storeWords_heapLimit qs hw
  exact ⟨hr1.congr (ho3.trans ho2) (hl3.trans hl2),
    ha.push (by rw [hd3, hd2, hm1]) (by rw [ho3, ho2, hm1]) rfl⟩

/-- Memory for the object, so the allocation returns. -/
theorem ctor_alloc {lim c : Nat} {m : MemoryState} {i : CtorInfo}
    (hr : Room lim (cell (ctorBytes i.size i.usize i.ssize) + c) m) (hb : ctorBytes i.size i.usize i.ssize < 2 ^ 64) :
    ∃ m₂ P, m.alloc (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)) none = .ok (m₂, P) := by
  have hbn : (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat = ctorBytes i.size i.usize i.ssize :=
    UInt64.toNat_ofNat_of_lt' hb
  obtain ⟨m₂, P, h, -⟩ := alloc_room (n := UInt64.ofNat (ctorBytes i.size i.usize i.ssize)) (by rw [hbn]; exact hr)
  exact ⟨m₂, P, h⟩

end PureVeir.Proof.RcRet
