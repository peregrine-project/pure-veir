module

public import PureVeir.Proof.DivCases.LetObj
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# `let` of a constructor with fields in the divergence simulation

pure-veir's `sim_ctor_fieldsN` (`SimCtorFields.lean`) as a strong triple (`sim_ctor_fieldsNS`): the
allocation is a direct call of `pg_alloc` against an oracle below `callT`, where `callT` meets
`AllocSpecN`, so it returns a new object or diverges or fails (`allocObj_specNS`); the header and
field stores return (the forward proofs' stores succeed, `fieldStepS`). Then the case lemma
`sim_div_case_letCtor` by `sim_div_case_let_term`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- A store of the value `v` at `p + off` that returns. -/
theorem storeAt_specS {v : String} {ty : MTy} {p : String} {off : Nat} (hoff : off ≠ 0)
    (Q : Unit → Nat → Regs → MemoryState → Prop) :
    TripleS ctx T call (storeAt v ty p off)
      (fun n r m => ∃ P, r p = some (.addr (.val P)) ∧ ∃ val,
        (r.set (nm "a" n) (.addr (.val (gepPtr P off)))) v = some val ∧
        ∃ m', m.llvmStore (gepPtr P off) val = .ok m' ∧
          Q () (n + 1) (r.set (nm "a" n) (.addr (.val (gepPtr P off)))) m') Q := by
  unfold storeAt
  refine TripleS.conseq (TripleS.bind (at_specS hoff _) fun q => TripleS.emit_ok _ Q) ?_
    (fun _ _ _ _ h => h)
  rintro n r m ⟨P, hP, val, hv, m', hs, hq⟩
  refine ⟨.val P, hP, (r.set (nm "a" n) (.addr (.val (gepPtr P off))), m'), ?_, hq⟩
  simp only [execOp, Regs.set_same, gepSem_val, hv, hs, Interp.bind_ok, Interp.pure_eq]

/-- `pg_alloc(bytes)` against an oracle below `callT`, `callT` meeting `AllocSpecN`, and the
header store. -/
theorem allocObj_specNS {callT : CallOracle}
    (hle : ∀ vs m, call (sym "pg_alloc") vs m = .ub none ∨
      call (sym "pg_alloc") vs m = callT (sym "pg_alloc") vs m)
    (hA : AllocSpecN (callT (sym "pg_alloc"))) {bytes tag other : Nat} (hb : bytes < 2 ^ 64)
    (Q : String → Nat → Regs → MemoryState → Prop) :
    TripleS ctx T call (allocObj bytes tag other)
      (fun n r m => ∀ m₁ P, AllocAt m (UInt64.ofNat bytes).toNat m₁ P →
        ∃ m₂, m₁.llvmStore P (cInt 64 (headerWord tag other)) = .ok m₂ ∧
          Q (nm "o" (n + 1)) (n + 3)
            (((r.set (nm "c" n) (cInt 64 bytes)).set (nm "o" (n + 1)) (.addr (.val P))).set
              (nm "c" (n + 2)) (cInt 64 (headerWord tag other))) m₂) Q := by
  unfold allocObj
  refine TripleS.conseq (TripleS.bind (constI_specS _ _ _) fun c =>
    TripleS.bind (TripleS.fresh _) fun p => TripleS.bind (TripleS.emit_call _) fun _ =>
    TripleS.bind (constI_specS _ _ _) fun h => TripleS.bind (TripleS.emit_ok _ _) fun _ =>
      TripleS.pure p Q) ?_ (fun _ _ _ _ h => h)
  intro n r m h
  refine ⟨[cInt 64 bytes], by simp [Regs.set_same], ?_⟩
  have hA' := hA bytes m hb
  simp only [cInt, bitVec_ofInt_natCast] at hA' ⊢
  refine (okOrDivFail_of_le (hle _ m) hA').mono ?_
  rintro res ⟨m₁, P, rfl, hat⟩
  refine ⟨_, rfl, ?_⟩
  obtain ⟨m₂, hs, hq⟩ := h m₁ P hat
  have hne : nm "o" (n + 1) ≠ nm "c" (n + 1 + 1) := fun he => by
    have := fresh_ne digitFree_o digitFree_c he; omega
  refine ⟨(((r.set (nm "c" n) (cInt 64 bytes)).set (nm "o" (n + 1)) (.addr (.val P))).set
    (nm "c" (n + 2)) (cInt 64 (headerWord tag other)), m₂), ?_, hq⟩
  simp only [cInt, bitVec_ofInt_natCast] at hs
  simp only [execOp, Regs.set_other _ _ hne, Regs.set_same, hs, Interp.bind_ok, Interp.pure_eq, cInt,
    bitVec_ofInt_natCast]

/-- The loop of the emitter over `[0:n]` (list form). -/
theorem TripleS.forIn'_range' (I : Nat → Nat → Regs → MemoryState → Prop) :
    ∀ (len s : Nat) (g : (k : Nat) → k ∈ List.range' s len → PUnit → GenM (ForInStep PUnit)),
    (∀ k (hk : k ∈ List.range' s len), TripleS ctx T call (g k hk PUnit.unit) (I k)
      (fun r n regs m => r = .yield PUnit.unit ∧ I (k + 1) n regs m)) →
    TripleS ctx T call (forIn' (List.range' s len) PUnit.unit g) (I s) (fun _ => I (s + len))
  | 0, s, g, _ => by
    simp only [List.range'_zero, List.forIn'_nil, Nat.add_zero]
    exact TripleS.pure PUnit.unit (fun _ => I s)
  | len + 1, s, g, hg => by
    simp only [List.range'_succ, List.forIn'_cons]
    refine TripleS.bind (hg s (by simp)) fun r => ?_
    cases r with
    | done b =>
      exact TripleS.conseq (TripleS.pure b (fun _ => I (s + (len + 1))))
        (fun n regs m h => by cases h.1) (fun _ _ _ _ h => h)
    | yield b =>
      have := TripleS.forIn'_range' I len (s + 1)
        (fun a m b => g a (by simp only [List.mem_range'_1] at m ⊢; omega) b)
        (fun k hk => hg k (by simp only [List.mem_range'_1] at hk ⊢; omega))
      cases b
      exact TripleS.conseq this (fun n regs m h => h.2)
        (fun _ _ _ _ h => by rwa [show s + (len + 1) = s + 1 + len by omega])

theorem TripleS.forRange (I : Nat → Nat → Regs → MemoryState → Prop) (n : Nat)
    (g : (k : Nat) → k ∈ [0:n] → PUnit → GenM (ForInStep PUnit))
    (hg : ∀ k (hk : k ∈ [0:n]), TripleS ctx T call (g k hk PUnit.unit) (I k)
      (fun r n regs m => r = .yield PUnit.unit ∧ I (k + 1) n regs m)) :
    TripleS ctx T call (forIn' [0:n] PUnit.unit g) (I 0) (fun _ => I n) := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  have := TripleS.forIn'_range' I [0:n].size [0:n].start
    (fun a h b => g a (Std.Legacy.Range.mem_of_mem_range' h) b)
    (fun k hk => hg k (Std.Legacy.Range.mem_of_mem_range' hk))
  simpa [Std.Legacy.Range.size] using this


theorem fieldStepS {R : RtCtx} {env : Compiler.Env} {ρ : IEnv} {args : Array (Arg .impure)}
    {vs : List IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ mh : MemoryState} {p : String} {P : Pointer}
    {k : Nat} (hk : k < args.size) {n n' : Nat} {regs regs' : Regs} {m : MemoryState}
    {an : String} {q : Pointer}
    (hI : FieldInv R env ρ args vs n₀ regs₀ m₀ mh p P k n regs m) (hnn : n ≤ n')
    (hag : AgreeBelow n regs regs') (han : OldName n' an)
    (hq : regs' an = some (.addr (.val q)))
    (hrel : ∀ h : k < vs.length, RObj R m₀ vs[k] q.address.toNat) :
    ∃ P', regs' p = some (.addr (.val P')) ∧ ∃ val,
      (regs'.set (nm "a" n') (.addr (.val (gepPtr P' (ctorObjOff k))))) an = some val ∧
      ∃ m', m.llvmStore (gepPtr P' (ctorObjOff k)) val = .ok m' ∧
        (ForInStep.yield PUnit.unit = ForInStep.yield PUnit.unit ∧
          FieldInv R env ρ args vs n₀ regs₀ m₀ mh p P (k + 1) (n' + 1)
            (regs'.set (nm "a" n') (.addr (.val (gepPtr P' (ctorObjOff k))))) m') := by
  obtain ⟨hn0, hp, hpP, hag0, hvs, hnb, hfc, hargs, hlive, hpos, qs, hqs, hqrel, hsw⟩ := hI
  have hpP' : regs' p = some (.addr (.val P)) := by rw [hag p hp]; exact hpP
  refine ⟨P, hpP', .addr (.val q), ?_, ?_⟩
  · rw [Regs.set_other _ _ (han.ne digitFree_a (Nat.le_refl _))]; exact hq
  have hlt : P.address.toNat + 8 + 8 * args.size < 2 ^ 64 := by
    have := hlive.lt; unfold ctorObjOff at this; omega
  have hoff : P.address.toNat + ctorObjOff k + 8 ≤ P.address.toNat + ctorObjOff args.size := by
    unfold ctorObjOff; omega
  rw [gepPtr_eq (by unfold ctorObjOff; omega)]
  obtain ⟨ho, -, -, -⟩ := storeWords_spec qs hsw (by rw [hqs]; unfold ctorObjOff; omega)
  have hl8 : LiveHolds m (P.address.toNat + ctorObjOff k) 8 :=
    (hlive.congr ho).sub (by unfold ctorObjOff; omega) hoff
  obtain ⟨m', hm'⟩ := llvmStore_ptr_ok hl8 (by unfold ctorObjOff; omega) q
  refine ⟨m', hm', rfl, by omega, hp.mono (by omega), ?_, ?_, hvs, hnb, hfc, hargs, hlive, hpos,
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
    rw [show P.address.toNat + ctorObjOff 0 + 8 * k = P.address.toNat + ctorObjOff k by
      unfold ctorObjOff; omega]
    exact hm'


/-- One iteration of the field loop. -/
theorem fieldBody_specS {R : RtCtx} {env : Compiler.Env} {ρ : IEnv} {args : Array (Arg .impure)}
    {vs : List IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ mh : MemoryState} {p : String} {P : Pointer}
    (hobj : ∀ k (hk : k < args.size), ObjArg env args[k]) (k : Nat) (hk : k < args.size) :
    TripleS ctx T call (do
        let a ← argAs env args[k] .obj
        storeAt a .ptr p (ctorObjOff k)
        pure (ForInStep.yield PUnit.unit))
      (FieldInv R env ρ args vs n₀ regs₀ m₀ mh p P k)
      (fun r n regs m => r = .yield PUnit.unit ∧
        FieldInv R env ρ args vs n₀ regs₀ m₀ mh p P (k + 1) n regs m) := by
  refine TripleS.conseq (TripleS.bind (argAs_specS (hobj k hk) _) fun a =>
    TripleS.bind (storeAt_specS (by unfold ctorObjOff; omega) _) fun _ =>
      TripleS.pure (ForInStep.yield PUnit.unit) _) ?_ (fun _ _ _ _ h => h)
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
      exact fieldStepS hk hI (Nat.le_refl _) (AgreeBelow.refl _ _) (hold.mono hn0)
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
    refine fieldStepS hk hI (by omega)
      ((AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _))
      (oldName_new digitFree_v) (Regs.set_same _ _ _) (fun _ => ?_)
    rw [hv]
    show RObj R m₀ .erased (ptrAt (boxWord 0)).address.toNat
    rw [ptrAt_address (by decide), RObj]


/-- `let x := ctor i ys` for a constructor with fields, at an object binder., for every allocator meeting `AllocSpecN` -/
theorem sim_ctor_fieldsNS {callT : CallOracle}
    (hle : ∀ vs m, call (sym "pg_alloc") vs m = .ub none ∨
      call (sym "pg_alloc") vs m = callT (sym "pg_alloc") vs m) {R : RtCtx} [NoKinds R] {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {i : CtorInfo}
    {args : Array (Arg .impure)} (hA : AllocSpecN (callT (sym "pg_alloc")))
    (hobj : ∀ k (hk : k < args.size), ObjArg env args[k]) (htag : i.cidx < 256) (hsz : i.size < 256)
    (hb : ctorBytes i.size i.usize i.ssize < 2 ^ 64)
    (hne : (i.size == 0 && i.usize == 0 && i.ssize == 0) = false) :
    TripleS ctx T call (genLet env (.ctor i args) .obj)
      (fun n regs m => SemPre R Pg kf ρ env (.ctor i args) w n₀ regs₀ m₀ n regs m ∧
        NamesBelow env n₀ ∧ RhoFC ρ)
      (LetPost R n₀ regs₀ m₀ .obj w) := by
  simp only [genLet]
  by_cases hsz' : args.size = i.size
  · have hc : (args.size != i.size) = false := by simp [hsz']
    simp only [hc, Bool.false_eq_true, ite_false, hne, coerce]
    refine TripleS.bind (TripleS.conseq (allocObj_specNS hle hA hb
      (fun p => CtorLoop R env ρ i args w n₀ regs₀ m₀ p 0)) ?_ (fun _ _ _ _ h => h)) fun p => ?_
    · rintro n regs m ⟨⟨rfl, rfl, rfl, hvs, hinv, hsrc⟩, hnb, hfc⟩ m₁ P ha
      obtain ⟨vs, hargs, hvl, rfl⟩ := evalLet_ctor hsrc
      obtain ⟨hm1, hlt, -, -, h64k⟩ := id ha
      have hbn : (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat =
          ctorBytes i.size i.usize i.ssize := UInt64.toNat_ofNat_of_lt' hb
      rw [hbn] at hlt
      have hcb : ctorBytes i.size i.usize i.ssize = 8 + 8 * i.size + 8 * i.usize + i.ssize := rfl
      have hlive : LiveHolds m₁ P.address.toNat (ctorBytes i.size i.usize i.ssize) := by
        refine ⟨⟨P.address, (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat, true, none⟩,
          by rw [hm1]; exact Array.mem_push_self, rfl, Nat.le_refl _, ?_, ?_⟩
        · simp only [hbn]; omega
        · simp only [hbn]; omega
      have hP : P = ptrAt P.address.toNat := by show P = ⟨UInt64.ofNat P.address.toNat⟩; simp
      obtain ⟨m₂, hm₂⟩ := llvmStore_i64_ok (hlive.sub (Nat.le_refl _) (by omega)) (by omega)
        (BitVec.ofInt 64 (headerWord i.cidx i.size))
      rw [← hP] at hm₂
      have ho2 := (MemoryState.llvmStore_objects hm₂).1
      refine ⟨m₂, hm₂, (vs, P, m₂, m₁), hinv, rfl, hvl, ha, hm₂, by omega,
        oldName_new digitFree_o |>.mono (by omega), ?_, ?_, hvs, hnb, hfc, hargs,
        (hlive.congr ho2).sub (Nat.le_refl _) (by dsimp only; unfold ctorObjOff; omega),
        by dsimp only; omega,
        [], rfl, fun j h1 => absurd h1 (by simp), rfl⟩
      · have hne' : nm "o" (n + 1) ≠ nm "c" (n + 2) := fun he => by
          have := fresh_ne digitFree_o digitFree_c he; omega
        rw [Regs.set_other _ _ hne', Regs.set_same]
      · exact ((AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans
          (AgreeBelow.set digitFree_o (by omega) _)).trans (AgreeBelow.set digitFree_c (by omega) _)
    · refine TripleS.bind (TripleS.forRange (CtorLoop R env ρ i args w n₀ regs₀ m₀ p) args.size _
        fun k hk => ?_) fun _ => ?_
      · refine TripleS.conseq (TripleS.exists (ι := List IVal × Pointer × MemoryState × MemoryState)
          (P := fun X n regs m => (HeapInv m₀ ∧ w = .ctor i X.1 [] ∧ X.1.length = i.size ∧
            AllocAt m₀ (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat X.2.2.2 X.2.1 ∧
            X.2.2.2.llvmStore X.2.1 (cInt 64 (headerWord i.cidx i.size)) = .ok X.2.2.1) ∧
            FieldInv R env ρ args X.1 n₀ regs₀ m₀ X.2.2.1 p X.2.1 k n regs m)
          (Q := fun X r n regs m => (HeapInv m₀ ∧ w = .ctor i X.1 [] ∧ X.1.length = i.size ∧
            AllocAt m₀ (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat X.2.2.2 X.2.1 ∧
            X.2.2.2.llvmStore X.2.1 (cInt 64 (headerWord i.cidx i.size)) = .ok X.2.2.1) ∧
            (r = .yield PUnit.unit ∧
              FieldInv R env ρ args X.1 n₀ regs₀ m₀ X.2.2.1 p X.2.1 (k + 1) n regs m))
          fun X => TripleS.conseq (TripleS.frame _ (fieldBody_specS (R := R) (env := env) (ρ := ρ)
              (args := args) (vs := X.1) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₀) (mh := X.2.2.1)
              (p := p) (P := X.2.1) hobj k hk.upper))
            (fun n r m h => ⟨h.2, h.1⟩) (fun _ _ _ _ h => ⟨h.2, h.1⟩)) ?_ ?_
        · rintro n r m ⟨X, h1, h2, h3, h4, h5, h6⟩
          exact ⟨X, ⟨h1, h2, h3, h4, h5⟩, h6⟩
        · rintro a n r m ⟨X, ⟨h1, h2, h3, h4, h5⟩, rfl, h6⟩
          exact ⟨rfl, X, h1, h2, h3, h4, h5, h6⟩
      · refine TripleS.conseq (TripleS.pure p _) ?_ (fun _ _ _ _ h => h)
        rintro n regs m ⟨⟨vs, P, mh, m₁⟩, hinv, rfl, hvl, ha, hh, hn0, hp, hpP, hag0, -, -, -, -, -,
          -, qs, hqs, hqrel, hsw⟩
        simp only [cInt, bitVec_ofInt_natCast] at hh
        obtain ⟨hext, hinv', hrel⟩ := alloc_ctor_specAt hinv htag hsz hb hvl (by omega)
          (fun k h1 h2 => hqrel k h2 h1) ha hh hsw (ctorHasFields_of_ne hne)
        exact ⟨hn0, hp, hag0, hext, hinv', _, hpP, hrel⟩
  · have hc : (args.size != i.size) = true := by simp [hsz']
    simp only [hc, ite_true]
    exact TripleS.throwM_bind

/-! ## The case lemma -/

variable {rcOn : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {sl : Option (Name × List RTy)} {rt : RTy}
  {m₀ : MemoryState} {Δ : FVarId → Option (List RTy)} {Γ : Ctx}

/-- **`let x := ctor i ys` (a constructor with fields) at an object binder that does not end**:
the allocation and the stores, then the continuation. -/
theorem sim_div_case_letCtor (H : CfgHypD rcOn ctx T call R Pg sl rt m₀) {d : LetDecl .impure}
    {k : Code .impure} {i : CtorInfo} {args : Array (Arg .impure)} (hval : d.value = .ctor i args)
    (h1 : i.cidx < 256) (h2 : i.size < 256) (h3 : ctorBytes i.size i.usize i.ssize < 2 ^ 64)
    (h4 : (i.size == 0 && i.usize == 0 && i.ssize == 0) = false) (hla : LetArgsOK Γ d.value)
    (hty : rtyOf d.type = .ok .obj) (hΓx : Γ d.fvarId = some .obj)
    (ih : CfgSimD ctx T call R Pg m₀ Δ Γ k) : CfgSimD ctx T call R Pg m₀ Δ Γ (.let d k) := by
  obtain ⟨callT, hle, hA⟩ : ∃ callT : CallOracle,
      (∀ vs m, call (sym "pg_alloc") vs m = .ub none ∨
        call (sym "pg_alloc") vs m = callT (sym "pg_alloc") vs m) ∧
      AllocSpecN (callT (sym "pg_alloc")) := by
    obtain ⟨callT, hle, hfwd, -⟩ := H
    exact ⟨callT, fun vs m => hle _ vs m (.inl rfl), (hfwd 0).alloc⟩
  refine sim_div_case_let_term (by rw [hval]; simp) hty hΓx
    (fun env ρ kf v n₀ regs₀ m₁ hobj => ?_) (fun ρ => ?_) ih
  · have hla' := hla; rw [hval] at hla'
    have hlet := sim_ctor_fieldsNS (ctx := ctx) (T := T) (call := call) hle (R := R) (Pg := Pg)
      (kf := kf) (ρ := fcEnv ρ) (env := env) (w := v) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₁)
      hA (fun k hk => hobj.objArg (hla' _ (Array.getElem_mem_toList _))) h1 h2 h3 h4
    rw [← hval] at hlet
    exact TripleS.conseq hlet (fun _ _ _ h => ⟨h.2.2.2.2, h.2.2.2.2.1 ▸ h.2.2.1, fcEnv_rhoFC ρ⟩)
      (fun _ _ _ _ h => h)
  · apply evalLet_ne_div_of_one
    rw [hval]
    intro h; simp only [evalLet] at h; rcases res_bind_timeoutP.1 h with h | ⟨_, -, h⟩
    · exact argVals_ne_timeoutP _ _ h
    · split at h <;> cases h

end PureVeir.Proof
