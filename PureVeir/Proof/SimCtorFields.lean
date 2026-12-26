module

public import PureVeir.Proof.SimCode
import all Veir.Interpreter.Memory

/-!
# Simulation of `let x := ctor i ys` with fields

The emitter allocates the object (`allocObj`: `pg_alloc` and the header store) and stores the
argument pointers in a loop over the fields (`for h : k in [0:args.size]`). The loop is handled by
`Triple.forRange` with an invariant that carries the list of stored pointers `qs` and the memory
as `storeWords` of them (`storeWords_append`); at the end, the memory is the result of the run-time model
`allocCtor`, and `alloc_ctor_spec` gives the relation. This completes the run-time model `sim_ctor_return`
with the variable state.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- The loop of the emitter over `[0:n]` (list form). -/
theorem Triple.forIn'_range' (I : Nat → Nat → Regs → MemoryState → Prop) :
    ∀ (len s : Nat) (g : (k : Nat) → k ∈ List.range' s len → PUnit → GenM (ForInStep PUnit)),
    (∀ k (hk : k ∈ List.range' s len), Triple ctx T call (g k hk PUnit.unit) (I k)
      (fun r n regs m => r = .yield PUnit.unit ∧ I (k + 1) n regs m)) →
    Triple ctx T call (forIn' (List.range' s len) PUnit.unit g) (I s) (fun _ => I (s + len))
  | 0, s, g, _ => by
    simp only [List.range'_zero, List.forIn'_nil, Nat.add_zero]
    exact Triple.pure PUnit.unit (fun _ => I s)
  | len + 1, s, g, hg => by
    simp only [List.range'_succ, List.forIn'_cons]
    refine Triple.bind (hg s (by simp)) fun r => ?_
    cases r with
    | done b =>
      exact Triple.conseq (Triple.pure b (fun _ => I (s + (len + 1))))
        (fun n regs m h => by cases h.1) (fun _ _ _ _ h => h)
    | yield b =>
      have := Triple.forIn'_range' I len (s + 1)
        (fun a m b => g a (by simp only [List.mem_range'_1] at m ⊢; omega) b)
        (fun k hk => hg k (by simp only [List.mem_range'_1] at hk ⊢; omega))
      cases b
      exact Triple.conseq this (fun n regs m h => h.2)
        (fun _ _ _ _ h => by rwa [show s + (len + 1) = s + 1 + len by omega])

theorem Triple.forRange (I : Nat → Nat → Regs → MemoryState → Prop) (n : Nat)
    (g : (k : Nat) → k ∈ [0:n] → PUnit → GenM (ForInStep PUnit))
    (hg : ∀ k (hk : k ∈ [0:n]), Triple ctx T call (g k hk PUnit.unit) (I k)
      (fun r n regs m => r = .yield PUnit.unit ∧ I (k + 1) n regs m)) :
    Triple ctx T call (forIn' [0:n] PUnit.unit g) (I 0) (fun _ => I n) := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  have := Triple.forIn'_range' I [0:n].size [0:n].start
    (fun a h b => g a (Std.Legacy.Range.mem_of_mem_range' h) b)
    (fun k hk => hg k (Std.Legacy.Range.mem_of_mem_range' hk))
  simpa [Std.Legacy.Range.size] using this


theorem mapM_res_get {α β : Type} (f : α → Res β) :
    ∀ (l : List α) (vs : List β), l.mapM f = .ok vs →
      vs.length = l.length ∧ ∀ k (h1 : k < l.length) (h2 : k < vs.length), f l[k] = .ok vs[k]
  | [], vs, h => by
    simp only [List.mapM_nil] at h; cases h; exact ⟨rfl, fun k h1 => absurd h1 (by simp)⟩
  | a :: l, vs, h => by
    simp only [List.mapM_cons] at h
    cases ha : f a with
    | stuck => rw [ha] at h; cases h
    | timeout => rw [ha] at h; cases h
    | ok b =>
      rw [ha] at h
      cases hl : l.mapM f with
      | stuck => rw [hl] at h; cases h
      | timeout => rw [hl] at h; cases h
      | ok bs =>
        rw [hl] at h; cases h
        obtain ⟨hlen, hget⟩ := mapM_res_get f l bs hl
        refine ⟨by simp [hlen], fun k h1 h2 => ?_⟩
        cases k with
        | zero => simpa using ha
        | succ k => simpa using hget k (by simpa using h1) (by simpa using h2)

theorem argVals_get {ρ : IEnv} {args : Array (Arg .impure)} {vs : List IVal}
    (h : argVals ρ args = .ok vs) :
    vs.length = args.size ∧ ∀ k (h1 : k < args.size) (h2 : k < vs.length),
      argVal ρ args[k] = .ok vs[k] := by
  obtain ⟨hl, hg⟩ := mapM_res_get (argVal ρ) args.toList vs h
  refine ⟨by simpa using hl, fun k h1 h2 => ?_⟩
  rw [← Array.getElem_toList (h := h1)]; exact hg k (by simpa using h1) h2

theorem storeWords_append (q : Pointer) : ∀ (qs : List Pointer) (m : MemoryState) (a : Nat),
    storeWords m a (qs ++ [q]) = (storeWords m a qs >>= fun m =>
      m.llvmStore (ptrAt (a + 8 * qs.length)) (.addr (.val q)))
  | [], m, a => by
    show (do let m ← m.llvmStore (ptrAt a) (.addr (.val q)); storeWords m (a + 8) []) =
      (pure m >>= fun m => m.llvmStore (ptrAt (a + 8 * 0)) (.addr (.val q)))
    rw [show (pure m >>= fun m => m.llvmStore (ptrAt (a + 8 * 0)) (.addr (.val q))) =
      m.llvmStore (ptrAt a) (.addr (.val q)) from rfl]
    simp only [storeWords]
    cases m.llvmStore (ptrAt a) (.addr (.val q)) <;> rfl
  | q' :: qs, m, a => by
    simp only [List.cons_append, storeWords, List.length_cons]
    cases hs : m.llvmStore (ptrAt a) (.addr (.val q')) with
    | ok m1 =>
      simp only [Interp.bind_ok]
      rw [storeWords_append q qs m1 (a + 8)]
      rw [show a + 8 + 8 * qs.length = a + 8 * (qs.length + 1) by omega]
    | ub op => rfl
    | fail op => rfl

/-- A store of an `i64` into a live object. -/
theorem llvmStore_i64_ok {m : MemoryState} {a : Nat} (h : LiveHolds m a 8) (h0 : a ≠ 0)
    (v : BitVec 64) : ∃ m', m.llvmStore (ptrAt a) (.int 64 (.val v)) = .ok m' := by
  rw [MemoryState.llvmStore_int_val (ptrAt_ne_null (by have := h.lt; omega) h0) (by simp)]
  apply store_ok_of_check
  rw [bitsBytes_size]
  exact h.checkAccess (by decide)

/-- The lookup `env.var x` is determined by `env`. -/
theorem Triple.bind_var {α : Type} {env : Compiler.Env} {x : FVarId} {f : String × RTy → GenM α}
    {P : Nat → Regs → MemoryState → Prop} {Q : α → Nat → Regs → MemoryState → Prop}
    (h : ∀ st, env.vars[x]? = some st → Triple ctx T call (f st) P Q) :
    Triple ctx T call (env.var x >>= f) P Q := by
  unfold Compiler.Env.var
  split
  · rename_i st hst
    rw [pure_bind]; exact h st hst
  · intro fs ms a fs' ms' h; cases h

/-- An argument at an object parameter (`argAs env a .obj`), for an environment of objects. -/
theorem argAs_spec {env : Compiler.Env} {a : Arg .impure} (hobj : ObjArg env a)
    (Q : String → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (argAs env a .obj)
      (fun n regs m => (∀ x, a = .fvar x → ∀ s, env.vars[x]? = some (s, .obj) → Q s n regs m) ∧
        ((∀ x, a ≠ .fvar x) → Q (nm "v" (n + 1)) (n + 2)
          ((regs.set (nm "c" n) (cInt 64 (boxWord 0))).set (nm "v" (n + 1))
            (.addr (.val (ptrAt (boxWord 0))))) m)) Q := by
  cases a with
  | fvar x =>
    simp only [argAs, argOf]
    refine Triple.bind_var fun st hst => ?_
    obtain ⟨v, t⟩ := st
    have ht := hobj v t hst; subst ht
    simp only [coerce]
    exact Triple.conseq (Triple.pure v Q) (fun n r m h => h.1 x rfl v hst) (fun _ _ _ _ h => h)
  | erased =>
    simp only [argAs, argOf, bind_assoc, pure_bind, coerce, bind_pure]
    refine Triple.conseq (boxConst_spec (k := 0) (by decide) Q) ?_ (fun _ _ _ _ h => h)
    intro n regs m h
    exact h.2 (fun x hx => by cases hx)
  | type e h => cases h


/-- The invariant of the field loop after `k` fields: the object pointer `P` in register `p`,
    the registers of `regs₀` kept, and the memory the header store `mh` followed by the stores of
    `k` pointers `qs` realising the first `k` argument values in `m₀`. -/
def FieldInv (R : RtCtx) (env : Compiler.Env) (ρ : IEnv) (args : Array (Arg .impure))
    (vs : List IVal) (n₀ : Nat) (regs₀ : Regs) (m₀ mh : MemoryState) (p : String) (P : Pointer)
    (k : Nat) : Nat → Regs → MemoryState → Prop :=
  fun n regs m => n₀ ≤ n ∧ OldName n p ∧ regs p = some (.addr (.val P)) ∧
    AgreeBelow n₀ regs₀ regs ∧ VarState R m₀ env ρ regs₀ ∧ NamesBelow env n₀ ∧ RhoFC ρ ∧
    argVals ρ args = .ok vs ∧ LiveHolds mh P.address.toNat (ctorObjOff args.size) ∧
    0 < P.address.toNat ∧
    ∃ qs : List Pointer, qs.length = k ∧
      (∀ j (h1 : j < qs.length) (h2 : j < vs.length), RObj R m₀ vs[j] qs[j].address.toNat) ∧
      storeWords mh (P.address.toNat + ctorObjOff 0) qs = .ok m

theorem fieldStep {R : RtCtx} {env : Compiler.Env} {ρ : IEnv} {args : Array (Arg .impure)}
    {vs : List IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ mh : MemoryState} {p : String} {P : Pointer}
    {k : Nat} (hk : k < args.size) {n n' : Nat} {regs regs' : Regs} {m : MemoryState}
    {an : String} {q : Pointer}
    (hI : FieldInv R env ρ args vs n₀ regs₀ m₀ mh p P k n regs m) (hnn : n ≤ n')
    (hag : AgreeBelow n regs regs') (han : OldName n' an)
    (hq : regs' an = some (.addr (.val q)))
    (hrel : ∀ h : k < vs.length, RObj R m₀ vs[k] q.address.toNat) :
    ∃ P', regs' p = some (.addr (.val P')) ∧ ∃ val,
      (regs'.set (nm "a" n') (.addr (.val (gepPtr P' (ctorObjOff k))))) an = some val ∧
      OkOrFail (m.llvmStore (gepPtr P' (ctorObjOff k)) val) fun m' =>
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
    rw [show P.address.toNat + ctorObjOff 0 + 8 * k = P.address.toNat + ctorObjOff k by
      unfold ctorObjOff; omega]
    exact hm'


theorem argVal_fvar {ρ : IEnv} {x : FVarId} {v : IVal} (h : argVal ρ (.fvar x) = .ok v) :
    ρ.find? x = some v := by
  simp only [argVal] at h
  cases hx : ρ.find? x with
  | none => rw [hx] at h; cases h
  | some v' => rw [hx] at h; cases h; rfl

/-- One iteration of the field loop. -/
theorem fieldBody_spec {R : RtCtx} {env : Compiler.Env} {ρ : IEnv} {args : Array (Arg .impure)}
    {vs : List IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ mh : MemoryState} {p : String} {P : Pointer}
    (hobj : ∀ k (hk : k < args.size), ObjArg env args[k]) (k : Nat) (hk : k < args.size) :
    Triple ctx T call (do
        let a ← argAs env args[k] .obj
        storeAt a .ptr p (ctorObjOff k)
        pure (ForInStep.yield PUnit.unit))
      (FieldInv R env ρ args vs n₀ regs₀ m₀ mh p P k)
      (fun r n regs m => r = .yield PUnit.unit ∧
        FieldInv R env ρ args vs n₀ regs₀ m₀ mh p P (k + 1) n regs m) := by
  refine Triple.conseq (Triple.bind (argAs_spec (hobj k hk) _) fun a =>
    Triple.bind (storeAt_spec (by unfold ctorObjOff; omega) _) fun _ =>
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
      exact fieldStep hk hI (Nat.le_refl _) (AgreeBelow.refl _ _) (hold.mono hn0)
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
    refine fieldStep hk hI (by omega)
      ((AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _))
      (oldName_new digitFree_v) (Regs.set_same _ _ _) (fun _ => ?_)
    rw [hv]
    show RObj R m₀ .erased (ptrAt (boxWord 0)).address.toNat
    rw [ptrAt_address (by decide), RObj]


theorem Triple.exists {α ι : Type} [Inhabited ι] {g : GenM α}
    {P : ι → Nat → Regs → MemoryState → Prop} {Q : ι → α → Nat → Regs → MemoryState → Prop}
    (h : ∀ i, Triple ctx T call g (P i) (Q i)) :
    Triple ctx T call g (fun n r m => ∃ i, P i n r m) (fun a n r m => ∃ i, Q i a n r m) := by
  intro fs ms a fs' ms' hr
  obtain ⟨h1, h2, h3, h4, new, h5, -⟩ := h default fs ms a fs' ms' hr
  refine ⟨h1, h2, h3, h4, new, h5, fun regs m ⟨i, hi⟩ => ?_⟩
  obtain ⟨-, -, -, -, new', h5', h6'⟩ := h i fs ms a fs' ms' hr
  have : new' = new := by
    rw [h5] at h5'
    have := congrArg Array.toList h5'
    simpa using this.symm
  subst this
  exact (h6' regs m hi).mono fun s hs => ⟨i, hs⟩

theorem Triple.throwM_bind {α β : Type} {e : String} {f : α → GenM β}
    {P : Nat → Regs → MemoryState → Prop} {Q : β → Nat → Regs → MemoryState → Prop} :
    Triple ctx T call (throwM e >>= f) P Q := by
  intro fs ms a fs' ms' h; cases h

theorem evalLet_ctor {Pg : IProg} {kf : Nat} {ρ : IEnv} {i : CtorInfo}
    {args : Array (Arg .impure)} {w : IVal} (h : evalLet Pg kf ρ (.ctor i args) = .ok w) :
    ∃ vs, argVals ρ args = .ok vs ∧ vs.length = i.size ∧ w = .ctor i vs [] := by
  match kf, h with
  | 0, h => simp [evalLet] at h
  | kf + 1, h =>
    simp only [evalLet] at h
    cases ha : argVals ρ args with
    | stuck => rw [ha] at h; cases h
    | timeout => rw [ha] at h; cases h
    | ok vs =>
      rw [ha] at h
      change (if vs.length == i.size then Res.ok (IVal.ctor i vs []) else Res.stuck) = _ at h
      by_cases hl : vs.length = i.size
      · simp only [hl, beq_self_eq_true, ite_true] at h; cases h; exact ⟨vs, rfl, hl, rfl⟩
      · simp only [beq_iff_eq, hl, ite_false] at h; cases h

/-- The state of the field loop, with the allocation and the header store that produced it. -/
def CtorLoop (R : RtCtx) (env : Compiler.Env) (ρ : IEnv) (i : CtorInfo)
    (args : Array (Arg .impure)) (w : IVal) (n₀ : Nat) (regs₀ : Regs) (m₀ : MemoryState)
    (p : String) (k : Nat) : Nat → Regs → MemoryState → Prop :=
  fun n regs m => ∃ X : List IVal × Pointer × MemoryState × MemoryState,
    HeapInv m₀ ∧ w = .ctor i X.1 [] ∧ X.1.length = i.size ∧
    AllocAt m₀ (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat X.2.2.2 X.2.1 ∧
    X.2.2.2.llvmStore X.2.1 (cInt 64 (headerWord i.cidx i.size)) = .ok X.2.2.1 ∧
    FieldInv R env ρ args X.1 n₀ regs₀ m₀ X.2.2.1 p X.2.1 k n regs m

/-- `let x := ctor i ys` for a constructor with fields, at an object binder., for every allocator meeting `AllocSpecN` -/
theorem sim_ctor_fieldsN {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {i : CtorInfo}
    {args : Array (Arg .impure)} (hA : AllocSpecN (call (sym "pg_alloc")))
    (hobj : ∀ k (hk : k < args.size), ObjArg env args[k]) (htag : i.cidx < 256) (hsz : i.size < 256)
    (hb : ctorBytes i.size i.usize i.ssize < 2 ^ 64)
    (hne : (i.size == 0 && i.usize == 0 && i.ssize == 0) = false)
    (hpl : CtorPlain R i := by exact NoKinds.plain _) :
    Triple ctx T call (genLet env (.ctor i args) .obj)
      (fun n regs m => SemPre R Pg kf ρ env (.ctor i args) w n₀ regs₀ m₀ n regs m ∧
        NamesBelow env n₀ ∧ RhoFC ρ)
      (LetPost R n₀ regs₀ m₀ .obj w) := by
  simp only [genLet]
  by_cases hsz' : args.size = i.size
  · have hc : (args.size != i.size) = false := by simp [hsz']
    simp only [hc, Bool.false_eq_true, ite_false, hne, coerce]
    refine Triple.bind (Triple.conseq (allocObj_specN hA hb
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
      rw [hm₂]
      have ho2 := (MemoryState.llvmStore_objects hm₂).1
      refine OkOrFail.ok ⟨(vs, P, m₂, m₁), hinv, rfl, hvl, ha, hm₂, by omega,
        oldName_new digitFree_o |>.mono (by omega), ?_, ?_, hvs, hnb, hfc, hargs,
        (hlive.congr ho2).sub (Nat.le_refl _) (by dsimp only; unfold ctorObjOff; omega),
        by dsimp only; omega,
        [], rfl, fun j h1 => absurd h1 (by simp), rfl⟩
      · have hne' : nm "o" (n + 1) ≠ nm "c" (n + 2) := fun he => by
          have := fresh_ne digitFree_o digitFree_c he; omega
        rw [Regs.set_other _ _ hne', Regs.set_same]
      · exact ((AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans
          (AgreeBelow.set digitFree_o (by omega) _)).trans (AgreeBelow.set digitFree_c (by omega) _)
    · refine Triple.bind (Triple.forRange (CtorLoop R env ρ i args w n₀ regs₀ m₀ p) args.size _
        fun k hk => ?_) fun _ => ?_
      · refine Triple.conseq (Triple.exists (ι := List IVal × Pointer × MemoryState × MemoryState)
          (P := fun X n regs m => (HeapInv m₀ ∧ w = .ctor i X.1 [] ∧ X.1.length = i.size ∧
            AllocAt m₀ (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat X.2.2.2 X.2.1 ∧
            X.2.2.2.llvmStore X.2.1 (cInt 64 (headerWord i.cidx i.size)) = .ok X.2.2.1) ∧
            FieldInv R env ρ args X.1 n₀ regs₀ m₀ X.2.2.1 p X.2.1 k n regs m)
          (Q := fun X r n regs m => (HeapInv m₀ ∧ w = .ctor i X.1 [] ∧ X.1.length = i.size ∧
            AllocAt m₀ (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat X.2.2.2 X.2.1 ∧
            X.2.2.2.llvmStore X.2.1 (cInt 64 (headerWord i.cidx i.size)) = .ok X.2.2.1) ∧
            (r = .yield PUnit.unit ∧
              FieldInv R env ρ args X.1 n₀ regs₀ m₀ X.2.2.1 p X.2.1 (k + 1) n regs m))
          fun X => Triple.conseq (Triple.frame _ (fieldBody_spec (R := R) (env := env) (ρ := ρ)
              (args := args) (vs := X.1) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₀) (mh := X.2.2.1)
              (p := p) (P := X.2.1) hobj k hk.upper))
            (fun n r m h => ⟨h.2, h.1⟩) (fun _ _ _ _ h => ⟨h.2, h.1⟩)) ?_ ?_
        · rintro n r m ⟨X, h1, h2, h3, h4, h5, h6⟩
          exact ⟨X, ⟨h1, h2, h3, h4, h5⟩, h6⟩
        · rintro a n r m ⟨X, ⟨h1, h2, h3, h4, h5⟩, rfl, h6⟩
          exact ⟨rfl, X, h1, h2, h3, h4, h5, h6⟩
      · refine Triple.conseq (Triple.pure p _) ?_ (fun _ _ _ _ h => h)
        rintro n regs m ⟨⟨vs, P, mh, m₁⟩, hinv, rfl, hvl, ha, hh, hn0, hp, hpP, hag0, -, -, -, -, -,
          -, qs, hqs, hqrel, hsw⟩
        simp only [cInt, bitVec_ofInt_natCast] at hh
        obtain ⟨hext, hinv', hrel⟩ := alloc_ctor_specAt hinv htag hsz hb hvl (by omega)
          (fun k h1 h2 => hqrel k h2 h1) ha hh hsw (ctorHasFields_of_ne hne) hpl
        exact ⟨hn0, hp, hag0, hext, hinv', _, hpP, hrel⟩
  · have hc : (args.size != i.size) = true := by simp [hsz']
    simp only [hc, ite_true]
    exact Triple.throwM_bind

/-- `let x := ctor i ys` for a constructor with fields, at an object binder. -/
theorem sim_ctor_fields {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {i : CtorInfo}
    {args : Array (Arg .impure)} (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hobj : ∀ k (hk : k < args.size), ObjArg env args[k]) (htag : i.cidx < 256) (hsz : i.size < 256)
    (hb : ctorBytes i.size i.usize i.ssize < 2 ^ 64)
    (hne : (i.size == 0 && i.usize == 0 && i.ssize == 0) = false)
    (hpl : CtorPlain R i := by exact NoKinds.plain _) :
    Triple ctx T call (genLet env (.ctor i args) .obj)
      (fun n regs m => SemPre R Pg kf ρ env (.ctor i args) w n₀ regs₀ m₀ n regs m ∧
        NamesBelow env n₀ ∧ RhoFC ρ)
      (LetPost R n₀ regs₀ m₀ .obj w) :=
  sim_ctor_fieldsN (allocSpecN_of_eq hcall) hobj htag hsz hb hne hpl

end PureVeir.Proof
