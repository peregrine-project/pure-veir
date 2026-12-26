module

public import PureVeir.Proof.DivCases.RCD
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# `let` of a partial application in the divergence simulation

pure-veir's `sim_papN` (`SimPap.lean`) as a strong triple (`sim_papNS`): the allocation of the
closure object returns or diverges or fails at the call of `pg_alloc`; the header and the captured
arguments are stored. The `addressof` of the closure's code is a model operation that fails on a
missing global, and so does VeIR's: the triple admits that failure (`CallFails` of an
`addressof`, the divergence development), and no clause on the globals is needed. Then the case lemma
`sim_div_case_letPap`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- The global of a symbol stays after an allocation and a store. -/
theorem pointerToGlobal_allocAt_store {m m1 m2 : MemoryState} {n : Nat} {P p : Pointer}
    {v : RuntimeValue} {s : ByteArray} {fp : Pointer} (ha : AllocAt m n m1 P)
    (hs : m1.llvmStore p v = .ok m2) (h : m.pointerToGlobal s = some fp) :
    m2.pointerToGlobal s = some fp := by
  obtain ⟨ho, hg, -, -⟩ := MemoryState.llvmStore_objects hs
  obtain ⟨rfl, -⟩ := ha
  unfold MemoryState.pointerToGlobal at h ⊢
  rw [ho, hg]
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨i, hi, o, hoi, he⟩ := h
  have hlt : i < m.objects.size := (Array.getElem?_eq_some_iff.mp hoi).1
  exact ⟨i, hi, o, by rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]; exact hoi, he⟩

theorem TripleS.of_run {g : GenM Unit} {c : Nat} {ops : Nat → List MOp}
    (hrun : ∀ fs ms, g ctx fs ms =
      .ok (((), { fs with next := fs.next + c, ops := fs.ops ++ (ops fs.next).toArray }), ms))
    (P : Nat → Regs → MemoryState → Prop) (Q : Unit → Nat → Regs → MemoryState → Prop)
    (h : ∀ n r m, P n r m → ∃ s, execOps T call (ops n) (r, m) = .ok s ∧ Q () (n + c) s.1 s.2) :
    TripleS ctx T call g P Q := by
  intro fs ms a fs' ms' hr
  rw [hrun] at hr; cases hr
  refine ⟨rfl, rfl, rfl, by simp, ops fs.next, rfl, fun regs m hp => ?_⟩
  obtain ⟨s, he, hq⟩ := h _ _ _ hp
  exact RunsC.of_ok he hq

/-- `TripleS.of_run` for operations that return or fail at an operation of `CallFails`
(`RunsC`). -/
theorem TripleS.of_runC {g : GenM Unit} {c : Nat} {ops : Nat → List MOp}
    (hrun : ∀ fs ms, g ctx fs ms =
      .ok (((), { fs with next := fs.next + c, ops := fs.ops ++ (ops fs.next).toArray }), ms))
    (P : Nat → Regs → MemoryState → Prop) (Q : Unit → Nat → Regs → MemoryState → Prop)
    (h : ∀ n r m, P n r m → RunsC T call (ops n) (r, m) fun s => Q () (n + c) s.1 s.2) :
    TripleS ctx T call g P Q := by
  intro fs ms a fs' ms' hr
  rw [hrun] at hr; cases hr
  exact ⟨rfl, rfl, rfl, by simp, ops fs.next, rfl, fun regs m hp => h _ _ _ hp⟩

theorem cloStepS {R : RtCtx} {env : Compiler.Env} {ρ : IEnv} {args : Array (Arg .impure)}
    {vs : List IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ mh : MemoryState} {p : String} {P : Pointer}
    {k : Nat} (hk : k < args.size) {n n' : Nat} {regs regs' : Regs} {m : MemoryState}
    {an : String} {q : Pointer}
    (hI : CloInv R env ρ args vs n₀ regs₀ m₀ mh p P k n regs m) (hnn : n ≤ n')
    (hag : AgreeBelow n regs regs') (han : OldName n' an)
    (hq : regs' an = some (.addr (.val q)))
    (hrel : ∀ h : k < vs.length, RObj R m₀ vs[k] q.address.toNat) :
    ∃ P', regs' p = some (.addr (.val P')) ∧ ∃ val,
      (regs'.set (nm "a" n') (.addr (.val (gepPtr P' (cloObjOff k))))) an = some val ∧
      ∃ m', m.llvmStore (gepPtr P' (cloObjOff k)) val = .ok m' ∧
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
    rw [show P.address.toNat + cloObjOff 0 + 8 * k = P.address.toNat + cloObjOff k by
      unfold cloObjOff; omega]
    exact hm'


/-- One iteration of the loop over the captured arguments. -/
theorem cloBody_specS {R : RtCtx} {env : Compiler.Env} {ρ : IEnv} {args : Array (Arg .impure)}
    {vs : List IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ mh : MemoryState} {p : String} {P : Pointer}
    (hobj : ∀ k (hk : k < args.size), ObjArg env args[k]) (k : Nat) (hk : k < args.size) :
    TripleS ctx T call (do
        let a ← argAs env args[k] .obj
        storeAt a .ptr p (cloObjOff k)
        pure (ForInStep.yield PUnit.unit))
      (CloInv R env ρ args vs n₀ regs₀ m₀ mh p P k)
      (fun r n regs m => r = .yield PUnit.unit ∧
        CloInv R env ρ args vs n₀ regs₀ m₀ mh p P (k + 1) n regs m) := by
  refine TripleS.conseq (TripleS.bind (argAs_specS (hobj k hk) _) fun a =>
    TripleS.bind (storeAt_specS (by unfold cloObjOff; omega) _) fun _ =>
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
      exact cloStepS hk hI (Nat.le_refl _) (AgreeBelow.refl _ _) (hold.mono hn0)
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
    refine cloStepS hk hI (by omega)
      ((AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _))
      (oldName_new digitFree_v) (Regs.set_same _ _ _) (fun _ => ?_)
    rw [hv]
    show RObj R m₀ .erased (ptrAt (boxWord 0)).address.toNat
    rw [ptrAt_address (by decide), RObj]



theorem papHead_specS {R : RtCtx} {env : Compiler.Env} {ρ : IEnv} {f : Name}
    {args : Array (Arg .impure)} {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {p s : String}
    (hclo : R.cloSym f = sym s) (har : R.arity f < 2 ^ 16) :
    TripleS ctx T call (papHead p s (R.arity f) args.size)
      (fun n r m => PapAlloc R env ρ f args w n₀ regs₀ m₀ p n r m)
      (fun _ => PapLoop R env ρ f args w n₀ regs₀ m₀ p 0) := by
  refine TripleS.of_runC (papHead_run p s (R.arity f) args.size) _ _ ?_
  rintro n regs m ⟨vs, P, m1, hinv, hw, hvl, hlt, hargs, hres, ha, hh, hp, hold, hn0, hag0, hvs, hnb,
    hfc⟩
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
  rcases hfp : m.pointerToGlobal (sym s) with _ | fp
  · exact .inl hfp
  obtain ⟨s', he, hq⟩ : ∃ s', execOps T call (papHeadOps p s (R.arity f) args.size n) (regs, m) =
      .ok s' ∧ PapLoop R env ρ f args w n₀ regs₀ m₀ p 0 (n + 6) s'.1 s'.2 := by
    have hex := papHead_exec (T := T) (call := call) (ar := R.arity f) (nf := args.size) hp hold hfp
    have h8 : P.address.toNat + 8 < 2 ^ 64 := by unfold cloObjOff at hlt64; omega
    have h16 : P.address.toNat + 16 < 2 ^ 64 := by unfold cloObjOff at hlt64; omega
    have h18 : P.address.toNat + 18 < 2 ^ 64 := by unfold cloObjOff at hlt64; omega
    rw [gepPtr_eq h8, gepPtr_eq h16, gepPtr_eq h18] at hex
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
    simp only [cInt] at hex
    rw [hm3, Interp.bind_ok, hm4, Interp.bind_ok, hmh, Interp.bind_ok] at hex
    refine ⟨_, hex, ⟨vs, P, fp, m1, m, m3, m4, mh⟩, ⟨hinv, hw, hvl, hlt, hres, ha, hh, by rw [hclo]; exact hfp,
      hm3, by rw [← bitVec_ofInt_natCast]; exact hm4, by rw [← bitVec_ofInt_natCast]; exact hmh⟩, ?_⟩
    have hagP : AgreeBelow n regs (papRegs regs n P fp (R.arity f) args.size) :=
      (((((AgreeBelow.set digitFree_f' (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_a (by omega) _)).trans
        (AgreeBelow.set digitFree_c (by omega) _)).trans (AgreeBelow.set digitFree_a (by omega) _)).trans
        (AgreeBelow.set digitFree_c (by omega) _)).trans (AgreeBelow.set digitFree_a (by omega) _)
    exact ⟨show n₀ ≤ n + 6 by omega, hold.mono (by omega), (hagP p hold).trans hp,
      hag0.trans (hagP.mono hn0), hvs, hnb, hfc, hargs, hliveh,
      show 0 < P.address.toNat by omega, [], rfl, fun j h1 => absurd h1 (by simp), rfl⟩
  exact RunsC.of_ok he hq

/-- `let x := pap f ys` at an object binder: the closure object realises `pap f vs`., for every allocator meeting `AllocSpecN` -/
theorem sim_papNS {callT : CallOracle}
    (hle : ∀ vs m, call (sym "pg_alloc") vs m = .ub none ∨
      call (sym "pg_alloc") vs m = callT (sym "pg_alloc") vs m) {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {f : Name}
    {args : Array (Arg .impure)} {d : Decl .impure}
    (hA : AllocSpecN (callT (sym "pg_alloc")))
    (hobj : ∀ k (hk : k < args.size), ObjArg env args[k]) (hctx : ctx.prog = Pg)
    (hsig : ObjSig Pg f d) (hclo : R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (hRf : R.arity f = d.params.size) (har : R.arity f < 2 ^ 16) :
    TripleS ctx T call (genLet env (.pap f args) .obj)
      (fun n regs m => SemPre R Pg kf ρ env (.pap f args) w n₀ regs₀ m₀ n regs m ∧
        NamesBelow env n₀ ∧ RhoFC ρ ∧
        (∀ fp, m₀.pointerToGlobal (R.cloSym f) = some fp → m₀.globalAt? fp = some (R.cloSym f)))
      (LetPost R n₀ regs₀ m₀ .obj w) := by
  simp only [genLet]
  refine TripleS.bind_det (sigOf_run hctx hsig) ?_
  dsimp only
  split
  · exact TripleS.throwM_bind
  · rename_i hge
    have hlt' : args.size < d.params.size := by simp at hge; omega
    have hadd : ∀ (g : Name) (Q : Unit → Nat → Regs → MemoryState → Prop),
        TripleS ctx T call (addRef g) (Q ()) Q := fun g Q => by unfold addRef; exact TripleS.modifyMod _ Q
    have haddc : ∀ (g : Name) (Q : Unit → Nat → Regs → MemoryState → Prop),
        TripleS ctx T call (addClo g) (Q ()) Q := fun g Q => by unfold addClo; exact TripleS.modifyMod _ Q
    refine TripleS.bind (hadd f (fun _ => _)) fun _ => TripleS.bind (haddc f (fun _ => _)) fun _ => ?_
    refine TripleS.bind (TripleS.conseq (allocObj_specNS hle hA (by unfold cloObjOff; omega)
      (fun p n r m => PapAlloc R env ρ f args w n₀ regs₀ m₀ p n r m)) ?_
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
      refine ⟨_, hm₂, ⟨vs, P, m₁, hinv, rfl, hvl, hvlt, hargs, hres, ha, hm₂, ?_,
        oldName_new digitFree_o |>.mono (by omega), by omega, ?_, hvs, hnb, hfc⟩⟩
      · have hne' : nm "o" (n + 1) ≠ nm "c" (n + 2) := fun he => by
          have := fresh_ne digitFree_o digitFree_c he; omega
        rw [Regs.set_other _ _ hne', Regs.set_same]
      · exact ((AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans
          (AgreeBelow.set digitFree_o (by omega) _)).trans (AgreeBelow.set digitFree_c (by omega) _)
    · have hlen : (d.params.toList.map fun _ => RTy.obj).length = R.arity f := by simp [hRf]
      have key : TripleS ctx T call
          (papHead p (mangle (nameStr f) ++ "._clo") (d.params.toList.map fun _ => RTy.obj).length args.size >>=
            fun _ => (forIn' [:args.size] PUnit.unit (fun k h _ => do
              let a ← argAs env args[k] .obj
              storeAt a .ptr p (cloObjOff k)
              pure (ForInStep.yield PUnit.unit)) >>= fun _ => coerce p .obj .obj))
          (fun n r m => PapAlloc R env ρ f args w n₀ regs₀ m₀ p n r m) (LetPost R n₀ regs₀ m₀ .obj w) := by
        rw [hlen]
        refine TripleS.bind (papHead_specS hclo har) fun _ => ?_
        refine TripleS.bind (TripleS.forRange (PapLoop R env ρ f args w n₀ regs₀ m₀ p) args.size _
          fun k hk => ?_) fun _ => ?_
        · refine TripleS.conseq (TripleS.exists (ι := PapHead)
            (P := fun X n regs m => PapFacts R f args w m₀ X ∧
              CloInv R env ρ args X.vs n₀ regs₀ m₀ X.mh p X.P k n regs m)
            (Q := fun X r n regs m => PapFacts R f args w m₀ X ∧ (r = .yield PUnit.unit ∧
              CloInv R env ρ args X.vs n₀ regs₀ m₀ X.mh p X.P (k + 1) n regs m))
            fun X => TripleS.conseq (TripleS.frame _ (cloBody_specS (R := R) (env := env) (ρ := ρ)
                (args := args) (vs := X.vs) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₀) (mh := X.mh)
                (p := p) (P := X.P) hobj k hk.upper))
              (fun n r m h => ⟨h.2, h.1⟩) (fun _ _ _ _ h => ⟨h.2, h.1⟩)) ?_ ?_
          · rintro n r m ⟨X, h1, h2⟩; exact ⟨X, h1, h2⟩
          · rintro a n r m ⟨X, h1, rfl, h2⟩; exact ⟨rfl, X, h1, h2⟩
        · simp only [coerce]
          refine TripleS.conseq (TripleS.pure p _) ?_ (fun _ _ _ _ h => h)
          rintro n regs m ⟨X, ⟨hinv, rfl, hvl, hlt, hres, ha, hh, hfp, h3, h4, h5⟩, hn0, hp, hpP, hag0,
            -, -, -, -, -, -, qs, hqs, hqrel, hsw⟩
          simp only [cInt, bitVec_ofInt_natCast] at hh
          rw [← hqs] at ha h5
          obtain ⟨hext, hinv', hrel⟩ := alloc_pap_specAt hinv hres har (by rw [hvl, hqs])
            (by omega) (fun k h1 h2 => hqrel k h2 h1) hlt ha hh hfp h3 h4 h5 hsw
          exact ⟨hn0, hp, hag0, hext, hinv', _, hpP, hrel⟩
      simp only [papHead, bind_assoc] at key
      exact key

/-! ## The case lemma -/

variable {rcOn : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {sl : Option (Name × List RTy)} {rt : RTy}
  {m₀ : MemoryState} {Δ : FVarId → Option (List RTy)} {Γ : Ctx}

/-- **`let x := pap f ys` at an object binder that does not end**: the closure object, then the
continuation. -/
theorem sim_div_case_letPap (H : CfgHypD rcOn ctx T call R Pg sl rt m₀) {d : LetDecl .impure}
    {k : Code .impure} {f : Name} {args : Array (Arg .impure)} {dd : Decl .impure}
    (hval : d.value = .pap f args) (hsig : ObjSig Pg f dd) (_hlt : args.size < dd.params.size)
    (hla : LetArgsOK Γ d.value) (hty : rtyOf d.type = .ok .obj) (hΓx : Γ d.fvarId = some .obj)
    (ih : CfgSimD ctx T call R Pg m₀ Δ Γ k) : CfgSimD ctx T call R Pg m₀ Δ Γ (.let d k) := by
  obtain ⟨callT, hle, hfwd, -, -, -⟩ := H
  have hf0 := hfwd 0
  have hRf : R.arity f = dd.params.size := by
    apply hf0.arity; obtain ⟨hd, -⟩ := hsig; simp [IProg.arity?, hd]
  refine sim_div_case_let_term (by rw [hval]; simp) hty hΓx
    (fun env ρ kf v n₀ regs₀ m₁ hobj => ?_) (fun ρ => ?_) ih
  · have hla' := hla; rw [hval] at hla'
    have hlet := sim_papNS (ctx := ctx) (T := T) (call := call)
      (fun vs m => hle _ vs m (.inl rfl)) (R := R) (Pg := Pg) (kf := kf)
      (ρ := fcEnv ρ) (env := env) (w := v) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₁) (d := dd)
      hf0.alloc (fun k hk => hobj.objArg (hla' _ (Array.getElem_mem_toList _))) hf0.prog hsig
      (hf0.clo f dd hsig) hRf (hf0.ar16 f dd hsig)
    rw [← hval] at hlet
    refine TripleS.conseq hlet ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨-, -, hnb, hext, hsem⟩
    obtain ⟨-, -, rfl, -⟩ := id hsem
    exact ⟨hsem, hsem.1 ▸ hnb, fcEnv_rhoFC ρ, hf0.papMem f dd hsig m hext⟩
  · apply evalLet_ne_div_of_one
    rw [hval]
    intro h
    simp only [evalLet] at h
    rcases res_bind_timeoutP.1 h with h | ⟨_, -, h⟩
    · exact argVals_ne_timeoutP _ _ h
    · revert h; split <;> (try split) <;> simp

end PureVeir.Proof
