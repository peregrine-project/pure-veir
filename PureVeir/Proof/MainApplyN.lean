module

public import PureVeir.Proof.ApplyNAgree

/-!
# The main theorem for the protocol `applyN`

The Lean-runtime `pure_veir_correct2SR` for modules compiled with `applyN := true`
(`pure_veir_correctNSR`): the model `knotCallNSE` runs the emitted declarations (compiled under
`applyN`), their companions and the emitted builtins, the models of `pg_apply_n` and of the
wrappers `pg_apply_w<j>` (`j ∈ ws`), and VeIR's interpretation of the module at the runtime entry
points. The hypotheses are those of `pure_veir_correct2SR` with the name check `namesN` added, the
shapes of the parsed `pg_apply_n` and of the parsed wrappers against `applyNFnLit` and
`applyWrapLit j` (`Bool`s) in place of those of `pg_apply_1`, and `RuntimeSpec` as the only
hypothesis on the runtime.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- A name that is none of the symbols of the protocol, as a check. -/
def notProt (s : String) : Bool :=
  decide (s ≠ "pg_alloc") && decide (s ≠ "pg_apply_n") && decide (s.toList.take 10 ≠ "pg_apply_w".toList)

theorem notProt_sound {s : String} (h : notProt s = true) : ApplyNFree s := by
  simp only [notProt, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, ne_wrap_of_take h.2⟩

theorem cloNot_of {s : String} (h : ApplyNFree s) :
    sym s ≠ sym "pg_alloc" ∧ sym s ≠ sym "pg_apply_n" ∧ ¬ ∃ j, 0 < j ∧ sym s = sym (applyWrapName j) :=
  ⟨sym_ne h.1, sym_ne h.2.1, fun ⟨j, _, hj⟩ => h.2.2 j (sym_inj hj)⟩

/-- The names of a program for the protocol `applyN`: no declaration, companion, builtin or
    companion of a builtin has the symbol `pg_alloc`, `pg_apply_n` or `pg_apply_w…`. -/
def namesN (ds : List (Decl .impure)) : Bool :=
  ds.all (fun d => notProt (mangle (nameStr d.name)) && notProt (mangle (nameStr d.name) ++ "._clo")) &&
  specPrims.all (fun g => notProt (mangle (nameStr g)) && notProt (mangle (nameStr g) ++ "._clo"))

/-- The knot's functions for the protocol `applyN`, from the checks. -/
theorem knotLinkedN_ds {ds : List (Decl .impure)} {ns cs ps : List Name}
    {widths : List ((Name × Nat) × Nat)} {N : NatRep} (hrt : PlatformSpec ps)
    (hfrag : InFragment (rtOfP ds widths) (IProg.ofDeclsP ds) ds = true)
    (hnames : namesP2 ds = true) (hnN : namesN ds = true) (hcs : closB ds cs = true) :
    KnotLinkedN (rtOfP ds widths N) (IProg.ofDeclsP ds) (fns2P (IProg.ofDeclsP ds) ds ns cs ps true) := by
  simp only [namesN, Bool.and_eq_true, List.all_eq_true] at hnN
  obtain ⟨hnNd, hnNp⟩ := hnN
  simp only [namesP2, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hnames
  obtain ⟨⟨⟨⟨⟨hnB, hnu⟩, hnd⟩, hsp⟩, hrd⟩, hrp⟩ := hnames
  have hnB' := hnB
  simp only [namesB2, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hnB'
  obtain ⟨hnd2, hall⟩ := hnB'
  rw [List.nodup_append] at hnd2
  obtain ⟨hndA, hndB, hdisj⟩ := hnd2
  -- the emitted builtin found by a symbol `mangle (nameStr g)` of a builtin `g` is `g`'s
  have hprimfind : ∀ (g : Name) (fn : MFunc), g ∈ specPrims →
      (primFns ps).find? (fun fn => sym fn.name == sym (mangle (nameStr g))) = some fn →
      g ∈ ps ∧ primLit g = some fn := by
    intro g fn hg hf
    obtain ⟨hmem, hp⟩ := find?_some_mem hf
    simp only [beq_iff_eq] at hp
    obtain ⟨g', hgp, hg'⟩ := mem_primFns hmem
    have hn := (primLit_name hg').symm.trans (sym_inj hp)
    have := nodup_map_inj hnd (primLit_mem hg') hg hn
    subst this; exact ⟨hgp, hg'⟩
  -- no emitted builtin has a symbol other than that of its builtin
  have hprimname : ∀ (s : String), (∀ g ∈ specPrims, s ≠ mangle (nameStr g)) →
      (primFns ps).find? (fun fn => sym fn.name == sym s) = none := by
    intro s hs
    rw [List.find?_eq_none]
    intro fn hfn hp
    simp only [beq_iff_eq] at hp
    obtain ⟨g', -, hg'⟩ := mem_primFns hfn
    exact hs g' (primLit_mem hg') ((primLit_name hg').symm.trans (sym_inj hp)).symm
  have hrclo : ∀ f, (rtOfP ds widths N).cloSym f = sym (mangle (nameStr f) ++ "._clo") := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- find
    intro g d fn hd hfn
    obtain ⟨hmem, rfl⟩ := IProg.ofDeclsP_decl hd
    rcases find?_append_some hfn with h0 | ⟨-, h2⟩
    · obtain ⟨hfm, hp⟩ := find?_some_mem h0
      simp only [beq_iff_eq] at hp
      have hname := sym_inj hp
      rcases List.mem_append.mp hfm with h1 | h1
      · obtain ⟨d', hd', ms', hc⟩ := mem_declFns h1
        have hn : mangle (nameStr d'.name) = mangle (nameStr d.name) := by
          rw [← compileDecl_name hc]; exact hname
        have hdd : d' = d := nodup_map_inj hndA hd' hmem hn
        subst hdd
        exact ⟨rfl, DeclOK.congrW (R := rtOfP ds widths) (R' := rtOfP ds widths N) rfl (InFragment.sound hfrag d' hmem), {}, ms', hc⟩
      · obtain ⟨d', hd', dd, -, ms', hc⟩ := mem_cloFns hcs h1
        exfalso
        refine hdisj (mangle (nameStr d.name)) (List.mem_map_of_mem hmem)
          (mangle (nameStr d'.name) ++ "._clo") (List.mem_map.mpr ⟨d', hd', rfl⟩) ?_
        rw [← hname, compileClo_name hc]
    · rw [hprimname _ (fun g hg => (hsp g hg).2 d hmem |>.1.1.1)] at h2; cases h2
  · -- clo
    intro f fn hdp hfn
    rw [hrclo] at hfn
    rcases find?_append_some hfn with h0 | ⟨-, h2⟩
    · obtain ⟨hfm, hp⟩ := find?_some_mem h0
      simp only [beq_iff_eq] at hp
      have hname := sym_inj hp
      rcases hdp with ⟨d, hd⟩ | hpr
      · obtain ⟨hmem, rfl⟩ := IProg.ofDeclsP_decl hd
        rcases List.mem_append.mp hfm with h1 | h1
        · obtain ⟨d', hd', ms', hc⟩ := mem_declFns h1
          exfalso
          refine hdisj (mangle (nameStr d'.name)) (List.mem_map_of_mem hd')
            (mangle (nameStr d.name) ++ "._clo") (List.mem_map.mpr ⟨d, hmem, rfl⟩) ?_
          rw [← hname, compileDecl_name hc]
        · obtain ⟨d', hd', dd, hdd, ms', hc⟩ := mem_cloFns hcs h1
          have hn : mangle (nameStr d'.name) ++ "._clo" = mangle (nameStr d.name) ++ "._clo" := by
            rw [← compileClo_name hc]; exact hname
          have he : d' = d :=
            nodup_map_inj (f := fun d => mangle (nameStr d.name) ++ "._clo") hndB hd' hmem hn
          subst he
          have hsig := objSigB_sound hdd
          have : dd = d' := by
            have h2 := hsig.1; rw [hd] at h2; exact (Option.some.inj h2).symm
          subst this
          exact ⟨_, hd, hsig, {}, ms', hc⟩
      · exfalso
        have hg : f ∈ specPrims := by
          simp only [IProg.ofDeclsP, primsP] at hpr
          split at hpr
          · rename_i h; simpa using h
          · cases hpr
        rcases List.mem_append.mp hfm with h1 | h1
        · obtain ⟨d', hd', ms', hc⟩ := mem_declFns h1
          exact (hsp f hg).2 d' hd' |>.1.2 (by rw [← compileDecl_name hc]; exact hname)
        · obtain ⟨d', hd', dd, hdd, ms', hc⟩ := mem_cloFns hcs h1
          exact (hsp f hg).2 d' hd' |>.2 (by rw [← compileClo_name hc]; exact hname)
    · rcases hdp with ⟨d, hd⟩ | hpr
      · obtain ⟨hmem, rfl⟩ := IProg.ofDeclsP_decl hd
        rw [hprimname _ (fun g hg => fun h => (hsp g hg).2 d hmem |>.1.1.2 h)] at h2; cases h2
      · exfalso
        have hg : f ∈ specPrims := by
          simp only [IProg.ofDeclsP, primsP] at hpr
          split at hpr
          · rename_i h; simpa using h
          · cases hpr
        rw [hprimname _ (fun g' hg' h => (hsp f hg).1.2 g' hg' h.symm)] at h2; cases h2
  · -- notAlloc
    intro g d hd
    obtain ⟨hmem, rfl⟩ := IProg.ofDeclsP_decl hd
    exact notProt_sound (hnNd d hmem).1
  · -- cloNot
    intro f hdp
    rw [hrclo]
    rcases hdp with ⟨d, hd⟩ | hpr
    · obtain ⟨hmem, rfl⟩ := IProg.ofDeclsP_decl hd
      exact cloNot_of (notProt_sound (hnNd d hmem).2)
    · have hg : f ∈ specPrims := by
        simp only [IProg.ofDeclsP, primsP] at hpr
        split at hpr
        · rename_i h; simpa using h
        · cases hpr
      exact cloNot_of (notProt_sound (hnNp f hg).2)
  · -- notUnsupported
    intro fn hfn
    rcases List.mem_append.mp hfn with h | h
    · rcases List.mem_append.mp h with h1 | h1
      · obtain ⟨d', hd', ms', hc⟩ := mem_declFns h1
        rw [compileDecl_name hc]; exact (hnu d' hd').1
      · obtain ⟨d', hd', dd, -, ms', hc⟩ := mem_cloFns hcs h1
        rw [compileClo_name hc]; exact (hnu d' hd').2
    · obtain ⟨g', -, hg'⟩ := mem_primFns h
      rw [primLit_name hg']; exact (hsp g' (primLit_mem hg')).1.1.1.1.2
  · -- notRt
    intro fn hfn
    rcases List.mem_append.mp hfn with h | h
    · rcases List.mem_append.mp h with h1 | h1
      · obtain ⟨d', hd', ms', hc⟩ := mem_declFns h1
        rw [compileDecl_name hc]; exact (hrd d' hd').1
      · obtain ⟨d', hd', dd, -, ms', hc⟩ := mem_cloFns hcs h1
        rw [compileClo_name hc]; exact (hrd d' hd').2
    · obtain ⟨g', -, hg'⟩ := mem_primFns h
      rw [primLit_name hg']; exact (hrp g' (primLit_mem hg')).1
  · -- notWrap
    intro fn hfn j
    rcases List.mem_append.mp hfn with h | h
    · rcases List.mem_append.mp h with h1 | h1
      · obtain ⟨d', hd', ms', hc⟩ := mem_declFns h1
        rw [compileDecl_name hc]; exact (notProt_sound (hnNd d' hd').1).2.2 j
      · obtain ⟨d', hd', dd, -, ms', hc⟩ := mem_cloFns hcs h1
        rw [compileClo_name hc]; exact (notProt_sound (hnNd d' hd').2).2.2 j
    · obtain ⟨g', -, hg'⟩ := mem_primFns h
      rw [primLit_name hg']; exact (notProt_sound (hnNp g' (primLit_mem hg')).1).2.2 j
  · -- prim
    intro g pps rt hp
    obtain ⟨hd, hg, hb⟩ := hp
    refine ⟨by simp [IProg.ofDeclsP, primsP, hg], notProt_sound (hnNp g hg).1, fun fn hfn => ?_⟩
    rcases find?_append_some hfn with h0 | ⟨-, h2⟩
    · obtain ⟨hfm, hp⟩ := find?_some_mem h0
      simp only [beq_iff_eq] at hp
      have hname := sym_inj hp
      exfalso
      rcases List.mem_append.mp hfm with h1 | h1
      · obtain ⟨d', hd', ms', hc⟩ := mem_declFns h1
        exact (hsp g hg).2 d' hd' |>.1.1.1 (by rw [← compileDecl_name hc]; exact hname)
      · obtain ⟨d', hd', dd, -, ms', hc⟩ := mem_cloFns hcs h1
        exact (hsp g hg).2 d' hd' |>.1.1.2 (by rw [← compileClo_name hc]; exact hname)
    · have hl := hprimfind g fn hg h2
      obtain ⟨ps', rt', hb', -, hret, hspec⟩ := primSpecs hrt g fn hl.1 hl.2
      rw [hb] at hb'; cases hb'
      exact ⟨hret, fun T => hspec _ T⟩


open Classical in
/-- `knotCallNE` (protocol `applyN`) with the guard `GlobalsOK m ∧ ArgsFitM T fn a`. -/
noncomputable def knotCallNSE (T : MTy → TypeAttr) (E : CallOracle) (fns : List MFunc) (ws : List Nat) :
    Nat → CallOracle
  | 0 => fun s a m => if s = sym "pg_alloc" then pgAlloc a m else .fail none
  | k + 1 => fun s a m =>
    if s = sym "pg_alloc" then pgAlloc a m
    else if s = sym "pg_apply_n" then
      match applyNFnM (knotCallNSE T E fns ws k) (T (.i 16)) (T .ptr) a m with
      | .ok (m', rs) => if RsConform T .ptr rs then .ok (m', rs) else .fail none
      | x => x
    else if h : ∃ j, WrapIn ws s j then
      match applyWrapM (knotCallNSE T E fns ws k) (Classical.choose h) a m with
      | .ok (m', rs) => if RsConform T .ptr rs then .ok (m', rs) else .fail none
      | x => x
    else match fns.find? (fun fn => sym fn.name == s) with
      | some fn =>
        if GlobalsOK m ∧ ArgsFitM T fn a then
          match runFuncCFG T (knotCallNSE T E fns ws k) k fn a m with
          | .ok (m', rs) => if RsConform T fn.ret rs then .ok (m', rs) else .fail none
          | x => x
        else .fail none
      | none => rtCall T E s a m

theorem knotCallNE_eq_NSE {T : MTy → TypeAttr} {ds : List (Decl .impure)}
    {widths : List ((Name × Nat) × Nat)} {N : NatRep} (hsrc : srcProgB ds = true) (E : CallOracle)
    (fns : List MFunc) (ws : List Nat) :
    ∀ k, knotCallNE T (rtOfP ds widths N) (IProg.ofDeclsP ds) E fns ws k = knotCallNSE T E fns ws k
  | 0 => by funext s a m; simp [knotCallNE, knotCallNSE]
  | k + 1 => by
    funext s a m
    have ih := knotCallNE_eq_NSE (T := T) (widths := widths) (N := N) hsrc E fns ws k
    simp only [knotCallNE, knotCallNSE, ih]
    by_cases hs : s = sym "pg_alloc"
    · simp [hs]
    · by_cases hs2 : s = sym "pg_apply_n"
      · subst hs2; simp only [if_neg hs, ite_true]; rfl
      · by_cases hs3 : ∃ j, WrapIn ws s j
        · simp only [hs, hs2, ite_false, dif_pos hs3]; rfl
        · simp only [hs, hs2, ite_false, dif_neg hs3]
          cases hf : fns.find? (fun fn => sym fn.name == s) with
          | none => rfl
          | some fn =>
            have hg := callGuard_iffP (T := T) (widths := widths) (N := N) hsrc fn s a m
            by_cases hc : GlobalsOK m ∧ ArgsFitM T fn a
            · simp only [hc, hg.mpr hc, and_self, ite_true] <;> rfl
            · have hc' : ¬ CallGuard T (rtOfP ds widths N) (IProg.ofDeclsP ds) fn s a m :=
                fun h => hc (hg.mp h)
              simp only [hc, hc', ite_false]


/-- **The main theorem for the protocol `applyN`**, for a program given by its
    declarations with the builtins of `specPrims`, compiled with `applyN := true`, and the model
    `knotCallNSE` run on the emitted declarations, their companions, the emitted builtins `ps`, the
    models of `pg_apply_n` and of the wrappers of the arities `ws`, with VeIR's interpretation of the
    module at the runtime entry points. Hypotheses: those of the Lean-runtime `pure_veir_correct2SR` with
    `namesN`, and the shapes of the parsed `pg_apply_n` and wrappers in place of `pg_apply_1`;
    `RuntimeSpec N (interpretSym M) ps` is the only hypothesis on the runtime. -/
theorem pure_veir_correctNSR {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ds : List (Decl .impure)} {ns cs ps : List Name}
    {widths : List ((Name × Nat) × Nat)} {m₀ : MemoryState}
    (N : NatRep) (hrt : RuntimeSpec N (interpretSym M) ps)
    (hfrag : InFragment (rtOfP ds widths) (IProg.ofDeclsP ds) ds = true)
    (hsrc : srcProgB ds = true)
    (hnames : namesP2 ds = true) (hnN : namesN ds = true) (hcs : closB ds cs = true)
    (har : arB ds = true) {ws : List Nat}
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hsh : shapesB M T (tyOfNP (fns2P (IProg.ofDeclsP ds) ds ns cs ps true) ws)
      (fns2P (IProg.ofDeclsP ds) ds ns cs ps true) = true)
    (hshN : funcShapedA M T tyPtrAll applyNFnLit (vmList M applyNFnLit) (ptrList M applyNFnLit) = true)
    (hshW : ws.all (fun j => funcShapedA M T tyPtrAll (applyWrapLit j) (vmList M (applyWrapLit j))
      (ptrList M (applyWrapLit j))) = true)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT (IProg.ofDeclsP ds) main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl (IProg.ofDeclsP ds) n main = .ok v) :
    (∀ k, OkOrFail (knotCallNSE T (interpretSym M) (fns2P (IProg.ofDeclsP ds) ds ns cs ps true) ws k
        (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths N) r.1 rt v rv) ∧
    (∀ k r, knotCallNSE T (interpretSym M) (fns2P (IProg.ofDeclsP ds) ds ns cs ps true) ws k
        (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths N) r.1 rt v rv) := by
  have e := knotCallNE_eq_NSE (T := T) (widths := widths) (N := N) hsrc (interpretSym M)
    (fns2P (IProg.ofDeclsP ds) ds ns cs ps true) ws
  have hL := knotLinkedN_ds (ns := ns) (widths := widths) (N := N) hrt.toPlatform hfrag hnames hnN hcs
  obtain ⟨sg64, hT64⟩ := hint 64
  have := pure_veir_correctNE (M := M) (m₀ := m₀) (R := rtOfP ds widths N) (ws := ws) hptr hint
    (rtOfP_rar ds widths) (fun _ _ _ => rfl) (rtOfP_arAll har) hL
    (rtNamesOK2_ds hnames).1 (rtNamesOK2_ds hnames).2 hrt.models (shapesB_sound hsh)
    (applyNLink_of_shapes hptr.choose_spec hT64 halloc hshN hshW) halloc hheap hsig h
  simp only [e] at this
  exact this

end PureVeir.Proof
