module

public import PureVeir.Proof.Prim.Table

/-!
# A program with a table: the functions of the entries replace the compiled declarations

The program `ds` is compiled as before. An entry of the user table `tbl` whose name is declared in `ds`
has that declaration as reference body: the module contains `e.impl` in place of the compiled body
(`repl`), and nothing else changes. The builtins stay the entries of `natTable`.

* `extTy tbl`: the result types of the external symbols, those of the runtime and those of the table;
  `extTy_nil`: at the empty table, `rtTy`.
* `TableFits`: the conditions on names and signatures (decidable at a program), and
  `TableFits.calls`, the only semantic one: the reference body computes the meaning `sem`.
* `knotLinkedT_repl`: the link conditions of the program with the table, from those of the program.
* `knotTS`: the model without the relation's context; `correctT_ds`: **the main theorem for a
  program given by its declarations and a table**.
-/

@[expose] public section

namespace PureVeir.Proof.Prim

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## The functions and the external symbols -/

/-- The symbol name of an entry. -/
def Entry.mname (e : Entry) : String := mangle (nameStr e.name)

/-- The function of the module: that of the entry with its name, else the compiled one. -/
def repl (tbl : List Entry) (fn : MFunc) : MFunc :=
  match tbl.find? (fun e => e.mname == fn.name) with
  | some e => e.impl
  | none => fn

/-- The result types of the external symbols of the runtime and of the table. -/
def extTy (tbl : List Entry) (s : ByteArray) : Option MTy :=
  ((rtExterns ++ tbl.flatMap (·.exts)).find? (fun e => sym e.name == s)).map (·.ret)

/-- No loss: at the empty table the external symbols are today's. -/
theorem extTy_nil : extTy [] = rtTy := by
  funext s; simp [extTy, rtTy]

theorem extTy_none {tbl : List Entry} {n : String} (h : n ∉ rtNames)
    (h' : ∀ e ∈ tbl, n ∉ e.syms) : extTy tbl (sym n) = none := by
  unfold extTy
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro x hx hs
  simp only [beq_iff_eq] at hs
  have hn := sym_inj hs
  rcases List.mem_append.mp hx with hx | hx
  · exact h (hn ▸ List.mem_map_of_mem hx)
  · obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    exact h' e he (hn ▸ List.mem_map_of_mem hx)

theorem extTy_isSome_rt {tbl : List Entry} {s : String} (h : s ∈ rtNames) :
    (extTy tbl (sym s)).isSome := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  simp only [extTy, Option.isSome_map, List.find?_isSome]
  exact ⟨x, List.mem_append_left _ hx, by simp⟩

theorem extTy_isSome {tbl : List Entry} {e : Entry} (he : e ∈ tbl) {s : String} (h : s ∈ e.syms) :
    (extTy tbl (sym s)).isSome := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  simp only [extTy, Option.isSome_map, List.find?_isSome]
  exact ⟨x, List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hx⟩), by simp⟩

theorem repl_name {tbl : List Entry} (hn : ∀ e ∈ tbl, e.impl.name = e.mname) (fn : MFunc) :
    (repl tbl fn).name = fn.name := by
  unfold repl
  split
  · rename_i e he
    have h := List.find?_some he
    simp only [beq_iff_eq] at h
    rw [hn e (List.mem_of_find?_eq_some he), h]
  · rfl

theorem repl_none {tbl : List Entry} {fn : MFunc} (h : ∀ e ∈ tbl, e.mname ≠ fn.name) :
    repl tbl fn = fn := by
  unfold repl
  split
  · rename_i e he
    have h' := List.find?_some he
    simp only [beq_iff_eq] at h'
    exact absurd h' (h e (List.mem_of_find?_eq_some he))
  · rfl

theorem repl_some {tbl : List Entry} {fn : MFunc} {e : Entry} (he : e ∈ tbl)
    (hinj : ∀ e' ∈ tbl, e'.mname = e.mname → e' = e) (hf : fn.name = e.mname) :
    repl tbl fn = e.impl := by
  unfold repl
  split
  · rename_i e' he'
    have h' := List.find?_some he'
    simp only [beq_iff_eq] at h'
    rw [hinj e' (List.mem_of_find?_eq_some he') (h'.trans hf)]
  · rename_i h
    rw [List.find?_eq_none] at h
    exact absurd (by simp [hf]) (h e he)

/-- The function found after the replacement is the replacement of the function found before. -/
theorem find_repl {tbl : List Entry} (hn : ∀ e ∈ tbl, e.impl.name = e.mname) {fns : List MFunc}
    {s : ByteArray} {fn : MFunc}
    (h : (fns.map (repl tbl)).find? (fun fn => sym fn.name == s) = some fn) :
    ∃ fn₀, fns.find? (fun fn => sym fn.name == s) = some fn₀ ∧ fn = repl tbl fn₀ ∧ sym fn₀.name = s := by
  rw [List.find?_map] at h
  have hp : ((fun fn : MFunc => sym fn.name == s) ∘ repl tbl) = fun fn => sym fn.name == s := by
    funext fn; simp only [Function.comp, repl_name hn]
  rw [hp] at h
  obtain ⟨fn₀, h1, h2⟩ := Option.map_eq_some_iff.mp h
  exact ⟨fn₀, h1, h2.symm, by simpa using List.find?_some h1⟩

/-! ## The conditions on a table at a program -/

/-- The conditions on the table `tbl` at the program `Pg` with the functions `fns`. All but `calls`
    concern names and signatures. -/
structure TableFits (tbl : List Entry) (R : RtCtx) (Pg : IProg) (fns : List MFunc) : Prop where
  /-- Every entry of the table is declared (a table is restricted to the entries a program uses). -/
  decl : ∀ e ∈ tbl, ∃ d, Pg.decl? e.name = some d
  inj : ∀ e ∈ tbl, ∀ e' ∈ tbl, e'.mname = e.mname → e' = e
  declInj : ∀ e ∈ tbl, ∀ g d, Pg.decl? g = some d → mangle (nameStr g) = e.mname → g = e.name
  primNe : ∀ e ∈ tbl, ∀ g ∈ specPrims, mangle (nameStr g) ≠ e.mname
  cloNe : ∀ e ∈ tbl, ∀ f, ((∃ d, Pg.decl? f = some d) ∨ (Pg.prim? f).isSome) → R.cloSym f ≠ sym e.mname
  notExt : ∀ fn ∈ fns, extTy tbl (sym fn.name) = none
  declExt : ∀ g d, Pg.decl? g = some d → extTy tbl (sym (mangle (nameStr g))) = none
  primExt : ∀ g ∈ specPrims, extTy tbl (sym (mangle (nameStr g))) = none
  cloExt : ∀ f, ((∃ d, Pg.decl? f = some d) ∨ (Pg.prim? f).isSome) → extTy tbl (R.cloSym f) = none
  extAlloc : extTy tbl (sym "pg_alloc") = none
  extApply : extTy tbl (sym "pg_apply_1") = none
  extUnsupported : extTy tbl (sym "pg_unsupported") = none
  sig : ∀ e ∈ tbl, ∀ d ps rt, SigT Pg e.name d ps rt → ps = e.ps ∧ rt = e.rt
  /-- **The reference body computes the meaning.** -/
  calls : ∀ e ∈ tbl, ∀ n vs w, callDecl Pg n e.name vs = .ok w → e.sem vs = some w

/-- The empty table fits every program that today's theorem accepts. -/
theorem tableFits_nil {R : RtCtx} {Pg : IProg} {fns : List MFunc} (hL : KnotLinked2P R Pg fns)
    (hN : RtNamesOK R Pg) (hC : RtCloOK R Pg) (hp : ∀ g ∈ specPrims, mangle (nameStr g) ∉ rtNames) :
    TableFits [] R Pg fns where
  decl := fun _ h => nomatch h
  inj := fun _ h => nomatch h
  declInj := fun _ h => nomatch h
  primNe := fun _ h => nomatch h
  cloNe := fun _ h => nomatch h
  notExt := fun fn h => by rw [extTy_nil]; exact rtTy_sym (hL.notRt fn h)
  declExt := fun g d h => by rw [extTy_nil]; exact rtTy_sym (hN.decl g d h)
  primExt := fun g h => by rw [extTy_nil]; exact rtTy_sym (hp g h)
  cloExt := fun f h => by rw [extTy_nil]; exact hC f h
  extAlloc := by rw [extTy_nil]; exact rtTy_sym (by simp [rtNames, rtExterns])
  extApply := by rw [extTy_nil]; exact rtTy_sym (by simp [rtNames, rtExterns])
  extUnsupported := by rw [extTy_nil]; exact rtTy_sym (by simp [rtNames, rtExterns])
  sig := fun _ h => nomatch h
  calls := fun _ h => nomatch h

/-- **The link conditions with a table**, from those of the program without it: the functions of the
    entries replace the compiled reference bodies. -/
theorem knotLinkedT_repl {tbl : List Entry} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    (hL : KnotLinked2P R Pg fns) (hd : ∀ g ∈ specPrims, Pg.decl? g = none)
    (hok : ∀ e ∈ tbl, EntryOK R e) (hF : TableFits tbl R Pg fns) :
    KnotLinkedT (extTy tbl) (natTable ++ tbl) R Pg (fns.map (repl tbl)) := by
  have hn : ∀ e ∈ tbl, e.impl.name = e.mname := fun e he => (hok e he).name
  have hsig : ∀ g ps rt, g ∈ specPrims → builtinSig g = some (ps, rt) → PrimSig Pg g ps rt :=
    fun g ps rt hg hb => ⟨hd g hg, hg, hb⟩
  have hname : ∀ fn ∈ fns.map (repl tbl), ∃ fn₀ ∈ fns, fn.name = fn₀.name := fun fn h => by
    obtain ⟨fn₀, h0, rfl⟩ := List.mem_map.mp h
    exact ⟨fn₀, h0, repl_name hn fn₀⟩
  exact {
    find := fun g d fn h hne hf => by
      obtain ⟨fn₀, h0, rfl, hs⟩ := find_repl hn hf
      have hf0 := sym_inj hs
      rw [repl_none fun e he hc => hne e (List.mem_append_right _ he)
        (hF.declInj e he g d h (hf0.symm.trans hc.symm)).symm]
      exact hL.find g d fn₀ h h0
    clo := fun f fn h hf => by
      obtain ⟨fn₀, h0, rfl, hs⟩ := find_repl hn hf
      rw [repl_none fun e he hc => hF.cloNe e he f h (by rw [← hs, hc])]
      exact hL.clo f fn₀ h h0
    notAlloc := hL.notAlloc
    cloNot := hL.cloNot
    notUnsupported := fun fn h => by
      obtain ⟨fn₀, h0, he⟩ := hname fn h; rw [he]; exact hL.notUnsupported fn₀ h0
    notExt := fun fn h => by obtain ⟨fn₀, h0, he⟩ := hname fn h; rw [he]; exact hF.notExt fn₀ h0
    declExt := hF.declExt
    cloExt := hF.cloExt
    extAlloc := hF.extAlloc
    extApply := hF.extApply
    extUnsupported := hF.extUnsupported
    sig := fun e he d ps rt hs => by
      rcases List.mem_append.mp he with he | he
      · obtain ⟨g, ps', rt', fn, hg, -, -, rfl⟩ := mem_natTable he
        have h1 : Pg.decl? g = some d := hs.1
        rw [hd g hg] at h1; cases h1
      · exact hF.sig e he d ps rt hs
    prim := fun g ps rt hp => by
      obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.mp (primLit_isSome g hp.2.1)
      refine ⟨natEntryOf g ps rt fn, List.mem_append_left _ ?_, rfl, rfl, rfl⟩
      simp only [natTable, List.mem_filterMap]
      exact ⟨g, hp.2.1, by rw [hp.2.2, hfn]⟩
    calls := fun e he n vs w h => by
      rcases List.mem_append.mp he with he | he
      · obtain ⟨g, ps', rt', fn, hg, hb, -, rfl⟩ := mem_natTable he
        exact callDecl_prim (hd g hg) (hL.prim g _ _ (hsig g _ _ hg hb)).1 h
      · exact hF.calls e he n vs w h
    entryNot := fun e he => by
      rcases List.mem_append.mp he with he | he
      · obtain ⟨g, ps', rt', fn, hg, hb, -, rfl⟩ := mem_natTable he
        have h := hL.prim g _ _ (hsig g _ _ hg hb)
        exact ⟨h.2.1, h.2.2.1, hF.primExt g hg⟩
      · obtain ⟨d, hdd⟩ := hF.decl e he
        exact ⟨(hL.notAlloc _ d hdd).1, (hL.notAlloc _ d hdd).2, hF.declExt _ d hdd⟩
    syms := fun e he s hs => by
      rcases List.mem_append.mp he with he | he
      · obtain ⟨g, ps', rt', fn, hg, hb, -, rfl⟩ := mem_natTable he
        exact extTy_isSome_rt hs
      · exact extTy_isSome he hs
    stable := fun e he E E' h hc => by
      rcases List.mem_append.mp he with he | he
      · obtain ⟨g, ps', rt', fn, hg, hb, -, rfl⟩ := mem_natTable he
        exact RtModels.of_okOrFail hc h
      · exact (hok e he).stable E E' h hc
    impl := fun e he fn hf => by
      obtain ⟨fn₀, h0, rfl, hs⟩ := find_repl hn hf
      have hf0 := sym_inj hs
      rcases List.mem_append.mp he with he | he
      · obtain ⟨g, ps', rt', fn', hg, hb, -, rfl⟩ := mem_natTable he
        rw [repl_none fun e' he' hc => hF.primNe e' he' g hg (hf0.symm.trans hc.symm)]
        have h := (hL.prim g _ _ (hsig g _ _ hg hb)).2.2.2 fn₀ h0
        exact ⟨h.1, fun T hTi call hu _ hc => h.2 T hTi call hu hc⟩
      · rw [repl_some he (hF.inj e he) hf0]
        exact ⟨(hok e he).ret, (hok e he).run⟩ }

/-! ## The model without the relation's context -/

open Classical in
/-- `knotCall2SE` with the external symbols `X`. -/
noncomputable def knotTS (T : MTy → TypeAttr) (X : ByteArray → Option MTy) (E : CallOracle)
    (fns : List MFunc) : Nat → CallOracle
  | 0 => fun s a m => if s = sym "pg_alloc" then pgAlloc a m else .fail none
  | k + 1 => fun s a m =>
    if s = sym "pg_alloc" then pgAlloc a m
    else if s = sym "pg_apply_1" then
      match RtHandlers.applyOneFnP (knotTS T X E fns k) (T (.i 16)) (T .ptr) a m with
      | .ok (m', rs) => if RsConform T .ptr rs then .ok (m', rs) else .fail none
      | x => x
    else match fns.find? (fun fn => sym fn.name == s) with
      | some fn =>
        if GlobalsOK m ∧ ArgsFitM T fn a then
          match runFuncCFG T (knotTS T X E fns k) k fn a m with
          | .ok (m', rs) => if RsConform T fn.ret rs then .ok (m', rs) else .fail none
          | x => x
        else .fail none
      | none => extCall T X E s a m

/-- No loss: at today's external symbols the model is today's. -/
theorem knotTS_rtTy (T : MTy → TypeAttr) (E : CallOracle) (fns : List MFunc) :
    ∀ k, knotTS T rtTy E fns k = knotCall2SE T E fns k
  | 0 => by funext s a m; simp only [knotTS, knotCall2SE]
  | k + 1 => by
    funext s a m
    simp only [knotTS, knotCall2SE, knotTS_rtTy T E fns k]
    rfl

theorem knotT_eq_TS {T : MTy → TypeAttr} {X : ByteArray → Option MTy} {ds : List (Decl .impure)}
    {widths : List ((Name × Nat) × Nat)} {N : NatRep} (hsrc : srcProgB ds = true) (E : CallOracle)
    (fns : List MFunc) :
    ∀ k, knotT T X (rtOfP ds widths N) (IProg.ofDeclsP ds) E fns k = knotTS T X E fns k
  | 0 => by funext s a m; simp [knotT, knotTS]
  | k + 1 => by
    funext s a m
    have ih := knotT_eq_TS (T := T) (X := X) (widths := widths) (N := N) hsrc E fns k
    simp only [knotT, knotTS, ih]
    by_cases hs : s = sym "pg_alloc"
    · simp [hs]
    · by_cases hs2 : s = sym "pg_apply_1"
      · subst hs2; simp only [ite_eq_right hs, ite_true]; rfl
      · simp only [hs, hs2, ite_false]
        cases hf : fns.find? (fun fn => sym fn.name == s) with
        | none => rfl
        | some fn =>
          have hg := callGuard_iffP (T := T) (widths := widths) (N := N) hsrc fn s a m
          by_cases hc : GlobalsOK m ∧ ArgsFitM T fn a
          · simp only [hc, hg.mpr hc, and_self, ite_true] <;> rfl
          · have hc' : ¬ CallGuard T (rtOfP ds widths N) (IProg.ofDeclsP ds) fn s a m :=
              fun h => hc (hg.mp h)
            simp only [hc, hc', ite_false]

/-- The builtins of a program that passes `namesP2` are not declared. -/
theorem prims_undeclared {ds : List (Decl .impure)} (hnames : namesP2 ds = true) :
    ∀ g ∈ specPrims, (IProg.ofDeclsP ds).decl? g = none := by
  intro g hg
  cases h : (IProg.ofDeclsP ds).decl? g with
  | none => rfl
  | some d =>
    obtain ⟨hmem, rfl⟩ := IProg.ofDeclsP_decl h
    simp only [namesP2, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hnames
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hsp⟩, -⟩, -⟩ := hnames
    exact absurd rfl ((hsp d.name hg).2 d hmem).1.1.1

/-- **The main theorem for a program given by its declarations and a table of primitives.** The
    hypotheses of `pure_veir_correct2SR`, with, for the table: each entry's obligations (`hok`, once
    per entry), its fit to the program (`hF`) and its contract at VeIR's interpretation of the module
    (`hc`). -/
theorem correctT_ds {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ds : List (Decl .impure)} {ns cs ps : List Name}
    {widths : List ((Name × Nat) × Nat)} {m₀ : MemoryState}
    (N : NatRep) (tbl : List Entry) (hrt : RuntimeSpec N (interpretSym M) ps)
    (hok : ∀ e ∈ tbl, EntryOK (rtOfP ds widths N) e)
    (hF : TableFits tbl (rtOfP ds widths N) (IProg.ofDeclsP ds)
      (fns2P (IProg.ofDeclsP ds) ds ns cs ps))
    (hc : ∀ e ∈ tbl, e.contract (rtOfP ds widths N) (interpretSym M))
    (hfrag : InFragment (rtOfP ds widths) (IProg.ofDeclsP ds) ds = true)
    (hsrc : srcProgB ds = true)
    (hnames : namesP2 ds = true) (hcs : closB ds cs = true) (har : arB ds = true)
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hsh : shapesB M T (tyOfT (extTy tbl) ((fns2P (IProg.ofDeclsP ds) ds ns cs ps).map (repl tbl)))
      ((fns2P (IProg.ofDeclsP ds) ds ns cs ps).map (repl tbl)) = true)
    (hshA : funcShapedA M T tyPtrAll applyFnLit (vmList M applyFnLit) (ptrList M applyFnLit) = true)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT (IProg.ofDeclsP ds) main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl (IProg.ofDeclsP ds) n main = .ok v) :
    (∀ k, OkOrFail (knotTS T (extTy tbl) (interpretSym M)
        ((fns2P (IProg.ofDeclsP ds) ds ns cs ps).map (repl tbl)) k (sym (mangle (nameStr main))) #[] m₀)
      (Post (rtOfP ds widths N) rt v m₀)) ∧
    (∀ k r, knotTS T (extTy tbl) (interpretSym M)
        ((fns2P (IProg.ofDeclsP ds) ds ns cs ps).map (repl tbl)) k
        (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
        Post (rtOfP ds widths N) rt v m₀ r) := by
  have hL := knotLinkedT_repl (knotLinked2P_ds (N := N) hrt.toPlatform hfrag hnames hcs)
    (prims_undeclared hnames) hok hF
  have H := pure_veir_correctT (M := M) (m₀ := m₀) hptr hint (rtOfP_rar ds widths)
    (fun _ _ _ => rfl) (rtOfP_arAll har) hL
    (fun e he => by
      rcases List.mem_append.mp he with he | he
      · obtain ⟨g, ps', rt', fn, -, -, -, rfl⟩ := mem_natTable he; exact hrt.models
      · exact hc e he)
    (shapesB_sound hsh) (RtHandlers.applyLinkCP_lit hptr.choose_spec halloc hshA) halloc hheap hsig h
  simp only [knotT_eq_TS (T := T) (X := extTy tbl) (widths := widths) (N := N) hsrc] at H
  exact H

end PureVeir.Proof.Prim
