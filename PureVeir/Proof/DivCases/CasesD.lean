module

public import PureVeir.Proof.DivCases.LetTerm
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# `cases` in the divergence simulation

The duals of pure-veir's `cases` lemmas (`CasesObj.lean`, `CasesTail.lean`), with `CTripleD` for
`CTriple` and the block steps of `DivTailG` (`DivTailG.condBr'`, `DivTailG.br'`,
`DivTailG.switch_to`) for the equations of `runFrom`:

* `cases_dispatch_tagD`: from the first block through `sc` or `ob` into the tag block;
* `chunks_specD`, `casesTail_specD`: the switch to the block of the alternative of the tag;
* `objCases_specD`: the tag computation, the switch, the alternatives;
* `sim_div_case_cases`, `sim_div_case_casesU`: the case lemmas for `cases` on an object and on a
  scalar: λpure's run of the alternative of the scrutinee's tag does not end
  (`evalCode_cases_divP`), so the alternative's blocks do not return (the induction hypothesis).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## Block steps -/

section
variable {T : MTy → TypeAttr} {call : CallOracle} {bs : List MBlock} {G : TailSet}

theorem DivTailG.br' {ops : List MOp} {l : String} {args : List MArg} {regs regs₁ regs₂ : Regs}
    {m m₁ : MemoryState} {vs : List RuntimeValue} {b : MBlock}
    (hops : execOps T call ops (regs, m) = .ok (regs₁, m₁))
    (hargs : args.mapM (fun a => regs₁ a.1) = some vs) (he : Enter bs l regs₁ vs b regs₂)
    (h : DivTailG T call bs G b.ops.toList b.term regs₂ m₁ ∨ G b.ops.toList b.term regs₂ m₁) :
    DivTailG T call bs G ops (.br l args) regs m :=
  DivTailG.branch hops rfl hargs he.1 he.2 h

theorem DivTailG.condBr' {ops : List MOp} {c lt le : String} {regs regs₁ regs₂ : Regs}
    {m m₁ : MemoryState} {b : MBlock} {bit : BitVec 1}
    (hops : execOps T call ops (regs, m) = .ok (regs₁, m₁))
    (hc : regs₁ c = some (.int 1 (.val bit)))
    (he : Enter bs (if bit = 1 then lt else le) regs₁ [] b regs₂)
    (h : DivTailG T call bs G b.ops.toList b.term regs₂ m₁ ∨ G b.ops.toList b.term regs₂ m₁) :
    DivTailG T call bs G ops (.condBr c lt [] le []) regs m := by
  by_cases hb : bit = 1
  · simp only [hb, ite_true] at he
    exact DivTailG.branch (args := []) (vs := []) hops (by simp only [termExit, hc, hb, ite_true])
      rfl he.1 he.2 h
  · simp only [hb, ite_false] at he
    exact DivTailG.branch (args := []) (vs := []) hops (by simp only [termExit, hc]; exact congrArg _ (congrArg _ (ite_eq_right_of_eq_false _ _ (eq_false hb))))
      rfl he.1 he.2 h

/-- The switch on an integer register: the jump to the selected block without arguments. -/
theorem DivTailG.switch_to {v d : String} {w : Nat} {cases : List (Nat × String)} {regs : Regs}
    {m : MemoryState} {x : BitVec w} {b : MBlock}
    (hv : regs.int v w = some (.val x))
    (hb : blockOf bs (((cases.find? fun c => BitVec.ofNat w c.1 == x).map (·.2)).getD d) = some b)
    (ha : b.args = [])
    (h : DivTailG T call bs G b.ops.toList b.term regs m ∨ G b.ops.toList b.term regs m) :
    DivTailG T call bs G [] (.switch v (.i w) d cases) regs m :=
  DivTailG.branch (args := []) (vs := []) (execOps_nil _ _ _) (by simp [termExit, hv]) rfl hb
    (by rw [ha]; rfl) h

end

theorem cases_dispatch_tagD {T : MTy → TypeAttr} {call : CallOracle} {bs : List MBlock}
    {G : TailSet}
    {regs : Regs} {m : MemoryState} {p : String} {n k : Nat} {P : Pointer} {tagB : MBlock}
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    (hp : regs p = some (.addr (.val P))) (hold : OldName n p) (htag : TagAt m P.address.toNat k)
    (hsc : blockOf bs (nm "sc" (n + 4)) = some (scBlock n))
    (hob : blockOf bs (nm "ob" (n + 5)) = some (obBlock p n))
    (htg : blockOf bs (nm "tag" (n + 6)) = some tagB)
    (hargs : tagB.args = [(nm "t" (n + 11), .i 64)]) :
    ∃ regs', AgreeBelow n regs regs' ∧ regs' (nm "t" (n + 11)) = some (.int 64 (.val (BitVec.ofNat 64 k))) ∧
      (DivTailG T call bs G tagB.ops.toList tagB.term regs' m →
        DivTailG T call bs G (tagOps p n)
          (.condBr (nm "v" (n + 3)) (nm "sc" (n + 4)) [] (nm "ob" (n + 5)) []) regs m) := by
  have hex := tagOps_exec (T := T) (call := call) (m := m) (n := n) hp
  set_option linter.unusedVariables false in
  have hag := tagRegs_agree (regs := regs) (n := n) (a := P.address.toBitVec)
  have hlt := P.address.toNat_lt
  rcases htag with ⟨hk, hq⟩ | ⟨hq2, hq0, hsa⟩
  · -- a box word: the low bit is 1
    have hodd : (P.address.toBitVec &&& 1#64) = 1#64 := and_one_eq.mpr (by
      simp only [UInt64.toNat_toBitVec]; rw [hq, boxWord]; omega)
    let r1 := tagRegs regs n P.address.toBitVec
    let x := P.address.toBitVec >>> (1#64)
    let r2 := r1.set (nm "v" (n + 7)) (.int 64 (.val x))
    let r3 := r2.set (nm "t" (n + 11)) (.int 64 (.val x))
    have hxk : x = BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      have hx : x.toNat = P.address.toNat / 2 := by
        simp only [x]
        rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
        simp [Nat.shiftRight_eq_div_pow]
      rw [BitVec.toNat_ofNat, hx, hq, boxWord]
      omega
    refine ⟨r3, ?_, by simp [r3, hxk], ?_⟩
    · exact (hag.trans (AgreeBelow.set digitFree_v (by omega) _)).trans
        (AgreeBelow.set digitFree_t (by omega) _)
    have e1 : execOps T call (scBlock n).ops.toList (r1, m) = .ok (r2, m) := by
      have h1 : nm "v" n ≠ nm "c" (n + 1) := nm_ne digitFree_v digitFree_c (by omega)
      have h2 : nm "c" (n + 1) ≠ nm "v" (n + 2) := nm_ne digitFree_c digitFree_v (by omega)
      have h3 : nm "v" n ≠ nm "v" (n + 2) := nm_ne digitFree_v digitFree_v (by omega)
      have h4 : nm "c" (n + 1) ≠ nm "v" (n + 3) := nm_ne digitFree_c digitFree_v (by omega)
      have h5 : nm "v" n ≠ nm "v" (n + 3) := nm_ne digitFree_v digitFree_v (by omega)
      simp only [scBlock, r1, r2, x, tagRegs, execOps_cons, execOps_nil, execOp, Regs.int,
        Regs.set_other _ _ h1, Regs.set_other _ _ h2, Regs.set_other _ _ h3, Regs.set_other _ _ h4,
        Regs.set_other _ _ h5, Regs.set_same, dite_true, binopSem, LLVM.Int.lshr, Id.run,
        ofInt_one_64, Interp.bind_ok, List.toList_toArray]
      simp
    intro hd
    refine DivTailG.condBr' hex (bit := 1) (by simp [tagRegs, hodd])
      (b := scBlock n) (regs₂ := r1) ⟨by simpa using hsc, rfl⟩ (.inl ?_)
    show DivTailG T call bs G (scBlock n).ops.toList
      (.br (nm "tag" (n + 6)) [(nm "v" (n + 7), .i 64)]) r1 m
    exact DivTailG.br' e1 (vs := [.int 64 (.val x)]) (b := tagB) (regs₂ := r3)
      (by simp only [List.mapM_cons, List.mapM_nil, r2, Regs.set_same]; rfl) ⟨htg, by rw [hargs]; rfl⟩
      (.inl hd)
  · -- an object: the low bit is 0, the tag is the header byte 7
    have hk8 : k < 2 ^ 8 := by have := hsa.1; simpa using this
    have hb7 : P.address.toNat + 7 < 2 ^ 64 := by have := hsa.2.1.lt; simp at this; omega
    have heven : ¬ (P.address.toBitVec &&& 1#64) = 1#64 := fun h => by
      have := and_one_eq.mp h; simp only [UInt64.toNat_toBitVec] at this; omega
    let r1 := tagRegs regs n P.address.toBitVec
    let y : BitVec 64 := (BitVec.ofNat 8 k).zeroExtend 64
    let r2 := ((r1.set (nm "a" (n + 8)) (.addr (.val (gepPtr P ((7 : Nat) : Int))))).set
      (nm "v" (n + 9)) (.int 8 (.val (BitVec.ofNat 8 k)))).set (nm "v" (n + 10)) (.int 64 (.val y))
    let r3 := r2.set (nm "t" (n + 11)) (.int 64 (.val y))
    have hyk : y = BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      simp only [y, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth]
      omega
    refine ⟨r3, ?_, by simp [r3, hyk], ?_⟩
    · exact (((hag.trans (AgreeBelow.set digitFree_a (by omega) _)).trans
        (AgreeBelow.set digitFree_v (by omega) _)).trans (AgreeBelow.set digitFree_v (by omega) _)).trans
        (AgreeBelow.set digitFree_t (by omega) _)
    have hr1p : r1 p = some (.addr (.val P)) := by rw [← hp]; exact hag p hold
    have e1 : execOps T call (obBlock p n).ops.toList (r1, m) = .ok (r2, m) := by
      have h1 : nm "v" (n + 9) ≠ nm "a" (n + 8) := nm_ne digitFree_v digitFree_a (by omega)
      have hload : m.llvmLoad (gepPtr P ((7 : Nat) : Int)) (T (.i 8)) =
          .ok (.int 8 (.val (BitVec.ofNat 8 k))) := by
        rw [gepPtr_eq hb7]; exact llvmLoad_i8_of_scalarAt hsa (by omega) hT8
      simp only [obBlock, List.toList_toArray, execOps_cons, execOp, hr1p, gepSem_val,
        Interp.bind_ok, Regs.set_same, hload]
      simp only [Interp.pure_eq, Interp.bind_ok, execOps_cons, execOp, Regs.set_same,
        castSem, LLVM.Int.zext, Id.run]
      simp only [and_self, Nat.reduceLT, dite_true, Bool.false_and, Bool.false_eq_true, ite_false,
        Interp.bind_ok, r2, y]
      rfl
    have hb0 : BitVec.ofBool (P.address.toBitVec &&& 1#64 == 1#64) = 0#1 := by
      have : (P.address.toBitVec &&& 1#64 == 1#64) = false := by simpa using heven
      rw [this]; rfl
    intro hd
    refine DivTailG.condBr' hex (bit := 0) (by simp [tagRegs, hb0])
      (b := obBlock p n) (regs₂ := r1) ⟨by simpa using hob, rfl⟩ (.inl ?_)
    show DivTailG T call bs G (obBlock p n).ops.toList
      (.br (nm "tag" (n + 6)) [(nm "v" (n + 10), .i 64)]) r1 m
    exact DivTailG.br' e1 (vs := [.int 64 (.val y)]) (b := tagB) (regs₂ := r3)
      (by simp only [List.mapM_cons, List.mapM_nil, r2, Regs.set_same]; rfl) ⟨htg, by rw [hargs]; rfl⟩
      (.inl hd)

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- The block of entry `e` and the blocks after it. -/
def ChunkOKD (T : MTy → TypeAttr) (call : CallOracle) (cs : Cases .impure)
    (G : List MBlock → TailSet) (Pc : Code .impure → List MBlock → Nat → Regs → MemoryState → Prop)
    (n₀ : Nat) (e : Nat × String × Nat)
    (c : MBlock × List MBlock) : Prop :=
  c.1.label = e.2.1 ∧ c.1.args = [] ∧ ∃ (h : e.2.2 < cs.alts.size) (ne : Nat), n₀ ≤ ne ∧
    ∀ bs, Resolves bs c.2 → ∀ regs m, Pc cs.alts[e.2.2].getCode bs ne regs m →
      DivTailG T call bs (G bs) c.1.ops.toList c.1.term regs m

theorem chunks_specD (gen : Code .impure → GenM Unit) (cs : Cases .impure)
    (G : List MBlock → TailSet) (Pc : Code .impure → List MBlock → Nat → Regs → MemoryState → Prop)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size),
      CTripleD ctx T call G (gen cs.alts[j].getCode) (Pc cs.alts[j].getCode)) :
    ∀ (L : List (Nat × String × Nat)), (∀ e ∈ L, e.2.2 < cs.alts.size) →
    ∀ fs ms fs' ms', forIn L PUnit.unit (altStep gen cs) ctx fs ms = .ok ((PUnit.unit, fs'), ms') →
      fs.next ≤ fs'.next ∧ ∃ chunks : List (MBlock × List MBlock),
        fs'.blocks = fs.blocks ++ (chunks.flatMap fun c => c.1 :: c.2).toArray ∧
        chunks.map (·.1.label) = L.map (·.2.1) ∧
        LabelsIn fs.next fs'.next (chunks.flatMap (·.2)) ∧
        ∀ e ∈ L, ∃ c ∈ chunks, ChunkOKD T call cs G Pc fs.next e c
  | [], _, fs, ms, fs', ms', h => by
    simp only [List.forIn_nil] at h
    change Except.ok ((PUnit.unit, fs), ms) = _ at h
    cases h
    exact ⟨Nat.le_refl _, [], by simp, rfl, LabelsIn.nil _ _, fun e he => by cases he⟩
  | e :: L, hL, fs, ms, fs'', ms'', h => by
    rw [List.forIn_cons] at h
    obtain ⟨r, fs₂, ms₂, h1, h2⟩ := GenM.bind_ok h
    obtain ⟨k, l, j⟩ := e
    have hj : j < cs.alts.size := hL (k, l, j) (List.mem_cons_self ..)
    simp only [altStep] at h1
    obtain ⟨u, fs₁, ms₁, hs, h1⟩ := GenM.bind_ok h1
    rw [startBlock_run] at hs; cases hs
    rw [dite_eq_left hj] at h1
    obtain ⟨u', fs₂', ms₂', hg, h1⟩ := GenM.bind_ok h1
    rw [pure_run] at h1; cases h1
    obtain ⟨hn, new, term, more, hb, hl, hsem⟩ := hgen j hj _ _ _ _ hg
    simp only at h2
    obtain ⟨hn', chunks, hb', hlab, hl', hsem'⟩ :=
      chunks_specD gen cs G Pc hgen L (fun e he => hL e (by simp [he])) _ _ _ _ h2
    refine ⟨Nat.le_trans hn hn', (closeBlock { fs with cur := l, curArgs := [], ops := #[] } new term, more) :: chunks,
      ?_, ?_, ?_, ?_⟩
    · rw [hb', hb]; simp
    · simp [closeBlock, hlab]
    · simp only [List.flatMap_cons]
      exact hl.append hl' (Nat.le_refl _) hn hn'
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨_, List.mem_cons_self .., rfl, rfl, hj, fs.next, Nat.le_refl _, fun bs hres regs m hp => ?_⟩
        have := hsem bs hres regs m hp
        simpa [closeBlock] using this
      · obtain ⟨c, hc, h1, h2, hj', ne, hne, hs⟩ := hsem' e he
        exact ⟨c, List.mem_cons_of_mem _ hc, h1, h2, hj', ne, Nat.le_trans hn hne, hs⟩

/-- The `cases` branch after the tag computation. -/
theorem casesTail_specD (gen : Code .impure → GenM Unit) (cs : Cases .impure) (tag : String)
    (w : Nat) (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w)
    (G : List MBlock → TailSet) (Pc : Code .impure → List MBlock → Nat → Regs → MemoryState → Prop)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size),
      CTripleD ctx T call G (gen cs.alts[j].getCode) (Pc cs.alts[j].getCode)) :
    CTripleD ctx T call G (casesTail gen cs tag w)
      (fun bs n regs m => ∃ x : BitVec w, regs.int tag w = some (.val x) ∧
        ∃ code, altForTag cs.alts.toList x.toNat = some code ∧ ∀ n', n ≤ n' → Pc code bs n' regs m) := by
  intro fs ms fs' ms' h
  unfold casesTail at h
  obtain ⟨s, fs1, ms1, hl1, h⟩ := GenM.bind_ok h
  obtain ⟨hfs1, -, hn1, hplan⟩ := plan_spec (ctx := ctx) cs fs.next fs ms s fs1 ms1 rfl hl1
  obtain ⟨ld, fs2, ms2, hfr, h⟩ := GenM.bind_ok h
  rw [fresh_run] at hfr; cases hfr
  obtain ⟨_, fs3, ms3, ht, h⟩ := GenM.bind_ok h
  rw [terminate_run] at ht; cases ht
  obtain ⟨_, fs4, ms4, hloop, h⟩ := GenM.bind_ok h
  rw [← Array.forIn_toList] at hloop
  obtain ⟨hn4, chunks, hb4, hlab4, hl4, hsem4⟩ := chunks_specD gen cs G Pc hgen s.2.1.toList
    (fun e he => by have := (hplan.idx e he).2; revert this; cases cs.alts[e.2.2]? with
      | none => intro h; cases h
      | some a => intro _; exact (hplan.idx e he).1) _ _ _ _ hloop
  obtain ⟨_, fs5, ms5, hsb, h⟩ := GenM.bind_ok h
  rw [startBlock_run] at hsb; cases hsb
  -- the default block
  have hdef : ∃ dB moreD, fs'.blocks = fs4.blocks.push dB ++ moreD.toArray ∧
      dB.label = "dflt" ++ toString fs1.next ∧ dB.args = [] ∧ fs4.next ≤ fs'.next ∧
      LabelsIn fs4.next fs'.next moreD ∧
      ∀ jd, s.2.2 = some jd → ∃ hjd : jd < cs.alts.size, ∀ bs, Resolves bs moreD → ∀ regs m,
        Pc cs.alts[jd].getCode bs fs4.next regs m →
          DivTailG T call bs (G bs) dB.ops.toList dB.term regs m := by
    rcases hd : s.2.2 with _ | jd
    · rw [hd] at h
      simp only at h
      rw [terminate_run] at h; cases h
      exact ⟨{ label := "dflt" ++ toString fs1.next, args := [], ops := #[], term := .unreachable }, [],
        by simp, rfl, rfl, Nat.le_refl _, LabelsIn.nil _ _, fun jd h => by cases h⟩
    · rw [hd] at h
      have hjd : jd < cs.alts.size := by
        have := hplan.dflt; rw [hd] at this; have h3 := this.1; omega
      simp only [dite_eq_left hjd] at h
      obtain ⟨hn, new, term, more, hb, hl, hsem⟩ := hgen jd hjd _ _ _ _ h
      refine ⟨_, more, hb, rfl, rfl, hn, hl, fun jd' hjd' => ?_⟩
      cases hjd'
      exact ⟨hjd, fun bs hres regs m hp => by simpa [closeBlock] using hsem bs hres regs m hp⟩
  obtain ⟨dB, moreD, hbD, hlD, haD, hnD, hlabD, hsemD⟩ := hdef
  have hn3 : fs1.next + 1 ≤ fs4.next := hn4
  refine ⟨Nat.le_trans hn1 (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hn3 hnD)),
    [], .switch tag (.i w) ("dflt" ++ toString fs1.next) (s.2.1.toList.map fun (k, l, _) => (k, l)),
    (chunks.flatMap fun c => c.1 :: c.2) ++ dB :: moreD, ?_, ?_, ?_⟩
  · rw [hbD, hb4, hfs1]; simp [closeBlock]
  · -- the labels: plan labels, the default label, the blocks of the alternatives, the default's
    have hheads : LabelsIn fs.next fs1.next (chunks.map (·.1)) :=
      LabelsIn.of_labels (by rw [List.map_map]; exact hlab4) hplan.nodup
        fun l hl => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl; exact hplan.label e he
    have hd1 : LabelsIn fs1.next (fs1.next + 1) [dB] :=
      ⟨by simp, fun b hb => by
        simp only [List.mem_singleton] at hb; subst hb; rw [hlD]
        exact newName_fresh (by simp [DigitFree]) _⟩
    have := ((hheads.append hd1 (Nat.le_refl _) hn1 (Nat.le_succ _)).append
      (hl4.append hlabD (Nat.le_refl _) hn3 hnD) (Nat.le_refl _) (by omega) (by omega))
    refine this.perm ?_
    rw [List.append_assoc, List.singleton_append]
    refine (List.Perm.append_left _ (List.perm_middle.symm)).trans ?_
    rw [← List.append_assoc]
    exact (flat_perm chunks).symm.append_right _
  · intro bs hres regs m hp
    obtain ⟨x, hx, code, hcode, hpc⟩ := hp
    have hlk := plan_lookup hplan hcode
    cases hfind : (s.2.1.toList.map (fun (e : Nat × String × Nat) =>
        match e with | (k, l, _) => (k, l))).find? (fun c => BitVec.ofNat w c.1 == x) with
    | some kl =>
      obtain ⟨hmem, hpk⟩ := List.mem_of_find?_eq_some hfind, List.find?_some hfind
      obtain ⟨e, he, hekl⟩ := List.mem_map.mp hmem
      obtain ⟨k, l, j⟩ := e
      simp only at hekl; subst hekl
      have hk : k < 2 ^ w := hw j k (hplan.idx _ he).2
      have hkx : k = x.toNat := by
        have := beq_iff_eq.mp hpk
        rw [← this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
      obtain ⟨c, hc, hcl, hca, hj, ne, hne, hcs⟩ := hsem4 _ he
      have hcode' : cs.alts[j].getCode = code := by
        have := hlk.1 _ he hkx; simp only at this
        rw [Array.getElem?_eq_getElem hj] at this; simpa using this
      obtain ⟨hbl, hres'⟩ := Resolves.of_flat hres hc
      simp only at hcl
      refine DivTailG.switch_to hx (b := c.1) (by rw [hfind]; simp only [Option.map_some, Option.getD_some]; rw [← hcl]; exact hbl) hca (.inl ?_)
      refine hcs bs hres' regs m ?_
      rw [hcode']; exact hpc ne (Nat.le_trans (Nat.le_trans hn1 (Nat.le_succ _)) hne)
    | none =>
      have hno : ∀ e ∈ s.2.1.toList, e.1 ≠ x.toNat := by
        intro e he hex
        have := List.find?_eq_none.mp hfind (e.1, e.2.1) (List.mem_map.mpr ⟨e, he, rfl⟩)
        apply this
        simp only [beq_iff_eq]; rw [hex, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      obtain ⟨jd, hjd, hcd⟩ := hlk.2 hno
      obtain ⟨hjd', hsd⟩ := hsemD jd hjd
      have hbl : blockOf bs dB.label = some dB := hres dB (List.mem_append_right _ (List.mem_cons_self ..))
      refine DivTailG.switch_to hx (b := dB) (by rw [hfind]; simp only [Option.map_none, Option.getD_none]; rw [← hlD]; exact hbl) haD (.inl ?_)
      refine hsd bs (fun b hb => hres b (List.mem_append_right _ (List.mem_cons_of_mem _ hb))) regs m ?_
      have : cs.alts[jd].getCode = code := by
        rw [Array.getElem?_eq_getElem hjd'] at hcd; simpa using hcd
      rw [this]; exact hpc _ (by omega)

/-- Object discriminant: the tag computation, the switch, the alternatives. -/
theorem objCases_specD (gen : Code .impure → GenM Unit) (cs : Cases .impure) (p : String)
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (G : List MBlock → TailSet) (Pc : Code .impure → List MBlock → Nat → Regs → MemoryState → Prop)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size),
      CTripleD ctx T call G (gen cs.alts[j].getCode) (Pc cs.alts[j].getCode))
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩) :
    CTripleD ctx T call G (objTag p >>= fun tg => casesTail gen cs tg 64)
      (fun bs n regs m => ∃ P, regs p = some (.addr (.val P)) ∧ OldName n p ∧ ∃ k,
        TagAt m P.address.toNat k ∧ ∃ code, altForTag cs.alts.toList k = some code ∧
        ∀ n' regs', n ≤ n' → AgreeBelow n regs regs' → Pc code bs n' regs' m) := by
  intro fs ms fs' ms' h
  obtain ⟨tg, fsT, msT, hT, h⟩ := GenM.bind_ok h
  rw [objTag_run] at hT; cases hT
  obtain ⟨hn, new, term, more, hb, hl, hsem⟩ :=
    casesTail_specD gen cs (nm "t" (fs.next + 11)) 64 hw G Pc hgen _ _ _ _ h
  let tagB := closeBlock (objTagState p fs) new term
  refine ⟨by simp only [objTagState] at hn; omega, tagOps p fs.next,
    .condBr (nm "v" (fs.next + 3)) (nm "sc" (fs.next + 4)) [] (nm "ob" (fs.next + 5)) [],
    [scBlock fs.next, obBlock p fs.next, tagB] ++ more, ?_, ?_, ?_⟩
  · rw [hb]; simp [objTagState, closeBlock, tagB, scBlock, obBlock]
  · have hn' : fs.next + 12 ≤ fs'.next := hn
    have h3 : LabelsIn fs.next (fs.next + 12) [scBlock fs.next, obBlock p fs.next, tagB] := by
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, scBlock, obBlock, tagB, closeBlock, objTagState]
        have e1 := nm_ne (i := fs.next + 4) (j := fs.next + 5) digitFree_sc digitFree_ob (by omega)
        have e2 := nm_ne (i := fs.next + 4) (j := fs.next + 6) digitFree_sc digitFree_tag (by omega)
        have e3 := nm_ne (i := fs.next + 5) (j := fs.next + 6) digitFree_ob digitFree_tag (by omega)
        simp [e1, e2, e3]
      · intro b hb'
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb'
        rcases hb' with rfl | rfl | rfl
        · exact ⟨"sc", fs.next + 4, digitFree_sc, by omega, by omega, rfl⟩
        · exact ⟨"ob", fs.next + 5, digitFree_ob, by omega, by omega, rfl⟩
        · exact ⟨"tag", fs.next + 6, digitFree_tag, by omega, by omega, rfl⟩
    exact h3.append hl (Nat.le_refl _) (by omega) hn'
  · intro bs hres regs m hp
    obtain ⟨P, hpP, hold, k, htag, code, hcode, hpc⟩ := hp
    have hsc := hres (scBlock fs.next) (by simp)
    have hob := hres (obBlock p fs.next) (by simp)
    have htg := hres tagB (by simp)
    obtain ⟨r3, hag, hr3, himp⟩ := cases_dispatch_tagD (G := G bs) hT8 hpP hold htag hsc hob htg rfl
    have hops : tagB.ops.toList = new := by simp [tagB, closeBlock, objTagState]
    have hterm : tagB.term = term := rfl
    refine himp ?_
    rw [hops, hterm]
    exact hsem bs (fun b hb' => hres b (by simp [hb'])) r3 m ⟨BitVec.ofNat 64 k, Regs.int_of hr3,
      code, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htag.lt]; exact hcode,
      fun n' hn' => hpc n' r3 (by simp only [objTagState] at hn'; omega) hag⟩

/-! ## The case lemmas -/

variable {rcOn : Bool} {R : RtCtx} {Pg : IProg} {sl : Option (Name × List RTy)} {rt : RTy}
  {m₀ : MemoryState} {Δ : FVarId → Option (List RTy)} {Γ : Ctx}

/-- The scrutinee of a `cases` whose λpure run does not end, and the source checks of the
alternative of its tag. -/
theorem cases_div_src {ρ : IEnv} {cs : Cases .impure} {t : Nat} {code : Code .impure}
    (htg : (ρ.find? cs.discr).bind tagOf = some t) (halt : altForTag cs.alts.toList t = some code)
    (hsok : ∀ kf, SrcOK R Pg ctx.self kf ρ (.cases cs)) :
    ∃ v, ρ.find? cs.discr = some v ∧ tagOf v = some t ∧
      ((∃ i os sc, v = .ctor i os sc ∧ CtorPlain R i) ∨ (cs.typeName ∈ scalarTypeNames ∧ ∃ k, v = .num k) ∨
        (∃ k, v = .num k) ∨ tagOf v = none) ∧ ∀ kf, SrcOK R Pg ctx.self kf ρ code := by
  cases hv : ρ.find? cs.discr with
  | none => rw [hv] at htg; cases htg
  | some v =>
    rw [hv] at htg
    have h1 := hsok 1
    simp only [SrcOK] at h1
    refine ⟨v, rfl, htg, h1.2.1 v hv, fun kf => ?_⟩
    have h2 := hsok (kf + 1)
    simp only [SrcOK] at h2
    exact h2.2.2 t code (by rw [hv]; exact htg) halt

/-- **`cases` on an object whose λpure run does not end**: the tag, the switch, and the blocks of
the alternative of the tag, whose λpure run does not end. -/
theorem sim_div_case_cases (H : CfgHypD rcOn ctx T call R Pg sl rt m₀) {cs : Cases .impure}
    (hΓd : Γ cs.discr = some .obj) (hnS : cs.typeName ∉ scalarTypeNames)
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 250)
    (ih : ∀ (j : Nat) (h : j < cs.alts.size), CfgSimD ctx T call R Pg m₀ Δ Γ cs.alts[j].getCode) :
    CfgSimD ctx T call R Pg m₀ Δ Γ (.cases cs) := by
  obtain ⟨callT, -, hfwd, -⟩ := H
  obtain ⟨sg, hT8⟩ := (hfwd 0).int8
  intro env hobj hjo ρ
  rw [genCode_cases]
  refine CTripleD.bind_var fun st hst => ?_
  obtain ⟨p, t⟩ := st
  have ht : t = .obj := by have := hobj _ p t hst; rw [hΓd] at this; exact (Option.some.inj this).symm
  subst ht
  refine CTripleD.conseq (objCases_specD (fun c => genCode env c) cs p (fun j k h => by have := hw j k h; omega)
    (LoopTails R Pg ctx m₀) (fun code => CPreD R Pg ctx T call m₀ env ρ code)
    (fun j h => ih j h env hobj hjo ρ) hT8) ?_
  rintro bs n regs m ⟨hvs, hnb, hinv, hext, hdiv, hsok, hjp, hlp⟩
  obtain ⟨tg, code, htg, halt, hcode⟩ := evalCode_cases_divP hdiv
  obtain ⟨v, hv, htg, hctor, hsrc⟩ := cases_div_src htg halt hsok
  rcases hctor with ⟨i, os, sc, rfl, hpl⟩ | hsc | ⟨k0, rfl⟩ | hnone
  · obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvs _ _ (fcEnv_find _ _ _ hv trivial) trivial
    rw [hst] at hs; cases hs
    obtain ⟨P, rfl⟩ := rv_obj_addr hrel
    simp only [tagOf, Option.some.injEq] at htg; subst htg
    refine ⟨P, hr, hnb _ _ _ hst, i.cidx, tagAt_of_rv hinv hrel hpl, code, halt,
      fun n' regs' hn' hag => ?_⟩
    exact ⟨hvs.mono hnb (Extends.refl m) hag, hnb.mono hn', hinv, hext, hcode, hsrc,
      hjp.mono hn' hag (Extends.refl m), hlp⟩
  · exact absurd hsc.1 hnS
  · obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvs _ _ (fcEnv_find _ _ _ hv trivial) trivial
    rw [hst] at hs; cases hs
    obtain ⟨P, rfl⟩ := rv_obj_addr hrel
    simp only [tagOf, Option.some.injEq] at htg; subst htg
    have hl : ∀ a ∈ cs.alts.toList, ∀ k, ctorTag? a = some k → k < 250 := by
      intro a ha k hk
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      exact hw j k (by simp only [Array.getElem?_eq_getElem (by simpa using hj)]; simpa using hk)
    have htag : ∃ k1, TagAt m P.address.toNat k1 ∧ altForTag cs.alts.toList k1 = some code := by
      rcases tagAt_of_rv_num hinv hrel with h | ⟨hk, h⟩
      · exact ⟨k0, h, halt⟩
      · exact ⟨250, h, by rw [altForTag_big hl (Nat.le_refl _) (show 250 ≤ k0 by omega)]; exact halt⟩
    obtain ⟨k1, htag, halt1⟩ := htag
    refine ⟨P, hr, hnb _ _ _ hst, k1, htag, code, halt1, fun n' regs' hn' hag => ?_⟩
    exact ⟨hvs.mono hnb (Extends.refl m) hag, hnb.mono hn', hinv, hext, hcode, hsrc,
      hjp.mono hn' hag (Extends.refl m), hlp⟩
  · rw [hnone] at htg; cases htg

/-- **`cases` on a scalar whose λpure run does not end**: the switch and the blocks of the
alternative of the scalar, whose λpure run does not end. -/
theorem sim_div_case_casesU {cs : Cases .impure} {wd : Nat} (hΓd : Γ cs.discr = some (.u wd))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ wd)
    (ih : ∀ (j : Nat) (h : j < cs.alts.size), CfgSimD ctx T call R Pg m₀ Δ Γ cs.alts[j].getCode) :
    CfgSimD ctx T call R Pg m₀ Δ Γ (.cases cs) := by
  intro env hobj hjo ρ
  rw [genCode_cases]
  refine CTripleD.bind_var fun st hst => ?_
  obtain ⟨p, t⟩ := st
  have ht : t = .u wd := by
    have := hobj _ p t hst; rw [hΓd] at this; exact (Option.some.inj this).symm
  subst ht
  refine CTripleD.conseq (casesTail_specD (fun c => genCode env c) cs p wd hw (LoopTails R Pg ctx m₀)
    (fun code => CPreD R Pg ctx T call m₀ env ρ code) (fun j h => ih j h env hobj hjo ρ)) ?_
  rintro bs n regs m ⟨hvs, hnb, hinv, hext, hdiv, hsok, hjp, hlp⟩
  obtain ⟨tg, code, htg, halt, hcode⟩ := evalCode_cases_divP hdiv
  obtain ⟨v, hv, htg, -, hsrc⟩ := cases_div_src htg halt hsok
  have hnum : (∃ i os sc, v = .ctor i os sc) ∨ ∃ kk, v = .num kk := tagOf_some htg
  have hfc : IVal.FirstClass v := by
    rcases hnum with ⟨i, os, sc, rfl⟩ | ⟨kk, rfl⟩ <;> trivial
  obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvs _ _ (fcEnv_find _ _ _ hv hfc) hfc
  rw [hst] at hs; cases hs
  rcases hnum with ⟨i, os, sc, rfl⟩ | ⟨kk, rfl⟩
  · exact (rv_u_ctor hrel).elim
  · obtain ⟨b, rfl, hb⟩ := rv_u_num hrel
    simp only [tagOf, Option.some.injEq] at htg; subst htg
    refine ⟨b, Regs.int_of hr, code, by rw [hb]; exact halt, fun n' hn' => ?_⟩
    exact ⟨hvs, hnb.mono hn', hinv, hext, hcode, hsrc,
      hjp.mono hn' (AgreeBelow.refl _ _) (Extends.refl m), hlp⟩

end PureVeir.Proof
