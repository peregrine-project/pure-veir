module

public import PureVeir.Proof.CasesPlan
import all Lean.Compiler.LCNF.Basic

/-!
# The switch and the blocks of the alternatives

`chunks_spec`: the second loop of the `cases` branch appends, for each entry `(k, l, j)` of the
plan, the blocks of alternative `j` started in a block `l` without arguments (a "chunk").
`casesTail_spec`: the `cases` branch after the tag, as a `CTriple`: from registers where the
tag register holds `x`, the switch reaches the block of the alternative that `altForTag` selects
for `x`, under the precondition of that alternative's code.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

theorem GenM.bind_ok {α β : Type} {g : GenM α} {f : α → GenM β} {fs : FnState} {ms : ModState}
    {b : β} {fs'' : FnState} {ms'' : ModState}
    (h : (g >>= f) ctx fs ms = .ok ((b, fs''), ms'')) :
    ∃ a fs' ms', g ctx fs ms = .ok ((a, fs'), ms') ∧ f a ctx fs' ms' = .ok ((b, fs''), ms'') := by
  change (do let ((a, fs'), ms') ← g ctx fs ms; f a ctx fs' ms') = _ at h
  cases hr : g ctx fs ms with
  | error e => rw [hr] at h; cases h
  | ok r =>
    obtain ⟨⟨a, fs'⟩, ms'⟩ := r
    rw [hr] at h
    exact ⟨a, fs', ms', rfl, h⟩

theorem startBlock_run (l : String) (args : List MArg) (fs : FnState) (ms : ModState) :
    startBlock l args ctx fs ms = .ok (((), { fs with cur := l, curArgs := args, ops := #[] }), ms) :=
  rfl

theorem fresh_run (p : String) (fs : FnState) (ms : ModState) :
    PureVeir.Compiler.fresh p ctx fs ms =
      .ok ((p ++ toString fs.next, { fs with next := fs.next + 1 }), ms) := rfl

theorem terminate_run (t : MTerm) (fs : FnState) (ms : ModState) :
    terminate t ctx fs ms = .ok (((), { fs with
      blocks := fs.blocks.push ({ label := fs.cur, args := fs.curArgs, ops := fs.ops, term := t } : MBlock),
      ops := #[], cur := "dead", curArgs := [] }), ms) := rfl

theorem pure_run {α : Type} (a : α) (fs : FnState) (ms : ModState) :
    (Pure.pure a : GenM α) ctx fs ms = .ok ((a, fs), ms) := rfl

/-- The block of entry `e` and the blocks after it. -/
def ChunkOK (T : MTy → TypeAttr) (call : CallOracle) (cs : Cases .impure)
    (Pc : Code .impure → List MBlock → Nat → Regs → MemoryState → Prop)
    (Q : RuntimeValue → MemoryState → Prop) (n₀ : Nat) (e : Nat × String × Nat)
    (c : MBlock × List MBlock) : Prop :=
  c.1.label = e.2.1 ∧ c.1.args = [] ∧ ∃ (h : e.2.2 < cs.alts.size) (ne : Nat), n₀ ≤ ne ∧
    ∀ bs, Resolves bs c.2 → ∀ regs m, Pc cs.alts[e.2.2].getCode bs ne regs m → ∀ f,
      OkOrFail (runFrom T call bs f c.1.ops.toList c.1.term regs m) fun s => Q s.1 s.2

theorem chunks_spec (gen : Code .impure → GenM Unit) (cs : Cases .impure)
    (Pc : Code .impure → List MBlock → Nat → Regs → MemoryState → Prop)
    (Q : RuntimeValue → MemoryState → Prop)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size),
      CTriple ctx T call (gen cs.alts[j].getCode) (Pc cs.alts[j].getCode) Q) :
    ∀ (L : List (Nat × String × Nat)), (∀ e ∈ L, e.2.2 < cs.alts.size) →
    ∀ fs ms fs' ms', forIn L PUnit.unit (altStep gen cs) ctx fs ms = .ok ((PUnit.unit, fs'), ms') →
      fs.next ≤ fs'.next ∧ ∃ chunks : List (MBlock × List MBlock),
        fs'.blocks = fs.blocks ++ (chunks.flatMap fun c => c.1 :: c.2).toArray ∧
        chunks.map (·.1.label) = L.map (·.2.1) ∧
        LabelsIn fs.next fs'.next (chunks.flatMap (·.2)) ∧
        ∀ e ∈ L, ∃ c ∈ chunks, ChunkOK T call cs Pc Q fs.next e c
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
    rw [dif_pos hj] at h1
    obtain ⟨u', fs₂', ms₂', hg, h1⟩ := GenM.bind_ok h1
    rw [pure_run] at h1; cases h1
    obtain ⟨hn, new, term, more, hb, hl, hsem⟩ := hgen j hj _ _ _ _ hg
    simp only at h2
    obtain ⟨hn', chunks, hb', hlab, hl', hsem'⟩ :=
      chunks_spec gen cs Pc Q hgen L (fun e he => hL e (by simp [he])) _ _ _ _ h2
    refine ⟨Nat.le_trans hn hn', (closeBlock { fs with cur := l, curArgs := [], ops := #[] } new term, more) :: chunks,
      ?_, ?_, ?_, ?_⟩
    · rw [hb', hb]; simp
    · simp [closeBlock, hlab]
    · simp only [List.flatMap_cons]
      exact hl.append hl' (Nat.le_refl _) hn hn'
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨_, List.mem_cons_self .., rfl, rfl, hj, fs.next, Nat.le_refl _, fun bs hres regs m hp f => ?_⟩
        have := hsem bs hres regs m hp f
        simpa [closeBlock] using this
      · obtain ⟨c, hc, h1, h2, hj', ne, hne, hs⟩ := hsem' e he
        exact ⟨c, List.mem_cons_of_mem _ hc, h1, h2, hj', ne, Nat.le_trans hn hne, hs⟩

theorem flat_perm : ∀ (cs : List (MBlock × List MBlock)),
    (cs.flatMap fun c => c.1 :: c.2).Perm (cs.map (·.1) ++ cs.flatMap (·.2))
  | [] => List.Perm.refl _
  | c :: cs => by
    simp only [List.flatMap_cons, List.map_cons, List.cons_append]
    refine List.Perm.cons _ ?_
    refine ((flat_perm cs).append_left c.2).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem LabelsIn.perm {n n' : Nat} {l l' : List MBlock} (hp : l.Perm l') (h : LabelsIn n n' l) :
    LabelsIn n n' l' :=
  ⟨(hp.map _).nodup_iff.mp h.1, fun b hb => h.2 b (hp.mem_iff.mpr hb)⟩

theorem LabelsIn.of_labels {n n' : Nat} {bs : List MBlock} {ls : List String}
    (hm : bs.map (·.label) = ls) (hnd : ls.Nodup) (hl : ∀ s ∈ ls, NewName n n' s) :
    LabelsIn n n' bs :=
  ⟨hm ▸ hnd, fun b hb => hl _ (hm ▸ List.mem_map_of_mem hb)⟩

/-- The switch on an integer register: the jump to the selected block without arguments. -/
theorem runFrom_switch_to {bs : List MBlock} {f : Nat} {v d : String} {w : Nat}
    {cases : List (Nat × String)} {regs : Regs} {m : MemoryState} {x : BitVec w} {b : MBlock}
    (hv : regs.int v w = some (.val x))
    (hb : blockOf bs (((cases.find? fun c => BitVec.ofNat w c.1 == x).map (·.2)).getD d) = some b)
    (ha : b.args = []) :
    runFrom T call bs (f + 1) [] (.switch v (.i w) d cases) regs m =
      runFrom T call bs f b.ops.toList b.term regs m := by
  simp only [runFrom, execOps_nil, Interp.bind_ok, hv, hb, ha, List.mapM_nil, Option.pure_def]
  rfl

theorem Resolves.of_flat {bs : List MBlock} {chunks : List (MBlock × List MBlock)}
    {rest : List MBlock} (h : Resolves bs ((chunks.flatMap fun c => c.1 :: c.2) ++ rest))
    {c : MBlock × List MBlock} (hc : c ∈ chunks) :
    blockOf bs c.1.label = some c.1 ∧ Resolves bs c.2 := by
  have hsub : ∀ b, b ∈ c.1 :: c.2 → b ∈ (chunks.flatMap fun c => c.1 :: c.2) ++ rest :=
    fun b hb => List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hb⟩)
  exact ⟨h _ (hsub _ (List.mem_cons_self ..)), fun b hb => h b (hsub b (List.mem_cons_of_mem _ hb))⟩

/-- The `cases` branch after the tag computation. -/
theorem casesTail_spec (gen : Code .impure → GenM Unit) (cs : Cases .impure) (tag : String)
    (w : Nat) (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w)
    (Pc : Code .impure → List MBlock → Nat → Regs → MemoryState → Prop)
    (Q : RuntimeValue → MemoryState → Prop)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size),
      CTriple ctx T call (gen cs.alts[j].getCode) (Pc cs.alts[j].getCode) Q) :
    CTriple ctx T call (casesTail gen cs tag w)
      (fun bs n regs m => ∃ x : BitVec w, regs.int tag w = some (.val x) ∧
        ∃ code, altForTag cs.alts.toList x.toNat = some code ∧ ∀ n', n ≤ n' → Pc code bs n' regs m)
      Q := by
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
  obtain ⟨hn4, chunks, hb4, hlab4, hl4, hsem4⟩ := chunks_spec gen cs Pc Q hgen s.2.1.toList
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
        Pc cs.alts[jd].getCode bs fs4.next regs m → ∀ f,
          OkOrFail (runFrom T call bs f dB.ops.toList dB.term regs m) fun s => Q s.1 s.2 := by
    rcases hd : s.2.2 with _ | jd
    · rw [hd] at h
      simp only at h
      rw [terminate_run] at h; cases h
      exact ⟨{ label := "dflt" ++ toString fs1.next, args := [], ops := #[], term := .unreachable }, [],
        by simp, rfl, rfl, Nat.le_refl _, LabelsIn.nil _ _, fun jd h => by cases h⟩
    · rw [hd] at h
      have hjd : jd < cs.alts.size := by
        have := hplan.dflt; rw [hd] at this; have h3 := this.1; omega
      simp only [dif_pos hjd] at h
      obtain ⟨hn, new, term, more, hb, hl, hsem⟩ := hgen jd hjd _ _ _ _ h
      refine ⟨_, more, hb, rfl, rfl, hn, hl, fun jd' hjd' => ?_⟩
      cases hjd'
      exact ⟨hjd, fun bs hres regs m hp f => by simpa [closeBlock] using hsem bs hres regs m hp f⟩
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
  · intro bs hres regs m hp f
    obtain ⟨x, hx, code, hcode, hpc⟩ := hp
    cases f with
    | zero => exact OkOrFail.fail0
    | succ f =>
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
      rw [runFrom_switch_to hx (b := c.1) (by rw [hfind]; simp only [Option.map_some, Option.getD_some]; rw [← hcl]; exact hbl) hca]
      refine hcs bs hres' regs m ?_ f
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
      rw [runFrom_switch_to hx (b := dB) (by rw [hfind]; simp only [Option.map_none, Option.getD_none]; rw [← hlD]; exact hbl) haD]
      refine hsd bs (fun b hb => hres b (List.mem_append_right _ (List.mem_cons_of_mem _ hb))) regs m ?_ f
      have : cs.alts[jd].getCode = code := by
        rw [Array.getElem?_eq_getElem hjd'] at hcd; simpa using hcd
      rw [this]; exact hpc _ (by omega)

end PureVeir.Proof
