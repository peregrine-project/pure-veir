module

public import PureVeir.Proof.CasesObj
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# `cases` by the low bit of the pointer

The bit form of `cases` on an object (`Compiler.bitPlan`, `Compiler.bitDispatch`): the low bit of
the pointer selects the alternative of all objects, or separates the boxes, whose tag is then the
shifted pointer. No byte of the header is read.

* `bitPlan_fields`, `bitPlan_noDflt`: what the computed check says.
* `ShapeAt`: the fact on the pointer that the bit form needs and the tag form does not: an
  alternative of the tag has fields exactly when the pointer is even.
* `casesBlocks_spec`: the blocks of the alternatives and of the default, after any dispatch.
* `objCasesBit_spec`: the bit form as a `CTriple`, with the precondition of `objCases_spec` and
  `ShapeAt`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-! ## The computed check -/

theorem altCtor?_tag {a : Alt .impure} {k : Nat} (h : ctorTag? a = some k) :
    ∃ i, altCtor? a = some i ∧ i.cidx = k := by
  cases a with
  | ctorAlt i c hh => exact ⟨i, rfl, by simpa [ctorTag?] using h⟩
  | default c => simp [ctorTag?] at h
  | alt n ps c hh => simp [ctorTag?] at h

theorem altIsDefault_eq (a : Alt .impure) : altIsDefault a = isDflt a := by
  cases a <;> rfl

/-- With the plan `K`, an alternative has fields exactly when its tag is `K`. -/
theorem bitPlan_fields {cs : Cases .impure} {K : Option Nat} (h : bitPlan cs = some K)
    {a : Alt .impure} (ha : a ∈ cs.alts.toList) {i : CtorInfo} (hi : altCtor? a = some i) :
    ctorHasFields i = true ↔ some i.cidx = K := by
  have him : i ∈ cs.alts.toList.filterMap altCtor? := List.mem_filterMap.mpr ⟨a, ha, hi⟩
  unfold bitPlan at h
  dsimp only at h
  split at h
  · rename_i hf
    split at h
    · cases h
      have := List.find?_eq_none.mp hf i him
      constructor
      · intro hc; exact absurd hc this
      · intro hc; cases hc
    · cases h
  · rename_i i0 hf
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, List.all_eq_true] at hc
      have := hc.1.2 i him
      simp only [beq_iff_eq] at this
      rw [this]; simp
    · cases h

/-- With the plan `some K` there is no default alternative. -/
theorem bitPlan_noDflt {cs : Cases .impure} {K : Nat} (h : bitPlan cs = some (some K)) :
    ∀ a ∈ cs.alts.toList, isDflt a = false := by
  unfold bitPlan at h
  dsimp only at h
  split at h
  · split at h <;> cases h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hc
      intro a ha
      have := hc.1.1 a ha
      rw [altIsDefault_eq] at this
      simpa using this
    · cases h

theorem bitPlanIf_some {bit : Bool} {cs : Cases .impure} {K : Option Nat}
    (h : bitPlanIf bit .obj cs = some K) : bit = true ∧ bitPlan cs = some K := by
  cases bit with
  | false => cases h
  | true => exact ⟨rfl, h⟩

/-- **The fact that the bit form needs**: an alternative of the tag `k` has fields exactly when the
    pointer `q` is an object (even). -/
def ShapeAt (cs : Cases .impure) (q k : Nat) : Prop :=
  ∀ a ∈ cs.alts.toList, ∀ i, altCtor? a = some i → i.cidx = k →
    (ctorHasFields i = true ↔ q % 2 = 0)

/-! ## The blocks after the dispatch -/

/-- A block without arguments from which the code `code` of an alternative runs. -/
def BlockOK (T : MTy → TypeAttr) (call : CallOracle)
    (Pc : Code .impure → List MBlock → Nat → Regs → MemoryState → Prop)
    (Q : RuntimeValue → MemoryState → Prop) (n₀ : Nat) (rest : List MBlock) (l : String)
    (code : Code .impure) : Prop :=
  ∃ b : MBlock, b ∈ rest ∧ b.label = l ∧ b.args = [] ∧ ∀ bs, Resolves bs rest → ∀ regs m,
    (∀ n', n₀ ≤ n' → Pc code bs n' regs m) → ∀ f,
      OkOrFail (runFrom T call bs f b.ops.toList b.term regs m) fun s => Q s.1 s.2

/-- The part of `casesTail` and `casesBit` after the dispatch: the alternatives, the default. -/
def casesBlocks (gen : Code .impure → GenM Unit) (cs : Cases .impure) (s : PlanSt) (ld : String) :
    GenM Unit := do
  forIn s.2.1 PUnit.unit (altStep gen cs)
  startBlock ld []
  match s.2.2 with
  | some j => if h : j < cs.alts.size then gen cs.alts[j].getCode else pure ()
  | none => terminate .unreachable

theorem casesBlocks_spec (gen : Code .impure → GenM Unit) (cs : Cases .impure)
    (Pc : Code .impure → List MBlock → Nat → Regs → MemoryState → Prop)
    (Q : RuntimeValue → MemoryState → Prop)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size),
      CTriple ctx T call (gen cs.alts[j].getCode) (Pc cs.alts[j].getCode) Q)
    {n₀ n₁ : Nat} {s : PlanSt} (hplan : PlanInv cs n₀ cs.alts.size s n₁)
    {fs : FnState} {ms : ModState} {fs' : FnState} {ms' : ModState}
    (h : casesBlocks gen cs s ("dflt" ++ toString n₁) ctx fs ms = .ok (((), fs'), ms')) :
    fs.next ≤ fs'.next ∧ ∃ heads tails rest : List MBlock,
      fs'.blocks = fs.blocks ++ rest.toArray ∧ (heads ++ tails).Perm rest ∧
      LabelsIn n₀ (n₁ + 1) heads ∧ LabelsIn fs.next fs'.next tails ∧
      (∀ e ∈ s.2.1.toList, ∀ code, (cs.alts[e.2.2]?.map Alt.getCode) = some code →
        BlockOK T call Pc Q fs.next rest e.2.1 code) ∧
      ∀ jd, s.2.2 = some jd → ∀ code, (cs.alts[jd]?.map Alt.getCode) = some code →
        BlockOK T call Pc Q fs.next rest ("dflt" ++ toString n₁) code := by
  unfold casesBlocks at h
  obtain ⟨_, fs4, ms4, hloop, h⟩ := GenM.bind_ok h
  rw [← Array.forIn_toList] at hloop
  obtain ⟨hn4, chunks, hb4, hlab4, hl4, hsem4⟩ := chunks_spec gen cs Pc Q hgen s.2.1.toList
    (fun e he => (hplan.idx e he).1) _ _ _ _ hloop
  obtain ⟨_, fs5, ms5, hsb, h⟩ := GenM.bind_ok h
  rw [startBlock_run] at hsb; cases hsb
  have hdef : ∃ dB moreD, fs'.blocks = fs4.blocks.push dB ++ moreD.toArray ∧
      dB.label = "dflt" ++ toString n₁ ∧ dB.args = [] ∧ fs4.next ≤ fs'.next ∧
      LabelsIn fs4.next fs'.next moreD ∧
      ∀ jd, s.2.2 = some jd → ∃ hjd : jd < cs.alts.size, ∀ bs, Resolves bs moreD → ∀ regs m,
        Pc cs.alts[jd].getCode bs fs4.next regs m → ∀ f,
          OkOrFail (runFrom T call bs f dB.ops.toList dB.term regs m) fun s => Q s.1 s.2 := by
    rcases hd : s.2.2 with _ | jd
    · rw [hd] at h
      simp only at h
      rw [terminate_run] at h; cases h
      exact ⟨{ label := "dflt" ++ toString n₁, args := [], ops := #[], term := .unreachable }, [],
        by simp, rfl, rfl, Nat.le_refl _, LabelsIn.nil _ _, fun jd h => by cases h⟩
    · rw [hd] at h
      have hjd : jd < cs.alts.size := by
        have := hplan.dflt; rw [hd] at this; exact this.1
      simp only [dif_pos hjd] at h
      obtain ⟨hn, new, term, more, hb, hl, hsem⟩ := hgen jd hjd _ _ _ _ h
      refine ⟨_, more, hb, rfl, rfl, hn, hl, fun jd' hjd' => ?_⟩
      cases hjd'
      exact ⟨hjd, fun bs hres regs m hp f => by simpa [closeBlock] using hsem bs hres regs m hp f⟩
  obtain ⟨dB, moreD, hbD, hlD, haD, hnD, hlabD, hsemD⟩ := hdef
  refine ⟨Nat.le_trans hn4 hnD, chunks.map (·.1) ++ [dB], chunks.flatMap (·.2) ++ moreD,
    (chunks.flatMap fun c => c.1 :: c.2) ++ dB :: moreD, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbD, hb4]; simp
  · refine List.Perm.trans ?_ ((flat_perm chunks).symm.append_right _)
    rw [List.append_assoc, List.append_assoc, List.singleton_append]
    exact List.Perm.append_left _ (List.perm_middle.symm)
  · have hheads : LabelsIn n₀ n₁ (chunks.map (·.1)) :=
      LabelsIn.of_labels (by rw [List.map_map]; exact hlab4) hplan.nodup
        fun l hl => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl; exact hplan.label e he
    have hd1 : LabelsIn n₁ (n₁ + 1) [dB] :=
      ⟨by simp, fun b hb => by
        simp only [List.mem_singleton] at hb; subst hb; rw [hlD]
        exact newName_fresh (by simp [DigitFree]) _⟩
    exact hheads.append hd1 (Nat.le_refl _) hplan.le (Nat.le_succ _)
  · exact hl4.append hlabD (Nat.le_refl _) hn4 hnD
  · intro e he code hcode
    obtain ⟨c, hc, hcl, hca, hj, ne, hne, hcs⟩ := hsem4 e he
    rw [Array.getElem?_eq_getElem hj] at hcode
    simp only [Option.map_some, Option.some.injEq] at hcode
    refine ⟨c.1, List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, List.mem_cons_self ..⟩),
      hcl, hca, fun bs hres regs m hp f => ?_⟩
    exact hcs bs (Resolves.of_flat hres hc).2 regs m (by rw [hcode]; exact hp ne hne) f
  · intro jd hjd code hcode
    obtain ⟨hjd', hsd⟩ := hsemD jd hjd
    rw [Array.getElem?_eq_getElem hjd'] at hcode
    simp only [Option.map_some, Option.some.injEq] at hcode
    refine ⟨dB, List.mem_append_right _ (List.mem_cons_self ..), hlD, haD,
      fun bs hres regs m hp f => ?_⟩
    exact hsd bs (fun b hb => hres b (List.mem_append_right _ (List.mem_cons_of_mem _ hb))) regs m
      (by rw [hcode]; exact hp _ hn4) f

/-! ## The dispatch -/

/-- The state after the bit test. -/
def bitTestState (p : String) (fs : FnState) : FnState :=
  { fs with next := fs.next + 4, ops := fs.ops ++ (tagOps p fs.next).toArray }

theorem bitTest_run (p : String) (fs : FnState) (ms : ModState) :
    bitTest p ctx fs ms = .ok (((nm "v" fs.next, nm "c" (fs.next + 1), nm "v" (fs.next + 3)),
      bitTestState p fs), ms) := by
  simp only [bitTestState, tagOps]
  rfl

/-- The block that shifts a box and switches on its tag. -/
def boxBlock (n l : Nat) (ld : String) (S : List (Nat × String × Nat)) : MBlock :=
  { label := nm "sc" l, args := [],
    ops := #[.binop (nm "v" (l + 1)) "lshr" (.i 64) (nm "v" n) (nm "c" (n + 1))],
    term := .switch (nm "v" (l + 1)) (.i 64) ld (S.map fun (k, l, _) => (k, l)) }

/-- The two forms of the dispatch: the bit selects the alternative, or a box is shifted and
    switched on. -/
theorem bitDispatch_run (n : Nat) (K : Option Nat) (alts : List (Nat × String × Nat))
    (dflt : Option Nat) (fs : FnState) (ms : ModState) :
    (∃ e, bitBoxAlts K alts = [e] ∧ dflt = none ∧
      bitDispatch (nm "v" n, nm "c" (n + 1), nm "v" (n + 3)) K alts dflt ctx fs ms =
        .ok (("dflt" ++ toString fs.next, { fs with
          next := fs.next + 1,
          blocks := fs.blocks.push (closeBlock fs [] (.condBr (nm "v" (n + 3)) e.2.1 []
            (bitObjLabel K alts ("dflt" ++ toString fs.next)) [])),
          ops := #[], cur := "dead", curArgs := [] }), ms)) ∨
    bitDispatch (nm "v" n, nm "c" (n + 1), nm "v" (n + 3)) K alts dflt ctx fs ms =
        .ok (("dflt" ++ toString fs.next, { fs with
          next := fs.next + 3,
          blocks := (fs.blocks.push (closeBlock fs [] (.condBr (nm "v" (n + 3))
            (nm "sc" (fs.next + 1)) []
            (bitObjLabel K alts ("dflt" ++ toString fs.next)) []))).push
            (boxBlock n (fs.next + 1) ("dflt" ++ toString fs.next) (bitBoxAlts K alts)),
          ops := #[], cur := "dead", curArgs := [] }), ms) := by
  unfold bitDispatch
  rcases hS : bitBoxAlts K alts with _ | ⟨e, _ | ⟨e', S⟩⟩
  · right; rfl
  · cases dflt with
    | none => left; exact ⟨e, rfl, rfl, rfl⟩
    | some d => right; rfl
  · right; rfl

/-- The bit of an even address. -/
theorem ofBool_even {a : BitVec 64} (h : a.toNat % 2 = 0) :
    BitVec.ofBool (a &&& 1#64 == 1#64) = 0#1 := by
  have : (a &&& 1#64 == 1#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro hc; have := and_one_eq.mp hc; omega
  rw [this]; rfl

theorem casesBit_eq (gen : Code .impure → GenM Unit) (cs : Cases .impure)
    (r : String × String × String) (K : Option Nat) :
    casesBit gen cs r K = (forIn' [:cs.alts.size] ((#[] : Array Nat),
      (#[] : Array (Nat × String × Nat)), (none : Option Nat)) (planBody cs) >>= fun s =>
        bitDispatch r K s.2.1.toList s.2.2 >>= fun ld => casesBlocks gen cs s ld) := rfl

/-- Enter a block of an alternative from a branch. -/
theorem BlockOK.enter {Pc : Code .impure → List MBlock → Nat → Regs → MemoryState → Prop}
    {Q : RuntimeValue → MemoryState → Prop} {n₀ : Nat} {rest : List MBlock} {l : String}
    {code : Code .impure} (h : BlockOK T call Pc Q n₀ rest l code) {bs : List MBlock}
    (hres : Resolves bs rest) :
    ∃ b : MBlock, blockOf bs l = some b ∧ b.args = [] ∧ ∀ regs m,
      (∀ n', n₀ ≤ n' → Pc code bs n' regs m) → ∀ f,
        OkOrFail (runFrom T call bs f b.ops.toList b.term regs m) fun s => Q s.1 s.2 := by
  obtain ⟨b, hb, hl, ha, hs⟩ := h
  exact ⟨b, hl ▸ hres b hb, ha, hs bs hres⟩

/-- **The bit form of `cases` on an object**: the precondition of `objCases_spec` with `ShapeAt`. -/
theorem objCasesBit_spec (gen : Code .impure → GenM Unit) (cs : Cases .impure) (p : String)
    {K : Option Nat} (hK : bitPlan cs = some K)
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (Pc : Code .impure → List MBlock → Nat → Regs → MemoryState → Prop)
    (Q : RuntimeValue → MemoryState → Prop)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size),
      CTriple ctx T call (gen cs.alts[j].getCode) (Pc cs.alts[j].getCode) Q) :
    CTriple ctx T call (bitTest p >>= fun r => casesBit gen cs r K)
      (fun bs n regs m => ∃ P, regs p = some (.addr (.val P)) ∧ OldName n p ∧ ∃ k,
        TagAt m P.address.toNat k ∧ ShapeAt cs P.address.toNat k ∧
        ∃ code, altForTag cs.alts.toList k = some code ∧
        ∀ n' regs', n ≤ n' → AgreeBelow n regs regs' → Pc code bs n' regs' m) Q := by
  intro fs ms fs' ms' h
  obtain ⟨r, fsT, msT, hT, h⟩ := GenM.bind_ok h
  rw [bitTest_run] at hT; cases hT
  rw [casesBit_eq] at h
  obtain ⟨s, fs1, ms1, hl1, h⟩ := GenM.bind_ok h
  obtain ⟨hfs1, -, hn1, hplan⟩ := plan_spec (ctx := ctx) cs (fs.next + 4) _ _ s fs1 ms1 rfl hl1
  have hn1' : fs.next + 4 ≤ fs1.next := hn1
  obtain ⟨ld, fs2, ms2, hdis, h⟩ := GenM.bind_ok h
  have hblk1 : fs1.blocks = fs.blocks := by rw [hfs1]; rfl
  have hcur1 : fs1.cur = fs.cur := by rw [hfs1]; rfl
  have hca1 : fs1.curArgs = fs.curArgs := by rw [hfs1]; rfl
  have hops1 : fs1.ops = fs.ops ++ (tagOps p fs.next).toArray := by rw [hfs1]; rfl
  -- the entry of the plan of an alternative
  have hent : ∀ e ∈ s.2.1.toList, ∃ a ∈ cs.alts.toList, ∃ i, altCtor? a = some i ∧ i.cidx = e.1 := by
    intro e he
    have h2 := (hplan.idx e he).2
    cases ha : cs.alts[e.2.2]? with
    | none => rw [ha] at h2; cases h2
    | some a =>
      rw [ha, Option.bind_some] at h2
      obtain ⟨i, hi, hc⟩ := altCtor?_tag h2
      exact ⟨a, by rw [← Array.getElem?_toList] at ha; exact List.mem_of_getElem? ha, i, hi, hc⟩
  have hnoD : ∀ K0, K = some K0 → s.2.2 = none := by
    intro K0 hK0; subst hK0
    cases hd : s.2.2 with
    | none => rfl
    | some jd =>
      have h3 := hplan.dflt; rw [hd] at h3
      have h4 := h3.2.1
      cases ha : cs.alts[jd]? with
      | none => rw [ha] at h4; cases h4
      | some a =>
        rw [ha] at h4
        have := bitPlan_noDflt hK a (by rw [← Array.getElem?_toList] at ha; exact List.mem_of_getElem? ha)
        simp [this] at h4
  -- the block that an object reaches
  have hobj : ∀ {n₂ : Nat} {rest : List MBlock} {q k : Nat} {code : Code .impure},
      q % 2 = 0 → ShapeAt cs q k → altForTag cs.alts.toList k = some code →
      (∀ e ∈ s.2.1.toList, ∀ code, (cs.alts[e.2.2]?.map Alt.getCode) = some code →
        BlockOK T call Pc Q n₂ rest e.2.1 code) →
      (∀ jd, s.2.2 = some jd → ∀ code, (cs.alts[jd]?.map Alt.getCode) = some code →
        BlockOK T call Pc Q n₂ rest ("dflt" ++ toString fs1.next) code) →
      BlockOK T call Pc Q n₂ rest (bitObjLabel K s.2.1.toList ("dflt" ++ toString fs1.next)) code := by
    intro n₂ rest q k code hq hsh hcode hA hD
    have hlk := plan_lookup hplan hcode
    have hk : ∀ e ∈ s.2.1.toList, e.1 = k → some k = K := by
      intro e he hek
      obtain ⟨a, ha, i, hi, hc⟩ := hent e he
      have := (bitPlan_fields hK ha hi).mp ((hsh a ha i hi (hc.trans hek)).mpr hq)
      rw [← this, hc, hek]
    unfold bitObjLabel
    cases hf : s.2.1.toList.find? (fun e => some e.1 == K) with
    | some e =>
      have he := List.mem_of_find?_eq_some hf
      have heK : some e.1 = K := by simpa using List.find?_some hf
      have hD0 := hnoD e.1 heK.symm
      have : e.1 = k := by
        apply Classical.byContradiction
        intro hne
        have hno : ∀ e' ∈ s.2.1.toList, e'.1 ≠ k := fun e' he' hek => by
          have := hk e' he' hek
          rw [← heK] at this; exact hne (Option.some.inj this).symm
        obtain ⟨jd, hjd, -⟩ := hlk.2 hno
        rw [hD0] at hjd; cases hjd
      exact hA e he code (hlk.1 e he this)
    | none =>
      have hno : ∀ e ∈ s.2.1.toList, e.1 ≠ k := fun e he hek => by
        have h1 := List.find?_eq_none.mp hf e he
        apply h1; simp only [beq_iff_eq]; rw [hek]; exact hk e he hek
      obtain ⟨jd, hjd, hcd⟩ := hlk.2 hno
      exact hD jd hjd code hcd
  -- the entry of a box is among the box alternatives
  have hbox : ∀ {q k : Nat}, q % 2 = 1 → ShapeAt cs q k → ∀ e ∈ s.2.1.toList, e.1 = k →
      e ∈ bitBoxAlts K s.2.1.toList := by
    intro q k hq hsh e he hek
    refine List.mem_filter.mpr ⟨he, ?_⟩
    obtain ⟨a, ha, i, hi, hc⟩ := hent e he
    have h1 : ¬ some i.cidx = K := fun h => by
      have := (hsh a ha i hi (hc.trans hek)).mp ((bitPlan_fields hK ha hi).mpr h); omega
    rw [hc] at h1
    simpa using h1
  rcases bitDispatch_run (ctx := ctx) fs.next K s.2.1.toList s.2.2 fs1 ms1 with
    ⟨e1, hS, hd0, hrun⟩ | hrun
  · -- two constructors: the bit selects the alternative
    rw [hrun] at hdis; cases hdis
    obtain ⟨hn, heads, tails, rest, hb, hperm, hlh, hlt, hA, hD⟩ :=
      casesBlocks_spec gen cs Pc Q hgen hplan h
    have hn' : fs1.next + 1 ≤ fs'.next := hn
    refine ⟨by omega, tagOps p fs.next, .condBr (nm "v" (fs.next + 3)) e1.2.1 []
      (bitObjLabel K s.2.1.toList ("dflt" ++ toString fs1.next)) [], rest, ?_, ?_, ?_⟩
    · rw [hb]; simp [closeBlock, hblk1, hcur1, hca1, hops1]
    · exact ((hlh.append hlt (Nat.le_refl _) (by omega) hn).perm hperm).mono (by omega) (Nat.le_refl _)
    · intro bs hres regs m hp f
      obtain ⟨P, hpP, hold, k, htag, hsh, code, hcode, hpc⟩ := hp
      have hex := tagOps_exec (T := T) (call := call) (m := m) (n := fs.next) hpP
      have hag := tagRegs_agree (regs := regs) (n := fs.next) (a := P.address.toBitVec)
      cases f with
      | zero => exact OkOrFail.fail0
      | succ f =>
      rcases Nat.mod_two_eq_zero_or_one P.address.toNat with hq | hq
      · have hb0 := ofBool_even (a := P.address.toBitVec) (by
          simpa only [UInt64.toNat_toBitVec] using hq)
        obtain ⟨b, hbl, hba, hbs⟩ := (hobj hq hsh hcode hA hD).enter hres
        rw [runFrom_condBr hex (bit := 0) (by simp [tagRegs, ofInt_one_64, hb0])
          (b := b) (regs₂ := tagRegs regs fs.next P.address.toBitVec)
          (enter_nil (by simpa using hbl) hba)]
        exact hbs _ m (fun n' hn' => hpc n' _ (by simp only at hn'; omega) hag) f
      · have hodd : (P.address.toBitVec &&& 1#64) = 1#64 := and_one_eq.mpr (by
          simpa only [UInt64.toNat_toBitVec] using hq)
        have hlk := plan_lookup hplan hcode
        have hex1 : ∃ e ∈ s.2.1.toList, e.1 = k := by
          apply Classical.byContradiction
          intro hne
          obtain ⟨jd, hjd, -⟩ := hlk.2 fun e he hek => hne ⟨e, he, hek⟩
          rw [hd0] at hjd; cases hjd
        obtain ⟨e, he, hek⟩ := hex1
        have hmem := hbox hq hsh e he hek
        rw [hS, List.mem_singleton] at hmem; subst hmem
        obtain ⟨b, hbl, hba, hbs⟩ := (hA e he code (hlk.1 e he hek)).enter hres
        rw [runFrom_condBr hex (bit := 1) (by simp [tagRegs, ofInt_one_64, hodd])
          (b := b) (regs₂ := tagRegs regs fs.next P.address.toBitVec)
          (enter_nil (by simpa using hbl) hba)]
        exact hbs _ m (fun n' hn' => hpc n' _ (by simp only at hn'; omega) hag) f
  · -- a block for the boxes
    rw [hrun] at hdis; cases hdis
    obtain ⟨hn, heads, tails, rest, hb, hperm, hlh, hlt, hA, hD⟩ :=
      casesBlocks_spec gen cs Pc Q hgen hplan h
    have hn' : fs1.next + 3 ≤ fs'.next := hn
    let sB := boxBlock fs.next (fs1.next + 1) ("dflt" ++ toString fs1.next)
      (bitBoxAlts K s.2.1.toList)
    refine ⟨by omega, tagOps p fs.next, .condBr (nm "v" (fs.next + 3)) (nm "sc" (fs1.next + 1)) []
      (bitObjLabel K s.2.1.toList ("dflt" ++ toString fs1.next)) [], sB :: rest, ?_, ?_, ?_⟩
    · rw [hb]; simp [closeBlock, hblk1, hcur1, hca1, hops1, sB]
    · have hsB : LabelsIn (fs1.next + 1) (fs1.next + 3) [sB] :=
        ⟨by simp, fun b hb' => by
          simp only [List.mem_singleton] at hb'; subst hb'
          exact ⟨"sc", fs1.next + 1, digitFree_sc, by omega, by omega, rfl⟩⟩
      have h1 := (hlh.append hsB (Nat.le_refl _) (by omega) (by omega)).append hlt
        (Nat.le_refl _) (by omega) hn
      refine (h1.perm ?_).mono (by omega) (Nat.le_refl _)
      rw [List.append_assoc, List.singleton_append]
      exact List.perm_middle.trans (hperm.cons _)
    · intro bs hres regs m hp f
      have hresR : Resolves bs rest := fun b hb' => hres b (List.mem_cons_of_mem _ hb')
      have hsB : blockOf bs (nm "sc" (fs1.next + 1)) = some sB := hres sB (List.mem_cons_self ..)
      obtain ⟨P, hpP, hold, k, htag, hsh, code, hcode, hpc⟩ := hp
      have hex := tagOps_exec (T := T) (call := call) (m := m) (n := fs.next) hpP
      have hag := tagRegs_agree (regs := regs) (n := fs.next) (a := P.address.toBitVec)
      cases f with
      | zero => exact OkOrFail.fail0
      | succ f =>
      rcases Nat.mod_two_eq_zero_or_one P.address.toNat with hq | hq
      · have hb0 := ofBool_even (a := P.address.toBitVec) (by
          simpa only [UInt64.toNat_toBitVec] using hq)
        obtain ⟨b, hbl, hba, hbs⟩ := (hobj hq hsh hcode hA hD).enter hresR
        rw [runFrom_condBr hex (bit := 0) (by simp [tagRegs, ofInt_one_64, hb0])
          (b := b) (regs₂ := tagRegs regs fs.next P.address.toBitVec)
          (enter_nil (by simpa using hbl) hba)]
        exact hbs _ m (fun n' hn' => hpc n' _ (by simp only at hn'; omega) hag) f
      · have hodd : (P.address.toBitVec &&& 1#64) = 1#64 := and_one_eq.mpr (by
          simpa only [UInt64.toNat_toBitVec] using hq)
        rw [runFrom_condBr hex (bit := 1) (by simp [tagRegs, ofInt_one_64, hodd])
          (b := sB) (regs₂ := tagRegs regs fs.next P.address.toBitVec)
          (enter_nil (by simpa using hsB) rfl)]
        cases f with
        | zero => exact OkOrFail.fail0
        | succ f =>
        -- the shifted box is the tag
        have hqk : P.address.toNat = boxWord k := by
          rcases htag with ⟨-, h⟩ | ⟨h, -, -⟩
          · exact h
          · omega
        have hk63 : k < 2 ^ 64 := htag.lt
        let r1 := tagRegs regs fs.next P.address.toBitVec
        let x := P.address.toBitVec >>> (1#64)
        let r2 := r1.set (nm "v" (fs1.next + 1 + 1)) (.int 64 (.val x))
        have hx : x.toNat = k := by
          simp only [x]
          rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
          simp only [UInt64.toNat_toBitVec, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
            Nat.shiftRight_eq_div_pow, Nat.pow_one]
          rw [hqk, boxWord]; omega
        have e1 : execOps T call sB.ops.toList (r1, m) = .ok (r2, m) := by
          have h1 : nm "v" fs.next ≠ nm "c" (fs.next + 1) := nm_ne digitFree_v digitFree_c (by omega)
          have h2 : nm "c" (fs.next + 1) ≠ nm "v" (fs.next + 2) := nm_ne digitFree_c digitFree_v (by omega)
          have h3 : nm "v" fs.next ≠ nm "v" (fs.next + 2) := nm_ne digitFree_v digitFree_v (by omega)
          have h4 : nm "c" (fs.next + 1) ≠ nm "v" (fs.next + 3) := nm_ne digitFree_c digitFree_v (by omega)
          have h5 : nm "v" fs.next ≠ nm "v" (fs.next + 3) := nm_ne digitFree_v digitFree_v (by omega)
          simp only [sB, boxBlock, r1, r2, x, tagRegs, execOps_cons, execOps_nil, execOp, Regs.int,
            Regs.set_other _ _ h1, Regs.set_other _ _ h2, Regs.set_other _ _ h3,
            Regs.set_other _ _ h4, Regs.set_other _ _ h5, Regs.set_same, dite_true, binopSem,
            LLVM.Int.lshr, Id.run, ofInt_one_64, Interp.bind_ok, List.toList_toArray]
          simp
        have hr2 : r2.int (nm "v" (fs1.next + 1 + 1)) 64 = some (.val x) :=
          Regs.int_of (by simp [r2])
        have hag2 : AgreeBelow fs.next regs r2 :=
          hag.trans (AgreeBelow.set digitFree_v (by omega) _)
        have hsw : runFrom T call bs (f + 1) sB.ops.toList sB.term r1 m =
            runFrom T call bs (f + 1) [] sB.term r2 m := by
          simp only [runFrom, e1, execOps_nil, Interp.bind_ok]
        rw [hsw]
        have hlk := plan_lookup hplan hcode
        have hgo : ∀ n', fs1.next + 3 ≤ n' → Pc code bs n' r2 m := fun n' hn' =>
          hpc n' r2 (by omega) hag2
        show OkOrFail (runFrom T call bs (f + 1) [] (.switch (nm "v" (fs1.next + 1 + 1)) (.i 64)
          ("dflt" ++ toString fs1.next)
          ((bitBoxAlts K s.2.1.toList).map fun (k, l, _) => (k, l))) r2 m) _
        cases hfind : ((bitBoxAlts K s.2.1.toList).map (fun (e : Nat × String × Nat) =>
            match e with | (k, l, _) => (k, l))).find? (fun c => BitVec.ofNat 64 c.1 == x) with
        | some kl =>
          obtain ⟨hmem, hpk⟩ := List.mem_of_find?_eq_some hfind, List.find?_some hfind
          obtain ⟨e, he, hekl⟩ := List.mem_map.mp hmem
          obtain ⟨k', l, j⟩ := e
          simp only at hekl; subst hekl
          have heA : (k', l, j) ∈ s.2.1.toList := (List.mem_filter.mp he).1
          have hk' : k' < 2 ^ 64 := hw j k' (hplan.idx _ heA).2
          have hkx : k' = k := by
            have := beq_iff_eq.mp hpk
            rw [← hx, ← this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk']
          obtain ⟨b, hbl, hba, hbs⟩ := (hA _ heA code (hlk.1 _ heA hkx)).enter hresR
          rw [runFrom_switch_to hr2 (b := b)
            (by rw [hfind]; simp only [Option.map_some, Option.getD_some]; exact hbl) hba]
          exact hbs r2 m hgo f
        | none =>
          have hno : ∀ e ∈ s.2.1.toList, e.1 ≠ k := by
            intro e he hek
            have := List.find?_eq_none.mp hfind (e.1, e.2.1)
              (List.mem_map.mpr ⟨e, hbox hq hsh e he hek, rfl⟩)
            apply this
            simp only [beq_iff_eq]; rw [hek, ← hx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
          obtain ⟨jd, hjd, hcd⟩ := hlk.2 hno
          obtain ⟨b, hbl, hba, hbs⟩ := (hD jd hjd code hcd).enter hresR
          rw [runFrom_switch_to hr2 (b := b)
            (by rw [hfind]; simp only [Option.map_none, Option.getD_none]; exact hbl) hba]
          exact hbs r2 m hgo f

/-- **`cases` on an object for both values of the flag** (`genCode_casesB` after the variable): the
    precondition of `objCases_spec`, with `ShapeAt` when the bit form is generated. -/
theorem objCasesB_spec (gen : Code .impure → GenM Unit) (cs : Cases .impure) (p : String)
    (bit : Bool) (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (Pc : Code .impure → List MBlock → Nat → Regs → MemoryState → Prop)
    (Q : RuntimeValue → MemoryState → Prop)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size),
      CTriple ctx T call (gen cs.alts[j].getCode) (Pc cs.alts[j].getCode) Q)
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩) :
    CTriple ctx T call (match bitPlanIf bit .obj cs with
        | none => objTag p >>= fun tg => casesTail gen cs tg 64
        | some K => bitTest p >>= fun r => casesBit gen cs r K)
      (fun bs n regs m => ∃ P, regs p = some (.addr (.val P)) ∧ OldName n p ∧ ∃ k,
        TagAt m P.address.toNat k ∧
        (bitPlanIf bit .obj cs ≠ none → ShapeAt cs P.address.toNat k) ∧
        ∃ code, altForTag cs.alts.toList k = some code ∧
        ∀ n' regs', n ≤ n' → AgreeBelow n regs regs' → Pc code bs n' regs' m) Q := by
  cases hK : bitPlanIf bit .obj cs with
  | none =>
    refine CTriple.conseq (objCases_spec gen cs p hw Pc Q hgen hT8) ?_ (fun _ _ h => h)
    rintro bs n regs m ⟨P, h1, h2, k, h3, -, h4⟩
    exact ⟨P, h1, h2, k, h3, h4⟩
  | some K =>
    refine CTriple.conseq (objCasesBit_spec gen cs p (bitPlanIf_some hK).2 hw Pc Q hgen) ?_
      (fun _ _ h => h)
    rintro bs n regs m ⟨P, h1, h2, k, h3, h4, h5⟩
    exact ⟨P, h1, h2, k, h3, h4 (by simp), h5⟩

end PureVeir.Proof
