module

public import PureVeir.Proof.CasesTail
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# `cases` on an object discriminant, several alternatives

`cases_dispatch_tag`: from the first block through `sc` (box word) or `ob` (tag byte of the
header) into the tag block with the tag bound to its argument (the straight-line simulation `cases_dispatch`, stopped
before the switch). `objCases_spec`: `objTag p` followed by `casesTail` as a `CTriple`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- From the first block through `sc` or `ob` and the tag block to the alternative's block. -/
theorem cases_dispatch_tag {T : MTy → TypeAttr} {call : CallOracle} {bs : List MBlock} {f : Nat}
    {regs : Regs} {m : MemoryState} {p : String} {n k : Nat} {P : Pointer} {tagB : MBlock}
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    (hp : regs p = some (.addr (.val P))) (hold : OldName n p) (htag : TagAt m P.address.toNat k)
    (hsc : blockOf bs (nm "sc" (n + 4)) = some (scBlock n))
    (hob : blockOf bs (nm "ob" (n + 5)) = some (obBlock p n))
    (htg : blockOf bs (nm "tag" (n + 6)) = some tagB)
    (hargs : tagB.args = [(nm "t" (n + 11), .i 64)]) :
    ∃ regs', AgreeBelow n regs regs' ∧ regs' (nm "t" (n + 11)) = some (.int 64 (.val (BitVec.ofNat 64 k))) ∧
      runFrom T call bs (f + 2) (tagOps p n)
          (.condBr (nm "v" (n + 3)) (nm "sc" (n + 4)) [] (nm "ob" (n + 5)) []) regs m =
        runFrom T call bs f tagB.ops.toList tagB.term regs' m := by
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
    rw [runFrom_condBr hex (bit := 1) (by simp [tagRegs, ofInt_one_64, hodd])
      (b := scBlock n) (regs₂ := r1) ⟨by simpa using hsc, rfl⟩]
    show runFrom T call bs (f + 1) (scBlock n).ops.toList
      (.br (nm "tag" (n + 6)) [(nm "v" (n + 7), .i 64)]) r1 m = _
    rw [runFrom_br e1 (vs := [.int 64 (.val x)]) (b := tagB) (regs₂ := r3)
      (by simp only [List.mapM_cons, List.mapM_nil, r2, Regs.set_same]; rfl) ⟨htg, by rw [hargs]; rfl⟩]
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
      simp only [obBlock, List.toList_toArray, execOps_cons, execOps_nil, execOp, hr1p, gepSem_val,
        Interp.bind_ok, Regs.set_same, hload]
      simp only [Interp.pure_eq, Interp.bind_ok, execOps_cons, execOps_nil, execOp, Regs.set_same,
        castSem, LLVM.Int.zext, Id.run]
      simp only [Nat.lt_irrefl, and_self, Nat.reduceLT, dite_true, Bool.false_and, Bool.false_eq_true, ite_false,
        Interp.bind_ok, r2, y]
      rfl
    have hb0 : BitVec.ofBool (P.address.toBitVec &&& 1#64 == 1#64) = 0#1 := by
      have : (P.address.toBitVec &&& 1#64 == 1#64) = false := by simpa using heven
      rw [this]; rfl
    rw [runFrom_condBr hex (bit := 0) (by simp [tagRegs, ofInt_one_64, hb0])
      (b := obBlock p n) (regs₂ := r1) ⟨by simpa using hob, rfl⟩]
    show runFrom T call bs (f + 1) (obBlock p n).ops.toList
      (.br (nm "tag" (n + 6)) [(nm "v" (n + 10), .i 64)]) r1 m = _
    rw [runFrom_br e1 (vs := [.int 64 (.val y)]) (b := tagB) (regs₂ := r3)
      (by simp only [List.mapM_cons, List.mapM_nil, r2, Regs.set_same]; rfl) ⟨htg, by rw [hargs]; rfl⟩]

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

theorem digitFree_sc : DigitFree "sc" := by simp [DigitFree]
theorem digitFree_ob : DigitFree "ob" := by simp [DigitFree]
theorem digitFree_tag : DigitFree "tag" := by simp [DigitFree]

theorem TagAt.lt {m : MemoryState} {q k : Nat} (h : TagAt m q k) : k < 2 ^ 64 := by
  rcases h with ⟨hk, -⟩ | ⟨-, -, hs⟩
  · omega
  · have := hs.1; simp at this; omega

/-- Object discriminant: the tag computation, the switch, the alternatives. -/
theorem objCases_spec (gen : Code .impure → GenM Unit) (cs : Cases .impure) (p : String)
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (Pc : Code .impure → List MBlock → Nat → Regs → MemoryState → Prop)
    (Q : RuntimeValue → MemoryState → Prop)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size),
      CTriple ctx T call (gen cs.alts[j].getCode) (Pc cs.alts[j].getCode) Q)
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩) :
    CTriple ctx T call (objTag p >>= fun tg => casesTail gen cs tg 64)
      (fun bs n regs m => ∃ P, regs p = some (.addr (.val P)) ∧ OldName n p ∧ ∃ k,
        TagAt m P.address.toNat k ∧ ∃ code, altForTag cs.alts.toList k = some code ∧
        ∀ n' regs', n ≤ n' → AgreeBelow n regs regs' → Pc code bs n' regs' m) Q := by
  intro fs ms fs' ms' h
  obtain ⟨tg, fsT, msT, hT, h⟩ := GenM.bind_ok h
  rw [objTag_run] at hT; cases hT
  obtain ⟨hn, new, term, more, hb, hl, hsem⟩ :=
    casesTail_spec gen cs (nm "t" (fs.next + 11)) 64 hw Pc Q hgen _ _ _ _ h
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
  · intro bs hres regs m hp f
    obtain ⟨P, hpP, hold, k, htag, code, hcode, hpc⟩ := hp
    match f with
    | 0 => exact OkOrFail.fail0
    | 1 =>
      refine .inl ⟨none, ?_⟩
      simp only [runFrom, tagOps_exec hpP, Interp.bind_ok, tagRegs, Regs.set_same]
      split <;> (try split) <;> (try split) <;> rfl
    | f + 2 =>
      have hsc := hres (scBlock fs.next) (by simp)
      have hob := hres (obBlock p fs.next) (by simp)
      have htg := hres tagB (by simp)
      obtain ⟨r3, hag, hr3, heq⟩ := cases_dispatch_tag (f := f) hT8 hpP hold htag hsc hob htg rfl
      have hops : tagB.ops.toList = new := by simp [tagB, closeBlock, objTagState]
      have hterm : tagB.term = term := rfl
      rw [heq, hops, hterm]
      refine hsem bs (fun b hb' => hres b (by simp [hb'])) r3 m ⟨BitVec.ofNat 64 k, Regs.int_of hr3,
        code, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htag.lt]; exact hcode,
        fun n' hn' => hpc n' r3 (by simp only [objTagState] at hn'; omega) hag⟩ f
      |>.mono fun s h => h

end PureVeir.Proof
