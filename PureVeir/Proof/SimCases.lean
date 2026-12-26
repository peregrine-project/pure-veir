module

public import PureVeir.Proof.SimDeclT
public import PureVeir.Theory.Equations
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# `cases` on a constructor tag

A `cases` with one constructor alternative on an object discriminant (the form `toImpure` gives a
structure match, e.g. `Pt.swap`): the emitter computes the tag (`objTag`: a box word's payload,
or the tag byte of the header), switches on it, and emits the alternative in a block of its own;
the default block is `unreachable`. The function then has several blocks, run by `runFrom`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The operations that compute the low bit of the discriminant `p` at counter `n`. -/
def tagOps (p : String) (n : Nat) : List MOp :=
  [.cast (nm "v" n) "ptrtoint" .ptr (.i 64) p, .const (nm "c" (n + 1)) (.i 64) 1,
   .binop (nm "v" (n + 2)) "and" (.i 64) (nm "v" n) (nm "c" (n + 1)),
   .icmp (nm "v" (n + 3)) 0 (.i 64) (nm "v" (n + 2)) (nm "c" (n + 1))]

/-- The block of the box words: the payload. -/
def scBlock (n : Nat) : MBlock :=
  { label := nm "sc" (n + 4), args := [],
    ops := #[.binop (nm "v" (n + 7)) "lshr" (.i 64) (nm "v" n) (nm "c" (n + 1))],
    term := .br (nm "tag" (n + 6)) [(nm "v" (n + 7), .i 64)] }

/-- The block of the objects: the tag byte of the header. -/
def obBlock (p : String) (n : Nat) : MBlock :=
  { label := nm "ob" (n + 5), args := [],
    ops := #[.gep (nm "a" (n + 8)) p ((7 : Nat) : Int), .load (nm "v" (n + 9)) (.i 8) (nm "a" (n + 8)),
      .cast (nm "v" (n + 10)) "zext" (.i 8) (.i 64) (nm "v" (n + 9))],
    term := .br (nm "tag" (n + 6)) [(nm "v" (n + 10), .i 64)] }

/-- The state after `objTag p`. -/
def objTagState (p : String) (fs : FnState) : FnState :=
  { next := fs.next + 12,
    blocks := ((fs.blocks.push
      { label := fs.cur, args := fs.curArgs, ops := fs.ops ++ (tagOps p fs.next).toArray,
        term := .condBr (nm "v" (fs.next + 3)) (nm "sc" (fs.next + 4)) [] (nm "ob" (fs.next + 5)) [] }).push
      (scBlock fs.next)).push (obBlock p fs.next),
    cur := nm "tag" (fs.next + 6), curArgs := [(nm "t" (fs.next + 11), .i 64)], ops := #[] }

theorem objTag_run (ctx : FnCtx) (p : String) (fs : FnState) (ms : ModState) :
    objTag p ctx fs ms = .ok ((nm "t" (fs.next + 11), objTagState p fs), ms) := by
  rfl

/-- `cases` with one constructor alternative, as the emitter runs it (the loop over the
    alternatives unrolled). -/
def cases1Tail (env : Compiler.Env) (i : CtorInfo) (code : Code .impure) (tg : String) (w : Nat) :
    GenM Unit :=
  fresh "alt" >>= fun la => fresh "dflt" >>= fun ld =>
    terminate (.switch tg (.i w) ld [(i.cidx, la)]) >>= fun _ => startBlock la [] >>= fun _ =>
    (if h : 0 < (#[Alt.ctorAlt i code] : Array (Alt .impure)).size then
        genCode env code >>= fun _ => pure (ForInStep.yield PUnit.unit)
      else pure (ForInStep.yield PUnit.unit)) >>= fun r =>
    (match r with
      | .done b => pure b
      | .yield b => pure b) >>= fun _ =>
    startBlock ld [] >>= fun _ => terminate .unreachable

def cases1Raw (env : Compiler.Env) (x : FVarId) (i : CtorInfo) (code : Code .impure) : GenM Unit :=
  env.var x >>= fun px => match px.2 with
  | .u w => cases1Tail env i code px.1 w
  | .obj => objTag px.1 >>= fun tg => cases1Tail env i code tg 64

/-- `cases` with one constructor alternative. -/
def cases1Gen (env : Compiler.Env) (x : FVarId) (k : Nat) (body : GenM Unit) : GenM Unit := do
  let (p, t) ← env.var x
  let (tag, w) ← match t with
    | .u w => pure (p, w)
    | .obj => do pure (← objTag p, 64)
  let la ← fresh "alt"
  let ld ← fresh "dflt"
  terminate (.switch tag (.i w) ld [(k, la)])
  startBlock la []
  body
  startBlock ld []
  terminate .unreachable

theorem cases1Raw_eq (env : Compiler.Env) (x : FVarId) (i : CtorInfo) (code : Code .impure) :
    cases1Raw env x i code = cases1Gen env x i.cidx (genCode env code) := by
  simp only [cases1Raw, cases1Tail, cases1Gen, dif_pos (show 0 < (#[Alt.ctorAlt i code] : Array (Alt .impure)).size from Nat.zero_lt_one),
    bind_assoc, pure_bind]

theorem genCode_cases1 (env : Compiler.Env) (tn : Name) (rt : Expr) (x : FVarId) (i : CtorInfo)
    (code : Code .impure) (ctx : FnCtx) (fs : FnState) (ms : ModState) :
    (genCode env (.cases (.mk tn rt x #[.ctorAlt i code]))) ctx fs ms =
      cases1Gen env x i.cidx (genCode env code) ctx fs ms := by
  rw [← cases1Raw_eq, genCode]
  simp only [Cases.discr, Cases.alts, Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.size,
    List.size_toArray, List.length_cons, List.length_nil]
  simp only [Nat.zero_add, Nat.add_one_sub_one, Nat.div_one, List.range'_succ, List.range'_zero, List.forIn'_cons, List.forIn'_nil]
  simp only [List.getElem_toArray, List.getElem_cons_zero, Array.contains_empty, Bool.not_false,
    ite_true, bind_assoc, pure_bind, Array.push_empty]
  simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil,
    List.map_cons, List.map_nil, List.getElem_cons_zero, Alt.getCode, bind_assoc, pure_bind]
  unfold cases1Raw
  refine congrArg (fun g : GenM Unit => g ctx fs ms) (congrArg (bind (env.var x)) (funext fun px => ?_))
  rcases px with ⟨p, _ | w⟩
  · dsimp only
    unfold cases1Tail
    iterate 5 refine congrArg (bind _) (funext fun _ => ?_)
    refine congr (congrArg bind ?_) (funext fun r => ?_)
    · rfl
    · cases r <;> rfl
  · dsimp only
    unfold cases1Tail
    iterate 4 refine congrArg (bind _) (funext fun _ => ?_)
    refine congr (congrArg bind ?_) (funext fun r => ?_)
    · rfl
    · cases r <;> rfl

/-! ## Steps of `runFrom` -/

theorem nm_ne {p q : String} {i j : Nat} (hp : DigitFree p) (hq : DigitFree q) (h : i ≠ j) :
    nm p i ≠ nm q j := fun e => h (fresh_ne hp hq e)

/-- Enter the block `l` with the values `vs`. -/
def Enter (bs : List MBlock) (l : String) (regs : Regs) (vs : List RuntimeValue) (b : MBlock)
    (regs' : Regs) : Prop :=
  blockOf bs l = some b ∧ bindInto regs b.args vs = some regs'

theorem runFrom_br {T : MTy → TypeAttr} {call : CallOracle} {bs : List MBlock} {f : Nat}
    {ops : List MOp} {l : String} {args : List MArg} {regs regs₁ regs₂ : Regs}
    {m m₁ : MemoryState} {vs : List RuntimeValue} {b : MBlock}
    (hops : execOps T call ops (regs, m) = .ok (regs₁, m₁))
    (hargs : args.mapM (fun a => regs₁ a.1) = some vs) (he : Enter bs l regs₁ vs b regs₂) :
    runFrom T call bs (f + 1) ops (.br l args) regs m =
      runFrom T call bs f b.ops.toList b.term regs₂ m₁ := by
  simp only [runFrom, hops, Interp.bind_ok, hargs, he.1, he.2]

theorem runFrom_condBr {T : MTy → TypeAttr} {call : CallOracle} {bs : List MBlock} {f : Nat}
    {ops : List MOp} {c lt le : String} {regs regs₁ regs₂ : Regs}
    {m m₁ : MemoryState} {b : MBlock} {bit : BitVec 1}
    (hops : execOps T call ops (regs, m) = .ok (regs₁, m₁))
    (hc : regs₁ c = some (.int 1 (.val bit)))
    (he : Enter bs (if bit = 1 then lt else le) regs₁ [] b regs₂) :
    runFrom T call bs (f + 1) ops (.condBr c lt [] le []) regs m =
      runFrom T call bs f b.ops.toList b.term regs₂ m₁ := by
  simp only [runFrom, hops, Interp.bind_ok, hc]
  by_cases hb : bit = 1
  · simp only [hb, ite_true] at he ⊢
    simp only [List.mapM_nil, Option.pure_def, he.1, he.2]
  · simp only [hb, ite_false] at he ⊢
    simp only [List.mapM_nil, Option.pure_def, he.1, he.2]

theorem runFrom_switch {T : MTy → TypeAttr} {call : CallOracle} {bs : List MBlock} {f : Nat}
    {ops : List MOp} {v ld la : String} {k : Nat} {regs regs₁ regs₂ : Regs}
    {m m₁ : MemoryState} {b : MBlock} {x : BitVec 64}
    (hops : execOps T call ops (regs, m) = .ok (regs₁, m₁))
    (hv : regs₁ v = some (.int 64 (.val x))) (hx : BitVec.ofNat 64 k = x)
    (he : Enter bs la regs₁ [] b regs₂) :
    runFrom T call bs (f + 1) ops (.switch v (.i 64) ld [(k, la)]) regs m =
      runFrom T call bs f b.ops.toList b.term regs₂ m₁ := by
  simp only [runFrom, hops, Interp.bind_ok, Regs.int_of hv, hx, List.find?_cons, beq_self_eq_true,
    Option.map_some, Option.getD_some, List.mapM_nil, Option.pure_def, he.1, he.2]

/-! ## The tag computation -/

theorem digitFree_t : DigitFree "t" := by simp [DigitFree]

/-- The registers after the first block's tag operations. -/
def tagRegs (regs : Regs) (n : Nat) (a : BitVec 64) : Regs :=
  (((regs.set (nm "v" n) (.int 64 (.val a))).set (nm "c" (n + 1)) (cInt 64 1)).set
    (nm "v" (n + 2)) (.int 64 (.val (a &&& BitVec.ofInt 64 1)))).set (nm "v" (n + 3))
    (.int 1 (.val (BitVec.ofBool (a &&& BitVec.ofInt 64 1 == BitVec.ofInt 64 1))))

theorem tagOps_exec {T : MTy → TypeAttr} {call : CallOracle} {regs : Regs} {m : MemoryState}
    {p : String} {n : Nat} {P : Pointer} (hp : regs p = some (.addr (.val P))) :
    execOps T call (tagOps p n) (regs, m) = .ok (tagRegs regs n P.address.toBitVec, m) := by
  have h1 : nm "v" n ≠ nm "c" (n + 1) := nm_ne digitFree_v digitFree_c (by omega)
  have h2 : nm "c" (n + 1) ≠ nm "v" (n + 2) := nm_ne digitFree_c digitFree_v (by omega)
  have h3 : nm "v" (n + 2) ≠ nm "v" (n + 3) := nm_ne digitFree_v digitFree_v (by omega)
  have h4 : nm "c" (n + 1) ≠ nm "v" (n + 3) := nm_ne digitFree_c digitFree_v (by omega)
  simp only [tagOps, execOps_cons, execOps_nil, execOp, hp, castSem, LLVM.Ptr.toInt, Interp.bind_ok]
  simp only [Regs.int, Regs.set_same, Regs.set_other _ _ h1, Regs.set_other _ _ h2,
    Regs.set_other _ _ h3, Regs.set_other _ _ h4, dite_true, execOps_cons, execOps_nil, execOp, Id.run, binopSem, LLVM.Int.and, LLVM.IntPred.fromNat, LLVM.Int.icmp,
    LLVM.IntPred.eval, Interp.bind_ok]
  rfl

theorem tagRegs_agree {regs : Regs} {n : Nat} {a : BitVec 64} :
    AgreeBelow n regs (tagRegs regs n a) :=
  (((AgreeBelow.set digitFree_v (Nat.le_refl n) _).trans
    (AgreeBelow.set digitFree_c (by omega) _)).trans (AgreeBelow.set digitFree_v (by omega) _)).trans
    (AgreeBelow.set digitFree_v (by omega) _)

/-- The block that receives the tag and switches on it (one alternative `k`). -/
def tagBlock (n k : Nat) : MBlock :=
  { label := nm "tag" (n + 6), args := [(nm "t" (n + 11), .i 64)], ops := #[],
    term := .switch (nm "t" (n + 11)) (.i 64) (nm "dflt" (n + 13)) [(k, nm "alt" (n + 12))] }

/-- The discriminant at address `q` has tag `k`: a box word, or an even, non-null address whose
    header byte 7 (`m_tag`) is `k`. -/
def TagAt (m : MemoryState) (q k : Nat) : Prop :=
  (k < 2 ^ 63 ∧ q = boxWord k) ∨ (q % 2 = 0 ∧ q ≠ 0 ∧ ScalarAt m (q + 7) 1 k)

theorem ofInt_one_64 : BitVec.ofInt 64 1 = 1#64 := by decide

theorem and_one_eq {a : BitVec 64} : (a &&& 1#64) = 1#64 ↔ a.toNat % 2 = 1 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at this
    rw [Nat.and_one_is_mod] at this
    simpa using this
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.and_one_is_mod]
    simpa using h

theorem enter_nil {bs : List MBlock} {l : String} {regs : Regs} {b : MBlock}
    (hb : blockOf bs l = some b) (ha : b.args = []) : Enter bs l regs [] b regs :=
  ⟨hb, by rw [ha]; rfl⟩

/-- From the first block through `sc` or `ob` and the tag block to the alternative's block. -/
theorem cases_dispatch {T : MTy → TypeAttr} {call : CallOracle} {bs : List MBlock} {f : Nat}
    {regs : Regs} {m : MemoryState} {p : String} {n k : Nat} {P : Pointer} {altB : MBlock}
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    (hp : regs p = some (.addr (.val P))) (hold : OldName n p) (htag : TagAt m P.address.toNat k)
    (hsc : blockOf bs (nm "sc" (n + 4)) = some (scBlock n))
    (hob : blockOf bs (nm "ob" (n + 5)) = some (obBlock p n))
    (htg : blockOf bs (nm "tag" (n + 6)) = some (tagBlock n k))
    (halt : blockOf bs (nm "alt" (n + 12)) = some altB) (hargs : altB.args = []) :
    ∃ regs', AgreeBelow n regs regs' ∧
      runFrom T call bs (f + 3) (tagOps p n)
          (.condBr (nm "v" (n + 3)) (nm "sc" (n + 4)) [] (nm "ob" (n + 5)) []) regs m =
        runFrom T call bs f altB.ops.toList altB.term regs' m := by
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
    refine ⟨r3, ?_, ?_⟩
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
    show runFrom T call bs (f + 1 + 1) (scBlock n).ops.toList
      (.br (nm "tag" (n + 6)) [(nm "v" (n + 7), .i 64)]) r1 m = _
    rw [runFrom_br e1 (vs := [.int 64 (.val x)]) (b := tagBlock n k) (regs₂ := r3)
      (by simp only [List.mapM_cons, List.mapM_nil, r2, Regs.set_same]; rfl) ⟨htg, rfl⟩]
    show runFrom T call bs (f + 1) [] (.switch (nm "t" (n + 11)) (.i 64) (nm "dflt" (n + 13))
      [(k, nm "alt" (n + 12))]) r3 m = _
    refine runFrom_switch (by rfl) (x := x) (by simp [r3]) ?_ (enter_nil halt hargs)
    apply BitVec.eq_of_toNat_eq
    have hx : x.toNat = P.address.toNat / 2 := by
      simp only [x]
      rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
      simp [Nat.shiftRight_eq_div_pow]
    rw [BitVec.toNat_ofNat, hx, hq, boxWord]
    omega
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
    refine ⟨r3, ?_, ?_⟩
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
    show runFrom T call bs (f + 1 + 1) (obBlock p n).ops.toList
      (.br (nm "tag" (n + 6)) [(nm "v" (n + 10), .i 64)]) r1 m = _
    rw [runFrom_br e1 (vs := [.int 64 (.val y)]) (b := tagBlock n k) (regs₂ := r3)
      (by simp only [List.mapM_cons, List.mapM_nil, r2, Regs.set_same]; rfl) ⟨htg, rfl⟩]
    show runFrom T call bs (f + 1) [] (.switch (nm "t" (n + 11)) (.i 64) (nm "dflt" (n + 13))
      [(k, nm "alt" (n + 12))]) r3 m = _
    refine runFrom_switch (by rfl) (x := y) (by simp [r3]) ?_ (enter_nil halt hargs)
    apply BitVec.eq_of_toNat_eq
    simp only [y, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth]
    omega

/-! ## The generator side of `cases1Gen` on an object discriminant -/

/-- The first block: the current block, ended by the tag operations and the branch on the low
    bit. -/
def firstBlock (p : String) (fs : FnState) : MBlock :=
  { label := fs.cur, args := fs.curArgs, ops := fs.ops ++ (tagOps p fs.next).toArray,
    term := .condBr (nm "v" (fs.next + 3)) (nm "sc" (fs.next + 4)) [] (nm "ob" (fs.next + 5)) [] }

/-- The state in which the alternative is generated. -/
def altState (p : String) (k : Nat) (fs : FnState) : FnState :=
  { next := fs.next + 14,
    blocks := (((fs.blocks.push (firstBlock p fs)).push (scBlock fs.next)).push
      (obBlock p fs.next)).push (tagBlock fs.next k),
    cur := nm "alt" (fs.next + 12), curArgs := [], ops := #[] }

/-- The default block. -/
def dfltBlock (n : Nat) : MBlock :=
  { label := nm "dflt" (n + 13), args := [], ops := #[], term := .unreachable }

/-- The state after the default block. -/
def dfltState (n : Nat) (fs : FnState) : FnState :=
  { fs with blocks := fs.blocks.push (dfltBlock n), cur := "dead", curArgs := [], ops := #[] }

theorem cases1Gen_run {env : Compiler.Env} {x : FVarId} {k : Nat} {body : GenM Unit}
    {p : String} (henv : env.vars[x]? = some (p, .obj)) (ctx : FnCtx) (fs : FnState)
    (ms : ModState) :
    cases1Gen env x k body ctx fs ms =
      (body ctx (altState p k fs) ms).bind fun r => .ok (((), dfltState fs.next r.1.2), r.2) := by
  simp only [cases1Gen, Compiler.Env.var, henv]
  rfl

theorem cases1Gen_ok {env : Compiler.Env} {x : FVarId} {k : Nat} {body : GenM Unit}
    {p : String} (henv : env.vars[x]? = some (p, .obj)) {ctx : FnCtx} {fs fs' : FnState}
    {ms ms' : ModState} (h : cases1Gen env x k body ctx fs ms = .ok (((), fs'), ms')) :
    ∃ fs₂, body ctx (altState p k fs) ms = .ok (((), fs₂), ms') ∧ fs' = dfltState fs.next fs₂ := by
  rw [cases1Gen_run henv] at h
  cases hb : body ctx (altState p k fs) ms with
  | error e => rw [hb] at h; cases h
  | ok r =>
    rw [hb] at h
    obtain ⟨⟨⟨⟩, fs₂⟩, ms₂⟩ := r
    simp only [Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨-, rfl⟩, rfl⟩ := h
    exact ⟨fs₂, rfl, rfl⟩

theorem runFrom_ret_ok {T : MTy → TypeAttr} {call : CallOracle} {bs : List MBlock} {f : Nat}
    {ops : List MOp} {v : String} {ty : MTy} {regs : Regs} {m : MemoryState}
    {Q : RuntimeValue → MemoryState → Prop}
    (h : OkOrFail (execOps T call ops (regs, m)) fun s => ∃ rv, s.1 v = some rv ∧ Q rv s.2) :
    OkOrFail (runFrom T call bs (f + 1) ops (.ret (v, ty)) regs m) fun s => Q s.1 s.2 := by
  simp only [runFrom]
  refine OkOrFail.bind h fun s ⟨rv, hv, hq⟩ => ?_
  obtain ⟨r, m'⟩ := s
  simp only at hv hq ⊢
  simp only [hv]
  exact OkOrFail.ok hq

/-- **`cases` with one constructor alternative on an object discriminant.** The generator appends
    the first block (tag operations, branch on the low bit), the blocks `sc` and `ob`, the tag
    block with the switch, the alternative's block and the `unreachable` default block. Run from
    the first block's new operations, with the discriminant's tag equal to the alternative's
    constructor index, the function reaches the alternative's block and gives its result. -/
theorem sim_cases1 {ι : Type} [Inhabited ι] {T : MTy → TypeAttr} {call : CallOracle}
    {ctx : FnCtx} {env : Compiler.Env} {x : FVarId} {k : Nat} {body : GenM Unit} {p : String}
    {Pb : ι → Nat → Regs → MemoryState → Prop} {Qb : ι → RuntimeValue → MemoryState → Prop}
    (hbody : ∀ j, RetTriple ctx T call body (Pb j) (Qb j)) (henv : env.vars[x]? = some (p, .obj))
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩) :
    ∀ fs ms fs' ms', cases1Gen env x k body ctx fs ms = .ok (((), fs'), ms') →
      ∃ altB, fs'.blocks = (((((fs.blocks.push (firstBlock p fs)).push (scBlock fs.next)).push
          (obBlock p fs.next)).push (tagBlock fs.next k)).push altB).push (dfltBlock fs.next) ∧
        altB.label = nm "alt" (fs.next + 12) ∧
        ∀ bs, blockOf bs (nm "sc" (fs.next + 4)) = some (scBlock fs.next) →
          blockOf bs (nm "ob" (fs.next + 5)) = some (obBlock p fs.next) →
          blockOf bs (nm "tag" (fs.next + 6)) = some (tagBlock fs.next k) →
          blockOf bs (nm "alt" (fs.next + 12)) = some altB →
          ∀ j regs m P, regs p = some (.addr (.val P)) → OldName fs.next p →
            TagAt m P.address.toNat k →
            (∀ regs', AgreeBelow fs.next regs regs' → Pb j (fs.next + 14) regs' m) →
            ∀ f, OkOrFail (runFrom T call bs (f + 4) (tagOps p fs.next) (firstBlock p fs).term regs m)
              fun s => Qb j s.1 s.2 := by
  intro fs ms fs' ms' h
  obtain ⟨fs₂, hb, rfl⟩ := cases1Gen_ok henv h
  obtain ⟨new, v, ty, hblocks, -⟩ := hbody default _ _ _ _ hb
  refine ⟨retBlock (altState p k fs) new v ty, ?_, rfl, ?_⟩
  · simp only [dfltState, hblocks, altState]
  intro bs hsc hob htg halt j regs m P hp hold htag hpre f
  obtain ⟨new', v', ty', hblocks', hsem⟩ := hbody j _ _ _ _ hb
  obtain ⟨rfl, rfl⟩ := retBlock_inj (hblocks.symm.trans hblocks')
  obtain ⟨regs', hag, heq⟩ := cases_dispatch (f := f + 1) hT8 hp hold htag hsc hob htg halt rfl
  show OkOrFail (runFrom T call bs (f + 1 + 3) (tagOps p fs.next)
    (.condBr (nm "v" (fs.next + 3)) (nm "sc" (fs.next + 4)) [] (nm "ob" (fs.next + 5)) []) regs m) _
  rw [heq]
  have hs := hsem regs' m (hpre regs' hag)
  show OkOrFail (runFrom T call bs (f + 1) ((#[] : Array MOp) ++ new.toArray).toList (.ret (v, ty)) regs' m) _
  rw [show ((#[] : Array MOp) ++ new.toArray).toList = new by simp]
  exact runFrom_ret_ok hs

/-- The tag byte of a header. -/
theorem tagByte {m : MemoryState} {q t o : Nat} (h : HeaderAt m q t o) : ScalarAt m (q + 7) 1 t := by
  obtain ⟨ht, ho, ⟨-, hh, hbytes⟩, -⟩ := h
  refine ⟨by simpa using ht, ?_, ?_⟩
  · obtain ⟨ob, hm, hl, hf, h1, h2, h3⟩ := hh
    simp only [leBytes_length] at h2
    exact ⟨ob, hm, hl, hf, by omega, by simp; omega, h3⟩
  · intro i hi
    simp only [leBytes_length] at hi
    obtain rfl : i = 0 := by omega
    have := hbytes 7 (by simp)
    simp only [Nat.add_zero, leBytes_getElem] at this ⊢
    rw [this]
    congr 2
    simp only [headerWord, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    have : o * 2 ^ 48 < 2 ^ 56 := by omega
    omega

/-! ## The source side -/

theorem evalCode_cases1_inv {Pg : IProg} {kf : Nat} {ρ : IEnv} {tn : Name} {rt : Expr}
    {x : FVarId} {i : CtorInfo} {code : Code .impure} {w : IVal}
    (h : evalCode Pg (kf + 1) ρ (.cases (.mk tn rt x #[.ctorAlt i code])) = .ok w) :
    ∃ v, ρ.find? x = some v ∧ tagOf v = some i.cidx ∧ evalCode Pg kf ρ code = .ok w := by
  rw [evalCode_cases] at h
  simp only [Cases.discr, Cases.alts] at h
  cases hv : ρ.find? x with
  | none => rw [hv] at h; cases h
  | some v =>
    rw [hv] at h
    cases ht : tagOf v with
    | none => simp only [Option.bind_some, ht] at h; cases h
    | some t =>
      simp only [Option.bind_some, ht] at h
      by_cases hc : i.cidx = t
      · subst hc
        simp only [altForTag, List.findSome?_cons, List.findSome?_nil, beq_self_eq_true, ite_true,
          Option.orElse_some] at h
        exact ⟨v, rfl, ht, h⟩
      · have hc' : (i.cidx == t) = false := by simpa using hc
        simp only [altForTag, List.findSome?_cons, List.findSome?_nil, hc', Bool.false_eq_true,
          ite_false, Option.orElse_none] at h
        cases h

/-- **`cases` with one constructor alternative, source to target.** The alternative is a
    straight-line block (`Straight`, as `sim_code`), the discriminant an object variable bound to
    a constructor value. Premises beyond `sim_code`'s: the labels `sc`, `ob`, `tag`, `alt` resolve
    to the generated blocks in the function's block list `bs` (`hres`); object headers lie at
    even, non-null addresses (`hal`, alignment, not part of `RObj`). -/
theorem sim_cases_obj {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}
    {R : RtCtx} [NoKinds R] {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (hloop : ctx.loop = none)
    (hret : ctx.selfRet = .obj) (hctx : ctx.prog = Pg) (K : Nat)
    (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < K → CallSpec R Pg call g k)
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    {tn : Name} {rt : Expr} {x : FVarId} {i : CtorInfo} {code : Code .impure}
    (hstr : Straight Pg code) {env : Compiler.Env} (hobj : ObjEnv env) {p : String}
    (henv : env.vars[x]? = some (p, .obj)) {ρ : IEnv} {w : IVal} {kf : Nat} (hkK : kf ≤ K)
    (hdisc : ∀ v, ρ.find? x = some v → ∃ ci os sc, v = .ctor ci os sc) :
    ∀ fs ms fs' ms', (genCode env (.cases (.mk tn rt x #[.ctorAlt i code]))) ctx fs ms =
        .ok (((), fs'), ms') →
      ∃ altB, fs'.blocks = (((((fs.blocks.push (firstBlock p fs)).push (scBlock fs.next)).push
          (obBlock p fs.next)).push (tagBlock fs.next i.cidx)).push altB).push (dfltBlock fs.next) ∧
        altB.label = nm "alt" (fs.next + 12) ∧
        ∀ bs, (blockOf bs (nm "sc" (fs.next + 4)) = some (scBlock fs.next) ∧
          blockOf bs (nm "ob" (fs.next + 5)) = some (obBlock p fs.next) ∧
          blockOf bs (nm "tag" (fs.next + 6)) = some (tagBlock fs.next i.cidx) ∧
          blockOf bs (nm "alt" (fs.next + 12)) = some altB) →
          ∀ regs m, VarState R m env ρ regs → NamesBelow env fs.next → RhoFC ρ → HeapInv m →
            (∀ q t o, HeaderAt m q t o → q % 2 = 0 ∧ q ≠ 0) →
            evalCode Pg (kf + 1) ρ (.cases (.mk tn rt x #[.ctorAlt i code])) = .ok w →
            ∀ f, OkOrFail (runFrom T call bs (f + 4) (tagOps p fs.next) (firstBlock p fs).term regs m)
              fun s => CodePost R m w s.1 s.2 := by
  intro fs ms fs' ms' h
  rw [genCode_cases1] at h
  have hb : ∀ m₀ : MemoryState, RetTriple ctx T call (genCode env code)
      (fun n r m => CodePre R Pg kf ρ env code w n r m₀ n r m) (CodePost R m₀ w) := fun m₀ =>
    RetTriple.of_forall (ι := Nat × Regs)
      (fun j => sim_code hT hcall hloop hret hctx K hcs hstr env hobj ρ w kf hkK j.1 j.2 m₀)
      (fun n r m hp => ⟨(n, r), hp, fun _ _ h => h⟩)
  obtain ⟨altB, hbl, hlab, hrun⟩ := sim_cases1 hb henv hT8 fs ms fs' ms' h
  refine ⟨altB, hbl, hlab, fun bs ⟨hsc, hob, htg, halt⟩ regs m hvs hnb hfc hinv hal hev f => ?_⟩
  obtain ⟨v, hv, ht, hcode⟩ := evalCode_cases1_inv hev
  obtain ⟨ci, os, sc, rfl⟩ := hdisc v hv
  have hci : ci.cidx = i.cidx := by simpa [tagOf] using ht
  obtain ⟨s, t, rv, hx, hs, hrv⟩ := hvs x _ hv trivial
  rw [henv] at hx
  obtain ⟨rfl, rfl⟩ : p = s ∧ RTy.obj = t := by simpa using hx
  match rv, hrv with
  | .addr (.val P), hrv =>
    have hro : RObj R m (.ctor ci os sc) P.address.toNat := hrv
    have htag : TagAt m P.address.toNat i.cidx := by
      rw [← hci]
      rcases RObj_ctorN.mp hro with ⟨-, -, -, -, -, hc, hq⟩ | ⟨hh, -⟩
      · exact .inl ⟨hc, hq⟩
      · exact .inr ⟨(hal _ _ _ hh).1, (hal _ _ _ hh).2, tagByte hh⟩
    refine hrun bs hsc hob htg halt m regs m P hs (hnb x p .obj henv) htag (fun regs' hag => ?_) f
    exact ⟨rfl, rfl, rfl, hvs.mono hnb (Extends.refl m) hag, hnb.mono (by omega), hobj, hfc, hinv,
      hcode⟩

end PureVeir.Proof
