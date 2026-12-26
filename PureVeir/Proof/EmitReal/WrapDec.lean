module

public import PureVeir.Proof.EmitReal.Wrap
public import PureVeir.Proof.EmitReal.Plain
public import PureVeir.Proof.GenOps
public import PureVeir.Proof.NoUB
public import PureVeir.Proof.Alloc
public import PureVeir.Compiler.IntDec
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Interpreter.Memory

/-!
# The emitted functions of the `Decidable` `Int` builtins, over `RX`

`realDecFn` (`Compiler/IntDec.lean`) calls the runtime's comparison and builds pass B's
`Decidable` object. `run_realDecFn_2`, `run_realDecFn_1`: the run is the entry point's call
followed by the operations `decTailOps` on its result. `decTail_spec`: on the result `bool` `b`,
the operations allocate the closure of the box function and the constructor object, and the
result realises `decIV bn ib b` (`RObj`), in a memory that extends the memory before.
`realDec2_fn_spec`, `realDec1_fn_spec`: the specification of the emitted function over `RX`
(`RealPost`) from the models of the entry points (`IntCmp2X`, `IntCmp1X`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The operations after the entry point's call. -/
def decTailOps (bs : String) (bar : Nat) : List MOp := decBoxOps ++ decCloOps bs bar ++ decObjOps

/-- The rest of the run of `realDecFn` after the call: the operations on the call's result in
    register `r`, the result in `d`, the frame popped. -/
def decTail (T : MTy → TypeAttr) (call : CallOracle) (bs : String) (bar : Nat) (regs : Regs)
    (d : Nat) (x : Interp (MemoryState × Array RuntimeValue)) :
    Interp (MemoryState × Array RuntimeValue) :=
  x >>= fun r => match r.2.toList with
    | [rv] => do
      let (regs', m') ← execOps T call (decTailOps bs bar) (regs.set "r" rv, r.1)
      match regs' "d" with
      | some v => .ok (m'.popFrame d, #[v])
      | none => .fail none
    | _ => .fail none

set_option maxRecDepth 20000 in
/-- The run of `realDecFn` with 2 parameters passing both. -/
theorem run_realDecFn_2 (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name g bs : String)
    (bar : Nat) (m : MemoryState) (p0 p1 : Pointer) : ∃ regs,
    runFuncCFG T call (k + 1) (realDecFn name 2 [0, 1] g bs bar) #[ptrV p0, ptrV p1] m =
      decTail T call bs bar regs m.depth
        (call (sym g) #[ptrV p0, ptrV p1] { m with depth := m.depth + 1 }) := by
  refine ⟨Regs.set (Regs.set (fun _ => none) "x1" (ptrV p1)) "x0" (ptrV p0), ?_⟩
  simp only [runFuncCFG, realDecFn, decTail]
  simp [bindArgs, List.range, List.range.loop, realArgName, runFrom, execOps_cons, execOp,
    ptrV, decTailOps, Regs.set]
  cases call (sym g) #[.addr (.val p0), .addr (.val p1)] { m with depth := m.depth + 1 } with
  | ub _ => rfl
  | fail _ => rfl
  | ok r =>
    simp only [Interp.bind_ok]
    rcases r.snd.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩
    · rfl
    · simp only [Interp.bind_ok]
      cases execOps T call (decBoxOps ++ (decCloOps bs bar ++ decObjOps)) _ with
      | ub _ => rfl
      | fail _ => rfl
      | ok s =>
        simp only [Interp.bind_ok]
        cases s.fst "d" <;> rfl
    · rfl

set_option maxRecDepth 20000 in
/-- The run of `realDecFn` with 1 parameter passing it. -/
theorem run_realDecFn_1 (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name g bs : String)
    (bar : Nat) (m : MemoryState) (p0 : Pointer) : ∃ regs,
    runFuncCFG T call (k + 1) (realDecFn name 1 [0] g bs bar) #[ptrV p0] m =
      decTail T call bs bar regs m.depth
        (call (sym g) #[ptrV p0] { m with depth := m.depth + 1 }) := by
  refine ⟨Regs.set (fun _ => none) "x0" (ptrV p0), ?_⟩
  simp only [runFuncCFG, realDecFn, decTail]
  simp [bindArgs, List.range, List.range.loop, realArgName, runFrom, execOps_cons, execOp,
    ptrV, decTailOps, Regs.set]
  cases call (sym g) #[.addr (.val p0)] { m with depth := m.depth + 1 } with
  | ub _ => rfl
  | fail _ => rfl
  | ok r =>
    simp only [Interp.bind_ok]
    rcases r.snd.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩
    · rfl
    · simp only [Interp.bind_ok]
      cases execOps T call (decBoxOps ++ (decCloOps bs bar ++ decObjOps)) _ with
      | ub _ => rfl
      | fail _ => rfl
      | ok s =>
        simp only [Interp.bind_ok]
        cases s.fst "d" <;> rfl
    · rfl

/-- The box word of a `bool` as `(zext r) << 1 | 1` computes it. -/
theorem boxOr_eq (c : Nat) (hc : c < 2) (h : 8 < 64) :
    (((LLVM.Int.val (BitVec.ofNat 8 c)).zext 64 false h).shl (LLVM.Int.val 1#64)).or
      (LLVM.Int.val 1#64) = LLVM.Int.val (BitVec.ofInt 64 ((boxWord c : Nat) : Int)) := by
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> rfl

/-- **The box of the `bool`**: `inttoptr ((zext r) << 1 | 1)` is the box word `lean_box c`. -/
theorem decBox_exec (T : MTy → TypeAttr) (call : CallOracle) (regs : Regs) (m : MemoryState)
    (c : Nat) (hc : c < 2) (hr : regs "r" = some (.int 8 (.val (BitVec.ofNat 8 c)))) :
    ∃ regs', execOps T call decBoxOps (regs, m) = .ok (regs', m) ∧
      regs' "b" = some (.addr (.val (ptrAt (boxWord c)))) ∧
      ∀ t, t ≠ "z" → t ≠ "one" → t ≠ "s" → t ≠ "o" → t ≠ "b" → regs' t = regs t := by
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;>
  all_goals
    simp [decBoxOps, execOps_cons, execOp, castSem, binopSem, Regs.int, hr, Regs.set]
    rw [boxOr_eq _ (by omega) _, ptrFromInt_ofInt m (by decide)]
    exact ⟨_, execOps_nil _ _ _, by simp [Regs.set],
      fun t h1 h2 h3 h4 h5 => by simp [Regs.set, h1, h2, h3, h4, h5]⟩

/-- **The closure of the box function**, as `allocPap` builds it: the result in `f` realises
    `pap bn []`. -/
theorem decClo_exec {R : RtCtx} [NoKinds R] {T : MTy → TypeAttr} {call : CallOracle}
    (hA : AllocSpecN (call (sym "pg_alloc"))) (regs : Regs) {m : MemoryState} (hinv : HeapInv m)
    {bn : Lean.Name} {bs : String} (hclo : R.cloSym bn = sym bs)
    (hres : ∀ fp, m.pointerToGlobal (R.cloSym bn) = some fp → m.globalAt? fp = some (R.cloSym bn))
    (har : R.arity bn < 2 ^ 16) (hpos : 0 < R.arity bn) :
    OkOrFail (execOps T call (decCloOps bs (R.arity bn)) (regs, m)) fun s =>
      Extends m s.2 ∧ HeapInv s.2 ∧ ∃ P : Pointer, s.1 "f" = some (.addr (.val P)) ∧
        Rv R s.2 .obj (.pap bn []) (.addr (.val P)) ∧
        ∀ t, t ≠ "n1" → t ≠ "f" → t ≠ "h1" → t ≠ "fp" → t ≠ "f8" → t ≠ "ar" → t ≠ "f16" →
          t ≠ "nf" → t ≠ "f18" → s.1 t = regs t := by
  simp only [decCloOps, execOps_cons, execOp, Regs.set_same, List.mapM_cons, List.mapM_nil,
    Interp.bind_ok, bitVec_ofInt_natCast]
  dsimp only [bind, Option.bind, pure]
  rcases hA (cloObjOff 0) m (by decide) with ⟨e, he⟩ | ⟨r, hr, m1, P, rfl, ha⟩
  · rw [he]; exact .inl ⟨e, rfl⟩
  rw [hr]
  dsimp only
  obtain ⟨hm1, hlt64, -, -, h64k⟩ := id ha
  have hbn : (UInt64.ofNat (cloObjOff 0)).toNat = cloObjOff 0 :=
    UInt64.toNat_ofNat_of_lt' (by decide)
  rw [hbn] at hlt64
  have hlive : LiveHolds m1 P.address.toNat (cloObjOff 0) := by
    refine ⟨⟨P.address, (UInt64.ofNat (cloObjOff 0)).toNat, true, none⟩,
      by rw [hm1]; exact Array.mem_push_self, rfl, Nat.le_refl _, ?_, ?_⟩
    · simp only [hbn]; unfold cloObjOff at *; omega
    · simp only [hbn]; unfold cloObjOff at *; omega
  have hP : P = ptrAt P.address.toNat := by show P = ⟨UInt64.ofNat P.address.toNat⟩; simp
  obtain ⟨m2, hm2⟩ := llvmStore_i64_ok (hlive.sub (Nat.le_refl _) (by unfold cloObjOff; omega))
    (by omega) (BitVec.ofInt 64 (headerWord cloTag 0))
  rw [← hP] at hm2
  have hlive2 := hlive.congr (MemoryState.llvmStore_objects hm2).1
  have hne : ∀ (r : Regs) (s t : String) (v : RuntimeValue), s ≠ t → r.set t v s = r s :=
    fun r s t v h => Regs.set_other r v h
  simp only [execOps_cons, execOp, Regs.set_same, Interp.bind_ok,
    hne _ "f" "h1" _ (by decide), hm2, Interp.pure_eq]
  cases hfp : m2.pointerToGlobal (sym bs) with
  | none => exact .inl ⟨none, rfl⟩
  | some fp =>
  have h8 : P.address.toNat + cloFunOff < 2 ^ 64 := by unfold cloObjOff at hlt64; unfold cloFunOff; omega
  have h16 : P.address.toNat + cloArityOff < 2 ^ 64 := by
    unfold cloObjOff at hlt64; unfold cloArityOff; omega
  have h18 : P.address.toNat + cloNumFixedOff < 2 ^ 64 := by
    unfold cloObjOff at hlt64; unfold cloNumFixedOff; omega
  obtain ⟨m3, hm3⟩ := llvmStore_ptr_ok (a := P.address.toNat + cloFunOff)
    (hlive2.sub (by omega) (by unfold cloObjOff cloFunOff; omega)) (by omega) fp
  have hlive3 := hlive2.congr (MemoryState.llvmStore_objects hm3).1
  obtain ⟨m4, hm4⟩ := llvmStore_int_ok (w := 16) (a := P.address.toNat + cloArityOff) (by simp)
    (hlive3.sub (by omega) (by unfold cloObjOff cloArityOff; omega)) (by omega)
    (BitVec.ofInt 16 (R.arity bn))
  have hlive4 := hlive3.congr (MemoryState.llvmStore_objects hm4).1
  obtain ⟨m5, hm5⟩ := llvmStore_int_ok (w := 16) (a := P.address.toNat + cloNumFixedOff) (by simp)
    (hlive4.sub (by omega) (by unfold cloObjOff cloNumFixedOff; omega)) (by omega)
    (BitVec.ofInt 16 0)
  simp only [execOps_cons, execOps_nil, execOp, Interp.bind_ok, Interp.pure_eq, Regs.set_same,
    Regs.set_other, ne_eq, String.reduceEq, not_false_eq_true, gepSem_val, gepPtr_eq h8,
    gepPtr_eq h16, gepPtr_eq h18, hm3, hm4, hm5]
  rw [bitVec_ofInt_natCast] at hm2 hm4
  have hm5' : m4.llvmStore (ptrAt (P.address.toNat + cloNumFixedOff))
      (.int 16 (.val (BitVec.ofNat 16 ([] : List Pointer).length))) = .ok m5 := hm5
  obtain ⟨he, hinv5, hrv⟩ := alloc_pap_specAt (R := R) (f := bn) (us := []) (qs := []) hinv hres har
    rfl (by decide) (fun k h1 => absurd h1 (by simp)) hpos ha hm2 (by rw [hclo]; exact hfp) hm3 hm4
    hm5' rfl
  refine OkOrFail.ok ⟨he, hinv5, P, by simp [Regs.set], hrv, fun t h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_⟩
  simp [Regs.set, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- **The `Decidable` object**, as `allocCtor` builds it: the result in `d` realises
    `ctor i [vf, vb, vf] []` for a constructor `i` of three fields at index `0`. -/
theorem decObj_exec {R : RtCtx} [NoKinds R] {T : MTy → TypeAttr} {call : CallOracle}
    (hA : AllocSpecN (call (sym "pg_alloc"))) (regs : Regs) {m : MemoryState} (hinv : HeapInv m)
    {P Q : Pointer} {vf vb : IVal} (hf : regs "f" = some (.addr (.val P)))
    (hb : regs "b" = some (.addr (.val Q))) (hrf : RObj R m vf P.address.toNat)
    (hrb : RObj R m vb Q.address.toNat) {i : CtorInfo} (hc : i.cidx = 0) (hs : i.size = 3)
    (hu : i.usize = 0) (hss : i.ssize = 0) :
    OkOrFail (execOps T call decObjOps (regs, m)) fun s =>
      Extends m s.2 ∧ HeapInv s.2 ∧ ∃ D : Pointer, s.1 "d" = some (.addr (.val D)) ∧
        Rv R s.2 .obj (.ctor i [vf, vb, vf] []) (.addr (.val D)) := by
  simp only [decObjOps, execOps_cons, execOp, Regs.set_same, List.mapM_cons, List.mapM_nil,
    Interp.bind_ok, bitVec_ofInt_natCast]
  dsimp only [bind, Option.bind, pure]
  rcases hA (ctorBytes 3 0 0) m (by decide) with ⟨e, he⟩ | ⟨r, hr, m1, D, rfl, ha⟩
  · rw [he]; exact .inl ⟨e, rfl⟩
  rw [hr]
  dsimp only
  obtain ⟨hm1, hlt64, -, -, h64k⟩ := id ha
  have hbn : (UInt64.ofNat (ctorBytes 3 0 0)).toNat = ctorBytes 3 0 0 :=
    UInt64.toNat_ofNat_of_lt' (by decide)
  rw [hbn] at hlt64
  have hcb : ctorBytes 3 0 0 = 32 := rfl
  rw [hcb] at hlt64
  have hlive : LiveHolds m1 D.address.toNat 32 := by
    refine ⟨⟨D.address, (UInt64.ofNat (ctorBytes 3 0 0)).toNat, true, none⟩,
      by rw [hm1]; exact Array.mem_push_self, rfl, Nat.le_refl _, ?_, ?_⟩
    · simp only; omega
    · simp only; omega
  have hD : D = ptrAt D.address.toNat := by show D = ⟨UInt64.ofNat D.address.toNat⟩; simp
  obtain ⟨m2, hm2⟩ := llvmStore_i64_ok (hlive.sub (Nat.le_refl _) (by omega))
    (by omega) (BitVec.ofInt 64 (headerWord 0 3))
  rw [← hD] at hm2
  have hlive2 := hlive.congr (MemoryState.llvmStore_objects hm2).1
  have h8 : D.address.toNat + ctorObjOff 0 < 2 ^ 64 := by unfold ctorObjOff; omega
  have h16 : D.address.toNat + ctorObjOff 1 < 2 ^ 64 := by unfold ctorObjOff; omega
  have h24 : D.address.toNat + ctorObjOff 2 < 2 ^ 64 := by unfold ctorObjOff; omega
  obtain ⟨m3, hm3⟩ := llvmStore_ptr_ok (a := D.address.toNat + ctorObjOff 0)
    (hlive2.sub (by omega) (by unfold ctorObjOff; omega)) (by omega) P
  have hlive3 := hlive2.congr (MemoryState.llvmStore_objects hm3).1
  obtain ⟨m4, hm4⟩ := llvmStore_ptr_ok (a := D.address.toNat + ctorObjOff 1)
    (hlive3.sub (by omega) (by unfold ctorObjOff; omega)) (by omega) Q
  have hlive4 := hlive3.congr (MemoryState.llvmStore_objects hm4).1
  obtain ⟨m5, hm5⟩ := llvmStore_ptr_ok (a := D.address.toNat + ctorObjOff 2)
    (hlive4.sub (by omega) (by unfold ctorObjOff; omega)) (by omega) P
  simp only [execOps_cons, execOps_nil, execOp, Interp.bind_ok, Interp.pure_eq, Regs.set_same,
    Regs.set_other, ne_eq, String.reduceEq, not_false_eq_true, gepSem_val, gepPtr_eq h8,
    gepPtr_eq h16, gepPtr_eq h24, hm2, hm3, hm4, hm5, hf, hb]
  have hw : storeWords m2 (D.address.toNat + ctorObjOff 0) [P, Q, P] = .ok m5 := by
    have e1 : D.address.toNat + ctorObjOff 0 + 8 = D.address.toNat + ctorObjOff 1 := by
      unfold ctorObjOff; omega
    have e2 : D.address.toNat + ctorObjOff 1 + 8 = D.address.toNat + ctorObjOff 2 := by
      unfold ctorObjOff; omega
    simp only [storeWords, hm3, Interp.bind_ok, e1, hm4, e2, hm5]
    rfl
  rw [bitVec_ofInt_natCast] at hm2
  obtain ⟨he, hinv5, hrv⟩ := alloc_ctor_specAt (R := R) (i := i) (vs := [vf, vb, vf])
    (qs := [P, Q, P]) hinv (by rw [hc]; decide) (by rw [hs]; decide)
    (by rw [hs, hu, hss]; decide) (by simp [hs]) (by simp [hs])
    (fun k h1 h2 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by simp at h1; omega) with rfl | rfl | rfl
      · exact hrf
      · exact hrb
      · exact hrf)
    (by rw [hs, hu, hss]; exact ha) (by rw [hc, hs]; exact hm2) hw (ctorHasFields_of_pos (by omega))
  exact OkOrFail.ok ⟨he, hinv5, D, by simp [Regs.set], hrv⟩

/-- **Pass B's `Decidable` object** of the `Bool` constructor `ib` (`false`/`true`), with the
    closure of the box function `bn` (pass B's `□`) as the first and third fields, constructor
    `i`. -/
def decIV (bn : Lean.Name) (ib i : CtorInfo) : IVal :=
  .ctor i [.pap bn [], .ctor ib [] [], .pap bn []] []

/-- **The operations after the call** on a `bool` result `ib.cidx` (`0` or `1`): the result
    realises `decIV bn ib i` in a memory that extends the memory before. -/
theorem decTail_spec {R : RtCtx} [NoKinds R] {T : MTy → TypeAttr} {call : CallOracle}
    (hA : AllocSpecN (call (sym "pg_alloc"))) (regs : Regs) {m : MemoryState} (hinv : HeapInv m)
    {bn : Lean.Name} {bs : String} (hclo : R.cloSym bn = sym bs)
    (hres : ∀ fp, m.pointerToGlobal (R.cloSym bn) = some fp → m.globalAt? fp = some (R.cloSym bn))
    (har : R.arity bn < 2 ^ 16) (hpos : 0 < R.arity bn) {ib i : CtorInfo} (hb0 : ib.size = 0)
    (hbu : ib.usize = 0) (hbs : ib.ssize = 0) (hbc : ib.cidx < 2) (hc : i.cidx = 0)
    (hs : i.size = 3) (hu : i.usize = 0) (hss : i.ssize = 0) :
    OkOrFail (execOps T call (decTailOps bs (R.arity bn))
        (regs.set "r" (.int 8 (.val (BitVec.ofNat 8 ib.cidx))), m)) fun s =>
      Extends m s.2 ∧ HeapInv s.2 ∧ ∃ D : Pointer, s.1 "d" = some (.addr (.val D)) ∧
        RObj R s.2 (decIV bn ib i) D.address.toNat := by
  obtain ⟨regs1, h1, hb1, hfr1⟩ := decBox_exec T call (regs.set "r" (.int 8 (.val (BitVec.ofNat 8 ib.cidx)))) m
    ib.cidx hbc (Regs.set_same _ _ _)
  rw [decTailOps, execOps_append, execOps_append, h1, Interp.bind_ok]
  refine OkOrFail.bind (decClo_exec hA regs1 hinv hclo hres har hpos) ?_
  rintro ⟨regs2, m2⟩ ⟨he2, hinv2, P, hf2, hrv2, hfr2⟩
  have hb2 : regs2 "b" = some (.addr (.val (ptrAt (boxWord ib.cidx)))) := by
    rw [show regs2 "b" = regs1 "b" from hfr2 "b" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
    exact hb1
  have hbox : RObj R m2 (.ctor ib [] []) (ptrAt (boxWord ib.cidx)).address.toNat := by
    rw [ptrAt_address (by unfold boxWord; omega), RObj_ctorN]
    exact .inl ⟨hb0, hbu, hbs, rfl, rfl, by omega, rfl⟩
  refine OkOrFail.mono (decObj_exec hA regs2 hinv2 hf2 hb2 hrv2 hbox hc hs hu hss) ?_
  rintro ⟨regs3, m3⟩ ⟨he3, hinv3, D, hd3, hrv3⟩
  exact ⟨he2.trans he3, hinv3, D, hd3, hrv3⟩

section
variable {R : RtCtx} [NoKinds R] {E : REnc} {I : IntRep} {call : CallOracle} (Tt : MTy → TypeAttr)

/-- **The rest of the run after the call**, from the call's `bool` result `ib.cidx`: the frame
    `ExtendsX T` and a result word realising `decIV bn ib i` over `RX`. -/
theorem decTail_post (hA : AllocSpecN (call (sym "pg_alloc"))) (regs : Regs) {T : List Nat}
    {M : MemoryState} (hinv : HeapInv M) {bn : Lean.Name} {bs : String}
    (hclo : R.cloSym bn = sym bs)
    (hres : ∀ fp, M.pointerToGlobal (R.cloSym bn) = some fp → M.globalAt? fp = some (R.cloSym bn))
    (har : R.arity bn < 2 ^ 16) (hpos : 0 < R.arity bn) {ib i : CtorInfo} (hb0 : ib.size = 0)
    (hbu : ib.usize = 0) (hbs : ib.ssize = 0) (hbc : ib.cidx < 2) (hc : i.cidx = 0)
    (hs : i.size = 3) (hu : i.usize = 0) (hss : i.ssize = 0) (hp : DeepPlain E (decIV bn ib i))
    {x : Interp (MemoryState × Array RuntimeValue)}
    (hx : OkOrFail x fun r => r.1 = { M with depth := M.depth + 1 } ∧
      r.2 = #[.int 8 (.val (BitVec.ofNat 8 ib.cidx))]) :
    OkOrFail (decTail Tt call bs (R.arity bn) regs M.depth x)
      (RealPost R E I T M fun m' q => RX R E I m' (decIV bn ib i) q) := by
  refine OkOrFail.bind hx ?_
  rintro ⟨m1, rs⟩ ⟨rfl, rfl⟩
  simp only [List.toArray]
  refine OkOrFail.bind (decTail_spec (T := Tt) (m := { M with depth := M.depth + 1 }) hA regs
    (heapInv_depth hinv _) hclo hres har hpos hb0 hbu hbs hbc hc hs hu hss) ?_
  rintro ⟨regs', m'⟩ ⟨he, hinv', D, hd, hrv⟩
  simp only at hd hrv he ⊢
  rw [hd]
  refine OkOrFail.ok ⟨?_, heapInv_popFrame hinv' _, D, rfl, ?_⟩
  · exact (((extends_depth M _).trans he).trans (extends_popFrame _ _)).toX R E I T
  · exact (rx_iff_robj_of_deepPlain hp _).2 (RObj_mono_ext (extends_popFrame _ _) _ _ hrv)

/-- **The emitted `Int.decEq`, `Int.decLt`, `Int.decLe`** (`realDecFn` of `realDecCall?`): on
    words related by `RX` to integers `y`, `z`, the run fails or returns, with the frame
    `ExtendsX T`, a word that realises pass B's `Decidable` object `decIV bn ib i` of
    `rel y z` (`ib` the `Bool` constructor of index `rel y z`). -/
theorem realDec2_fn_spec {g : String} {rel : Int → Int → Bool}
    (hmod : IntCmp2X I (call (sym g)) rel) (hA : AllocSpecN (call (sym "pg_alloc"))) (k : Nat)
    (name bs : String) {T : List Nat} {M : MemoryState} {a b : Pointer} {va vb : IVal} {y z : Int}
    (hinv : HeapInv M) (hya : E.arr va = Option.none) (hy : E.int va = some y)
    (ha : RX R E I M va (adr a)) (hzb : E.arr vb = Option.none) (hz : E.int vb = some z)
    (hb : RX R E I M vb (adr b)) {bn : Lean.Name} (hclo : R.cloSym bn = sym bs)
    (hres : ∀ fp, M.pointerToGlobal (R.cloSym bn) = some fp → M.globalAt? fp = some (R.cloSym bn))
    (har : R.arity bn < 2 ^ 16) (hpos : 0 < R.arity bn) {ib i : CtorInfo} (hb0 : ib.size = 0)
    (hbu : ib.usize = 0) (hbs : ib.ssize = 0) (hbc : ib.cidx = if rel y z then 1 else 0)
    (hc : i.cidx = 0) (hs : i.size = 3) (hu : i.usize = 0) (hss : i.ssize = 0)
    (hp : DeepPlain E (decIV bn ib i)) :
    OkOrFail (runFuncCFG Tt call k (realDecFn name 2 [0, 1] g bs (R.arity bn)) #[ptrV a, ptrV b] M)
      (RealPost R E I T M fun m' q => RX R E I m' (decIV bn ib i) q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    obtain ⟨regs, hrun⟩ := run_realDecFn_2 Tt call k name g bs (R.arity bn) M a b
    rw [hrun]
    have he := extends_depth M (M.depth + 1)
    refine decTail_post Tt hA regs hinv hclo hres har hpos hb0 hbu hbs
      (by rw [hbc]; split <;> decide) hc hs hu hss hp ?_
    refine OkOrFail.mono (hmod _ a b y z (heapInv_depth hinv _) (rx_int_inv hy (ha.mono he) hya)
      (rx_int_inv hz (hb.mono he) hzb)) ?_
    rintro r ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2, hbc]

/-- **The emitted `Int.decNonneg`** (`realDecFn` of `realDecCall?`, one argument). -/
theorem realDec1_fn_spec {g : String} {rel : Int → Bool}
    (hmod : IntCmp1X I (call (sym g)) rel) (hA : AllocSpecN (call (sym "pg_alloc"))) (k : Nat)
    (name bs : String) {T : List Nat} {M : MemoryState} {a : Pointer} {va : IVal} {z : Int}
    (hinv : HeapInv M) (hza : E.arr va = Option.none) (hz : E.int va = some z)
    (ha : RX R E I M va (adr a)) {bn : Lean.Name} (hclo : R.cloSym bn = sym bs)
    (hres : ∀ fp, M.pointerToGlobal (R.cloSym bn) = some fp → M.globalAt? fp = some (R.cloSym bn))
    (har : R.arity bn < 2 ^ 16) (hpos : 0 < R.arity bn) {ib i : CtorInfo} (hb0 : ib.size = 0)
    (hbu : ib.usize = 0) (hbs : ib.ssize = 0) (hbc : ib.cidx = if rel z then 1 else 0)
    (hc : i.cidx = 0) (hs : i.size = 3) (hu : i.usize = 0) (hss : i.ssize = 0)
    (hp : DeepPlain E (decIV bn ib i)) :
    OkOrFail (runFuncCFG Tt call k (realDecFn name 1 [0] g bs (R.arity bn)) #[ptrV a] M)
      (RealPost R E I T M fun m' q => RX R E I m' (decIV bn ib i) q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    obtain ⟨regs, hrun⟩ := run_realDecFn_1 Tt call k name g bs (R.arity bn) M a
    rw [hrun]
    have he := extends_depth M (M.depth + 1)
    refine decTail_post Tt hA regs hinv hclo hres har hpos hb0 hbu hbs
      (by rw [hbc]; split <;> decide) hc hs hu hss hp ?_
    refine OkOrFail.mono (hmod _ a z (heapInv_depth hinv _) (rx_int_inv hz (ha.mono he) hza)) ?_
    rintro r ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2, hbc]

end

end PureVeir.Proof
