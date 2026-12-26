module

public import PureVeir.Proof.PrimFixed
public import PureVeir.Proof.SimCfg
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Interpreter.Memory

/-!
# The specification of `getObjTagNat`

`getObjTagNat {α} x` (Lean v4.36's `T.ctorIdx`) reads the tag of `x` as a `Nat`: the `cidx` of a
constructor object, the number of a scalar (`tagOf`). The emitted function (`tagFn`) is the tag
read of an object `cases` (the straight-line simulation `objTag`: the box test, the header byte 7 of a heap object),
followed by boxing. Its specification uses the control-flow simulation `TagAt` (`tagAt_of_rv`, `tagAt_of_rv_num`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The function the emitter emits for `getObjTagNat`. -/
def tagFn (name : String) : MFunc :=
  { name := name, params := [.ptr, .ptr], ret := .ptr,
    blocks := [
      { label := "entry", args := [("x0", .ptr), ("x1", .ptr)],
        ops := #[.cast "v2" "ptrtoint" .ptr (.i 64) "x1", .const "c3" (.i 64) 1,
          .binop "v4" "and" (.i 64) "v2" "c3", .icmp "v5" 0 (.i 64) "v4" "c3"],
        term := .condBr "v5" "sc6" [] "ob7" [] },
      { label := "sc6", args := [],
        ops := #[.binop "v9" "lshr" (.i 64) "v2" "c3"],
        term := .br "tag8" [("v9", .i 64)] },
      { label := "ob7", args := [],
        ops := #[.gep "a10" "x1" 7, .load "v11" (.i 8) "a10", .cast "v12" "zext" (.i 8) (.i 64) "v11"],
        term := .br "tag8" [("v12", .i 64)] },
      { label := "tag8", args := [("t13", .i 64)],
        ops := #[.const "c14" (.i 64) 250, .icmp "v15" 0 (.i 64) "t13" "c14"],
        term := .condBr "v15" "mpz" [] "tagok" [] },
      { label := "mpz", args := [],
        ops := #[.call "v16" .ptr "pg_unsupported" []],
        term := .ret ("v16", .ptr) },
      { label := "tagok", args := [],
        ops := #[.const "c17" (.i 64) 1, .binop "v18" "shl" (.i 64) "t13" "c17",
          .binop "v19" "or" (.i 64) "v18" "c17", .cast "v20" "inttoptr" (.i 64) .ptr "v19"],
        term := .ret ("v20", .ptr) }] }

theorem ofNat_ne_250 {t : Nat} (ht : t < 2 ^ 64) (h : t ≠ 250) :
    (BitVec.ofNat 64 t == 250#64) = false := by
  rw [beq_eq_false_iff_ne]; intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem impurePrims_tag : impurePrims false `getObjTagNat =
    some (2, fun | [_, v] => (tagOf v).map .num | _ => none) := rfl

theorem primRes_tag {vs : List IVal} {w : IVal} (h : primRes `getObjTagNat vs = some w) :
    ∃ v0 v k, vs = [v0, v] ∧ tagOf v = some k ∧ w = .num k := by
  simp only [primRes, impurePrims_tag] at h
  split at h
  · match vs, h with
    | [v0, v], h =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨k, hk, rfl⟩ := h
      exact ⟨v0, v, k, rfl, hk, rfl⟩
  · cases h

set_option maxRecDepth 20000 in
/-- A boxed tag: through `sc6`. -/
theorem run_tag_box (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name : String)
    (m : MemoryState) (r0 : RuntimeValue) {P : Pointer} {t : Nat}
    (hP : P.address.toNat = 2 * t + 1) (ht : t < 2 ^ 63) (h250 : t ≠ 250) :
    ∃ q : Pointer, runFuncCFG T call (k + 4) (tagFn name) [r0, .addr (.val P)].toArray m =
      .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth, #[.addr (.val q)]) ∧
      q.address.toNat = 2 * t + 1 := by
  have hbox := box_toNat (x := BitVec.ofNat 64 t) (by simp; omega)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show t < 2 ^ 64 by omega)] at hbox
  refine ⟨⟨UInt64.ofBitVec ((BitVec.ofNat 64 t <<< 1) ||| 1#64)⟩, ?_, ?_⟩
  · simp [runFuncCFG, tagFn, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.shl, LLVM.Int.or, LLVM.Int.zext, Id.run, gepSem,
      show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval, toBitVec_and_one1 hP, toBitVec_lshr_one' hP,
      ofNat_ne_250 (show t < 2 ^ 64 by omega) h250, MemoryState.ptrFromInt, MemoryState.decode]
  · simp only [UInt64.toNat_ofBitVec]; exact hbox

theorem toBitVec_and_one_even {P : Pointer} (h : P.address.toNat % 2 = 0) :
    P.address.toBitVec &&& 1#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, UInt64.toNat_toBitVec]
  rw [show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod, h]; rfl

set_option maxRecDepth 20000 in
/-- A heap object: through `ob7`, the header byte 7. -/
theorem run_tag_heap (T : MTy → TypeAttr) {sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩) (call : CallOracle) (k : Nat) (name : String)
    (m : MemoryState) (r0 : RuntimeValue) {P : Pointer} {t : Nat}
    (hev : P.address.toNat % 2 = 0) (hsc : ScalarAt m (P.address.toNat + 7) 1 t) (h250 : t ≠ 250) :
    ∃ q : Pointer, runFuncCFG T call (k + 4) (tagFn name) [r0, .addr (.val P)].toArray m =
      .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth, #[.addr (.val q)]) ∧
      q.address.toNat = 2 * t + 1 := by
  have ht : t < 256 := by have := hsc.1; simpa using this
  have hlt := hsc.2.1.lt
  have hgep : (⟨UInt64.ofInt ((P.address.toNat : Int) + 7)⟩ : Pointer) = ptrAt (P.address.toNat + 7) :=
    gepPtr_eq (p := P) (off := 7) (by simp at hlt; omega)
  have hload : ({ m with depth := m.depth + 1 } : MemoryState).llvmLoad (ptrAt (P.address.toNat + 7))
      (T (.i 8)) = .ok (.int 8 (.val (BitVec.ofNat 8 t))) :=
    llvmLoad_i8_of_scalarAt (hsc.mono (extends_depth m _)) (by omega) hT8
  have hz : (BitVec.ofNat 8 t).setWidth 64 = BitVec.ofNat 64 t := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hbox := box_toNat (x := BitVec.ofNat 64 t) (by simp; omega)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show t < 2 ^ 64 by omega)] at hbox
  refine ⟨⟨UInt64.ofBitVec ((BitVec.ofNat 64 t <<< 1) ||| 1#64)⟩, ?_, ?_⟩
  · have hgep' : (⟨UInt64.ofInt (P.address.toNat : Int) + UInt64.ofInt 7⟩ : Pointer) =
        ptrAt (P.address.toNat + 7) := by simpa using hgep
    simp [runFuncCFG, tagFn, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.shl, LLVM.Int.or, LLVM.Int.zext, Id.run, gepSem,
      show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval, toBitVec_and_one_even hev,
      hgep', hload, hz, ofNat_ne_250 (show t < 2 ^ 64 by omega) h250, MemoryState.ptrFromInt,
      MemoryState.decode]
  · simp only [UInt64.toNat_ofBitVec]; exact hbox

set_option maxRecDepth 20000 in
theorem run_tag_low (T : MTy → TypeAttr) {sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩) (call : CallOracle) (k : Nat) (hk : k < 4)
    (name : String) (m : MemoryState) (r0 : RuntimeValue) {P : Pointer} {t : Nat}
    (htag : TagAt m P.address.toNat t) :
    ∃ e, runFuncCFG T call k (tagFn name) [r0, .addr (.val P)].toArray m = .fail e := by
  match k, hk with
  | 0, _ => exact runFuncCFG_zero T call _ _ m
  | k + 1, hk =>
    refine ⟨none, ?_⟩
    rcases htag with ⟨ht, hP⟩ | ⟨hev, -, hsc⟩
    · simp only [boxWord] at hP
      match k, hk with
      | 0, _ | 1, _ | 2, _ =>
        simp [runFuncCFG, tagFn, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
          Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
          LLVM.Int.shl, LLVM.Int.or, LLVM.Int.zext, Id.run, gepSem,
          show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval, toBitVec_and_one1 hP,
          toBitVec_lshr_one' hP]
    · have hlt := hsc.2.1.lt
      have hgep : (⟨UInt64.ofInt ((P.address.toNat : Int) + 7)⟩ : Pointer) =
          ptrAt (P.address.toNat + 7) := gepPtr_eq (p := P) (off := 7) (by simp at hlt; omega)
      have hgep' : (⟨UInt64.ofInt (P.address.toNat : Int) + UInt64.ofInt 7⟩ : Pointer) =
          ptrAt (P.address.toNat + 7) := by simpa using hgep
      have hload : ({ m with depth := m.depth + 1 } : MemoryState).llvmLoad
          (ptrAt (P.address.toNat + 7)) (T (.i 8)) = .ok (.int 8 (.val (BitVec.ofNat 8 t))) :=
        llvmLoad_i8_of_scalarAt (hsc.mono (extends_depth m _)) (by omega) hT8
      match k, hk with
      | 0, _ | 1, _ | 2, _ =>
        simp [runFuncCFG, tagFn, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
          Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
          LLVM.Int.shl, LLVM.Int.or, LLVM.Int.zext, Id.run, gepSem,
          show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval, toBitVec_and_one_even hev,
          hgep', hload]

set_option maxRecDepth 20000 in
/-- The tag 250 (`LeanMPZ`): through `mpz` to `pg_unsupported`, where the oracle fails. -/
theorem run_tag_mpz (T : MTy → TypeAttr) {sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩) (call : CallOracle)
    (hcall : ∀ a m, ∃ e, call (sym "pg_unsupported") a m = .fail e) (k : Nat)
    (name : String) (m : MemoryState) (r0 : RuntimeValue) {P : Pointer}
    (htag : TagAt m P.address.toNat 250) :
    ∃ e, runFuncCFG T call (k + 4) (tagFn name) [r0, .addr (.val P)].toArray m = .fail e := by
  obtain ⟨e, he⟩ := hcall #[] { m with depth := m.depth + 1 }
  refine ⟨e, ?_⟩
  rcases htag with ⟨ht, hP⟩ | ⟨hev, -, hsc⟩
  · simp only [boxWord] at hP
    simp [runFuncCFG, tagFn, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.shl, LLVM.Int.or, LLVM.Int.zext, Id.run, gepSem,
      show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval, toBitVec_and_one1 hP,
      toBitVec_lshr_one' hP, he]
  · have hlt := hsc.2.1.lt
    have hgep : (⟨UInt64.ofInt ((P.address.toNat : Int) + 7)⟩ : Pointer) =
        ptrAt (P.address.toNat + 7) := gepPtr_eq (p := P) (off := 7) (by simp at hlt; omega)
    have hgep' : (⟨UInt64.ofInt (P.address.toNat : Int) + UInt64.ofInt 7⟩ : Pointer) =
        ptrAt (P.address.toNat + 7) := by simpa using hgep
    have hload : ({ m with depth := m.depth + 1 } : MemoryState).llvmLoad
        (ptrAt (P.address.toNat + 7)) (T (.i 8)) = .ok (.int 8 (.val (BitVec.ofNat 8 250))) :=
      llvmLoad_i8_of_scalarAt (hsc.mono (extends_depth m _)) (by omega) hT8
    simp [runFuncCFG, tagFn, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.shl, LLVM.Int.or, LLVM.Int.zext, Id.run, gepSem,
      show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval, toBitVec_and_one_even hev,
      hgep', hload, he]

/-- The specification of the emitted `getObjTagNat`. -/
theorem tag_spec (R : RtCtx) [NoKinds R] (T : MTy → TypeAttr) :
    PrimFnSpec R T `getObjTagNat [.obj, .obj] .obj (tagFn (mangle (nameStr `getObjTagNat))) := by
  intro hTi call hcall _ k m vs args w hinv hrl hres
  obtain ⟨v0, v, t, rfl, hv, rfl⟩ := primRes_tag hres
  obtain ⟨hl, -, hr⟩ := hrl
  obtain ⟨sg, hT8⟩ := hTi 8
  match args, hl with
  | [r0, r1], _ =>
    have h1 : Rv R m .obj v r1 := hr 1 (by simp) (by simp) (by simp)
    obtain ⟨P, rfl⟩ := rv_obj_addr h1
    have htag : TagAt m P.address.toNat t ∨ TagAt m P.address.toNat 250 := by
      cases v with
      | ctor i os sc =>
        simp only [tagOf, Option.some.injEq] at hv; subst hv; exact .inl (tagAt_of_rv hinv h1)
      | num n =>
        simp only [tagOf, Option.some.injEq] at hv; subst hv
        exact (tagAt_of_rv_num hinv h1).imp id fun h => h.2
      | _ => simp [tagOf] at hv
    by_cases hk : k < 4
    · rcases htag with h | h
      · exact .inl (run_tag_low T hT8 call k hk _ m r0 h)
      · exact .inl (run_tag_low T hT8 call k hk _ m r0 h)
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    by_cases h250 : t = 250
    · subst h250
      exact .inl (run_tag_mpz T hT8 call hcall k _ m r0 (htag.elim id id))
    rcases htag with htag | htag
    case inr => exact .inl (run_tag_mpz T hT8 call hcall k _ m r0 htag)
    have ht : t < 2 ^ 63 := by
      rcases htag with ⟨ht, -⟩ | ⟨-, -, hsc⟩
      · exact ht
      · have := hsc.1; simp at this; omega
    have hrun : ∃ q : Pointer, runFuncCFG T call (k + 4) (tagFn (mangle (nameStr `getObjTagNat)))
        [r0, .addr (.val P)].toArray m =
        .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth, #[.addr (.val q)]) ∧
        q.address.toNat = 2 * t + 1 := by
      rcases htag with ⟨-, hP⟩ | ⟨hev, -, hsc⟩
      · exact run_tag_box T call k _ m r0 (by simpa [boxWord] using hP) ht h250
      · exact run_tag_heap T hT8 call k _ m r0 hev hsc h250
    obtain ⟨q, hq, hqa⟩ := hrun
    rw [hq]
    exact .inr ⟨_, rfl, prim_post hinv fun m' => .inl ⟨ht, by simp [boxWord, hqa]⟩⟩

end PureVeir.Proof
