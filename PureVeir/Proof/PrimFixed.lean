module

public import PureVeir.Proof.PrimArith
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Interpreter.Memory

/-!
# Specifications of the fixed-width builtins

`UInt8`, `UInt16`, `UInt32`, `UInt64` (not `USize`, whose width in the λpure semantics is
`System.Platform.numBits`, which the kernel does not evaluate). The emitted functions compute on
the `iN` arguments inline: one binary operation (`uBinFn`: `add`, `sub`, `mul`, `xor`); a zero
test before `udiv`/`urem` (`uDivFn`); `urem` of the shift amount by the width before `shl`
(`uShlFn`); `icmp` and `zext` to `i8` (`uCmpFn`); for `ofNat` the test that the argument is a
boxed number, `lshr` and `trunc` (`ofNatFn`, `ofNat64Fn`; a runtime number goes to
`lean_uintN_of_big_nat`, the Lean-runtime development); for `toNat` `zext` and boxing (`toNatFn`), or a test
against `2^63` first (`toNat64Fn`; `2^63` or more goes to `lean_big_uint64_to_nat`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## The λpure side: `u2`, `u1`, `ub` builtins of the mono phase -/

theorem mapM_toMono_nat1 {vs : List IVal} {a : Nat}
    (h : vs.mapM toMono? = some [.nat a]) : vs = [.num a] := by
  match vs, h with
  | [v0], h =>
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨x0, h0, x1, rfl, he⟩ := h
    simp only [List.cons.injEq, and_true] at he
    subst he
    rw [toMono_nat h0]
  | [], h => simp at h
  | _ :: _ :: _, h =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨x0, _, x1, ⟨y1, _, zs, hz, rfl⟩, he⟩ := h
    simp at he

theorem primRes_u2 {g : Name} {w : Nat} {f : Nat → Nat → Nat}
    (h0 : impurePrims false g = some (ofMono (Mono.u2 w f))) {vs : List IVal} {v : IVal}
    (h : primRes g vs = some v) : ∃ a b, vs = [.num a, .num b] ∧ v = .num (f a b % 2 ^ w) := by
  simp only [primRes, h0, ofMono, Mono.u2] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ms, hms, h⟩ := h
    match ms, h with
    | [.nat a, .nat b], h =>
      simp only [Option.bind_some, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, h⟩ := h
      simp only [Option.some.injEq] at hx; subst hx
      simp only [ofMono?, Option.some.injEq] at h
      exact ⟨a, b, mapM_toMono_nat2 hms, h.symm⟩
  · cases h

theorem primRes_u1 {g : Name} {w : Nat} {f : Nat → Nat}
    (h0 : impurePrims false g = some (ofMono (Mono.u1 w f))) {vs : List IVal} {v : IVal}
    (h : primRes g vs = some v) : ∃ a, vs = [.num a] ∧ v = .num (f a % 2 ^ w) := by
  simp only [primRes, h0, ofMono, Mono.u1] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ms, hms, h⟩ := h
    match ms, h with
    | [.nat a], h =>
      simp only [Option.bind_some, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, h⟩ := h
      simp only [Option.some.injEq] at hx; subst hx
      simp only [ofMono?, Option.some.injEq] at h
      exact ⟨a, mapM_toMono_nat1 hms, h.symm⟩
  · cases h

theorem primRes_ub {g : Name} {f : Nat → Nat → Bool}
    (h0 : impurePrims false g = some (ofMono (Mono.ub f))) {vs : List IVal} {v : IVal}
    (h : primRes g vs = some v) : ∃ a b, vs = [.num a, .num b] ∧ v = .num (if f a b then 1 else 0) := by
  simp only [primRes, h0, ofMono, Mono.ub] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ms, hms, h⟩ := h
    match ms, h with
    | [.nat a, .nat b], h =>
      simp only [Option.bind_some] at h
      refine ⟨a, b, mapM_toMono_nat2 hms, ?_⟩
      cases hf : f a b <;> simp [hf, boolV, ofMono?] at h <;> exact h.symm
  · cases h

/-! ## Arguments -/

theorem rv_u_num' {R : RtCtx} {m : MemoryState} {w n : Nat} {rv : RuntimeValue}
    (h : Rv R m (.u w) (.num n) rv) : ∃ b : BitVec w, rv = .int w (.val b) ∧ b.toNat = n := by
  match rv, h with
  | .int w' (.val b), h =>
    obtain ⟨rfl, hb⟩ := h
    exact ⟨b, rfl, hb⟩

theorem rvList_u2 {R : RtCtx} {m : MemoryState} {w a b : Nat} {args : List RuntimeValue}
    (h : RvListT R m [.u w, .u w] [.num a, .num b] args) :
    ∃ x y : BitVec w, args = [.int w (.val x), .int w (.val y)] ∧ x.toNat = a ∧ y.toNat = b := by
  obtain ⟨hl, -, hr⟩ := h
  match args, hl with
  | [r0, r1], _ =>
    obtain ⟨x, rfl, hx⟩ := rv_u_num' (hr 0 (by simp) (by simp) (by simp))
    obtain ⟨y, rfl, hy⟩ := rv_u_num' (hr 1 (by simp) (by simp) (by simp))
    exact ⟨x, y, rfl, hx, hy⟩

theorem rvList_u1 {R : RtCtx} {m : MemoryState} {w a : Nat} {args : List RuntimeValue}
    (h : RvListT R m [.u w] [.num a] args) :
    ∃ x : BitVec w, args = [.int w (.val x)] ∧ x.toNat = a := by
  obtain ⟨hl, -, hr⟩ := h
  match args, hl with
  | [r0], _ =>
    obtain ⟨x, rfl, hx⟩ := rv_u_num' (hr 0 (by simp) (by simp) (by simp))
    exact ⟨x, rfl, hx⟩

theorem rvList_obj1 {R : RtCtx} {m : MemoryState} {a : Nat} {args : List RuntimeValue}
    (h : RvListT R m [.obj] [.num a] args) :
    ∃ p : Pointer, args = [.addr (.val p)] ∧ NatObj R.nat m p.address.toNat a := by
  obtain ⟨hl, -, hr⟩ := h
  match args, hl with
  | [r0], _ =>
    obtain ⟨p, rfl, hp⟩ := rv_obj_num (hr 0 (by simp) (by simp) (by simp))
    exact ⟨p, rfl, hp⟩

/-! ## One binary operation -/

/-- The function the emitter emits for `UIntN.add`, `sub`, `mul`, `land`, `lor`, `xor`. -/
def uBinFn (name : String) (w : Nat) (op : String) : MFunc :=
  { name := name, params := [.i w, .i w], ret := .i w,
    blocks := [
      { label := "entry", args := [("x0", .i w), ("x1", .i w)],
        ops := #[.binop "v2" op (.i w) "x0" "x1"], term := .ret ("v2", .i w) }] }

theorem uBin_spec (R : RtCtx) (T : MTy → TypeAttr) {g : Name} (name : String) {w : Nat}
    {op : String} {f : Nat → Nat → Nat}
    (h0 : impurePrims false g = some (ofMono (Mono.u2 w f)))
    (hop : ∀ x y : BitVec w, binopSem op (LLVM.Int.val x) (LLVM.Int.val y) =
      some (.val (BitVec.ofNat w (f x.toNat y.toNat)))) :
    PrimFnSpec R T g [.u w, .u w] (.u w) (uBinFn name w op) := by
  intro _ call _ _ k m vs args v hinv hrl hres
  obtain ⟨a, b, rfl, rfl⟩ := primRes_u2 h0 hres
  obtain ⟨x, y, rfl, rfl, rfl⟩ := rvList_u2 hrl
  cases k with
  | zero => exact .inl (runFuncCFG_zero T call _ _ m)
  | succ k =>
    have hrun : runFuncCFG T call (k + 1) (uBinFn name w op)
        [RuntimeValue.int w (.val x), .int w (.val y)].toArray m =
        .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth,
          #[.int w (.val (BitVec.ofNat w (f x.toNat y.toNat)))]) := by
      simp [runFuncCFG, uBinFn, bindArgs, runFrom, execOps, execOp, Regs.int, Regs.set, hop]
    rw [hrun]
    exact .inr ⟨_, rfl, prim_post hinv fun m' => ⟨rfl, by simp⟩⟩

theorem hop_add (w : Nat) (x y : BitVec w) : binopSem "add" (LLVM.Int.val x) (LLVM.Int.val y) =
    some (.val (BitVec.ofNat w (x.toNat + y.toNat))) := by
  simp [binopSem, LLVM.Int.add, Id.run]
  apply BitVec.eq_of_toNat_eq; simp

theorem hop_sub (w : Nat) (x y : BitVec w) : binopSem "sub" (LLVM.Int.val x) (LLVM.Int.val y) =
    some (.val (BitVec.ofNat w (x.toNat + (2 ^ w - y.toNat)))) := by
  simp [binopSem, LLVM.Int.sub, Id.run]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.add_comm]

theorem hop_mul (w : Nat) (x y : BitVec w) : binopSem "mul" (LLVM.Int.val x) (LLVM.Int.val y) =
    some (.val (BitVec.ofNat w (x.toNat * y.toNat))) := by
  simp [binopSem, LLVM.Int.mul, Id.run]
  apply BitVec.eq_of_toNat_eq; simp

theorem hop_xor (w : Nat) (x y : BitVec w) : binopSem "xor" (LLVM.Int.val x) (LLVM.Int.val y) =
    some (.val (BitVec.ofNat w (x.toNat ^^^ y.toNat))) := by
  simp only [binopSem, LLVM.Int.xor, Id.run]
  congr 2; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (Nat.xor_lt_two_pow x.isLt y.isLt)]

/-- A builtin of the fixed-width tables of the mono phase. -/
theorem impurePrims_uint {g : Name} {p : Nat × (List Val → Option Val)}
    (h0 : arrayPrimsI g = none) (h1 : miscPrimsI g = none) (h2 : v436PrimsI g = none)
    (h3 : Mono.monoNatPrims false g = none) (h4 : Mono.uintPrims g = some p) :
    impurePrims false g = some (ofMono p) := by
  simp [impurePrims, h0, h1, h2, Mono.monoPrims, h3, h4, Option.orElse]

theorem impurePrims_u8add : impurePrims false ``UInt8.add = some (ofMono (Mono.u2 8 (· + ·))) :=
  impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])
theorem impurePrims_u8sub :
    impurePrims false ``UInt8.sub = some (ofMono (Mono.u2 8 fun a b => a + (2 ^ 8 - b))) :=
  impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])
theorem impurePrims_u8mul : impurePrims false ``UInt8.mul = some (ofMono (Mono.u2 8 (· * ·))) :=
  impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])
theorem impurePrims_u8xor : impurePrims false ``UInt8.xor = some (ofMono (Mono.u2 8 (· ^^^ ·))) :=
  impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])
theorem impurePrims_u16add : impurePrims false ``UInt16.add = some (ofMono (Mono.u2 16 (· + ·))) :=
  impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])
theorem impurePrims_u32add : impurePrims false ``UInt32.add = some (ofMono (Mono.u2 32 (· + ·))) :=
  impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])
theorem impurePrims_u64add : impurePrims false ``UInt64.add = some (ofMono (Mono.u2 64 (· + ·))) :=
  impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])
theorem impurePrims_u64mul : impurePrims false ``UInt64.mul = some (ofMono (Mono.u2 64 (· * ·))) :=
  impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])

theorem u8add_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt8.add [.u 8, .u 8] (.u 8) (uBinFn (mangle (nameStr ``UInt8.add)) 8 "add") :=
  uBin_spec R T _ impurePrims_u8add (hop_add 8)
theorem u8sub_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt8.sub [.u 8, .u 8] (.u 8) (uBinFn (mangle (nameStr ``UInt8.sub)) 8 "sub") :=
  uBin_spec R T _ impurePrims_u8sub (hop_sub 8)
theorem u8mul_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt8.mul [.u 8, .u 8] (.u 8) (uBinFn (mangle (nameStr ``UInt8.mul)) 8 "mul") :=
  uBin_spec R T _ impurePrims_u8mul (hop_mul 8)
theorem u8xor_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt8.xor [.u 8, .u 8] (.u 8) (uBinFn (mangle (nameStr ``UInt8.xor)) 8 "xor") :=
  uBin_spec R T _ impurePrims_u8xor (hop_xor 8)
theorem u16add_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt16.add [.u 16, .u 16] (.u 16) (uBinFn (mangle (nameStr ``UInt16.add)) 16 "add") :=
  uBin_spec R T _ impurePrims_u16add (hop_add 16)
theorem u32add_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt32.add [.u 32, .u 32] (.u 32) (uBinFn (mangle (nameStr ``UInt32.add)) 32 "add") :=
  uBin_spec R T _ impurePrims_u32add (hop_add 32)
theorem u64add_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt64.add [.u 64, .u 64] (.u 64) (uBinFn (mangle (nameStr ``UInt64.add)) 64 "add") :=
  uBin_spec R T _ impurePrims_u64add (hop_add 64)
theorem u64mul_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt64.mul [.u 64, .u 64] (.u 64) (uBinFn (mangle (nameStr ``UInt64.mul)) 64 "mul") :=
  uBin_spec R T _ impurePrims_u64mul (hop_mul 64)

/-! ## Division and remainder -/

/-- The function the emitter emits for `UIntN.div` (`isDiv`) and `UIntN.mod`. -/
def uDivFn (name : String) (w : Nat) (isDiv : Bool) : MFunc :=
  { name := name, params := [.i w, .i w], ret := .i w,
    blocks := [
      { label := "entry", args := [("x0", .i w), ("x1", .i w)],
        ops := #[.const "c2" (.i w) 0, .icmp "v3" 0 (.i w) "x1" "c2"],
        term := .condBr "v3" "byzero" [] "div" [] },
      { label := "byzero", args := [], ops := #[],
        term := .ret ((if isDiv then "c2" else "x0"), .i w) },
      { label := "div", args := [],
        ops := #[.binop "v4" (if isDiv then "udiv" else "urem") (.i w) "x0" "x1"],
        term := .ret ("v4", .i w) }] }

set_option maxRecDepth 20000 in
theorem uDiv_spec (R : RtCtx) (T : MTy → TypeAttr) {g : Name} (name : String) {w : Nat}
    (isDiv : Bool)
    (h0 : impurePrims false g = some (ofMono (Mono.u2 w (if isDiv then (· / ·) else (· % ·))))) :
    PrimFnSpec R T g [.u w, .u w] (.u w) (uDivFn name w isDiv) := by
  intro _ call _ _ k m vs args v hinv hrl hres
  obtain ⟨a, b, rfl, rfl⟩ := primRes_u2 h0 hres
  obtain ⟨x, y, rfl, rfl, rfl⟩ := rvList_u2 hrl
  match k with
  | 0 => exact .inl (runFuncCFG_zero T call _ _ m)
  | 1 =>
    refine .inl ⟨none, ?_⟩
    cases isDiv <;> simp [uDivFn, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
        Regs.set, castSem, binopSem, LLVM.Int.icmp, LLVM.Int.udiv, LLVM.Int.urem, LLVM.Int.shl,
        LLVM.Int.zext, Id.run, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
        show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]
  | k + 2 =>
    by_cases hy : y = 0
    · subst hy
      cases isDiv
      · have hrun : runFuncCFG T call (k + 2) (uDivFn name w false)
            [RuntimeValue.int w (.val x), .int w (.val (0 : BitVec w))].toArray m =
            .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth,
              #[.int w (.val x)]) := by
          simp [uDivFn, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
        Regs.set, castSem, binopSem, LLVM.Int.icmp, LLVM.Int.udiv, LLVM.Int.urem, LLVM.Int.shl,
        LLVM.Int.zext, Id.run, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
        show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]
        rw [hrun]
        refine .inr ⟨_, rfl, prim_post hinv fun m' => ⟨rfl, ?_⟩⟩
        simp [Nat.mod_eq_of_lt x.isLt]
      · have hrun : runFuncCFG T call (k + 2) (uDivFn name w true)
            [RuntimeValue.int w (.val x), .int w (.val (0 : BitVec w))].toArray m =
            .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth,
              #[.int w (.val (BitVec.ofInt w 0))]) := by
          simp [uDivFn, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
        Regs.set, castSem, binopSem, LLVM.Int.icmp, LLVM.Int.udiv, LLVM.Int.urem, LLVM.Int.shl,
        LLVM.Int.zext, Id.run, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
        show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]
        rw [hrun]
        refine .inr ⟨_, rfl, prim_post hinv fun m' => ⟨rfl, ?_⟩⟩
        simp
    · have hy' : y ≠ 0#w := fun h => hy (by rw [h]; rfl)
      have hub : (LLVM.Int.val y).isUnsignedDivisionUB = false := by
        simp [LLVM.Int.isUnsignedDivisionUB, hy']
      have hy0 : (y == 0#w) = false := by simpa using hy'
      cases isDiv
      · have hrun : runFuncCFG T call (k + 2) (uDivFn name w false)
            [RuntimeValue.int w (.val x), .int w (.val y)].toArray m =
            .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth,
              #[.int w (.val (x % y))]) := by
          simp [uDivFn, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
        Regs.set, castSem, binopSem, LLVM.Int.icmp, LLVM.Int.udiv, LLVM.Int.urem, LLVM.Int.shl,
        LLVM.Int.zext, Id.run, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
        show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval, hy, hy', hy0, hub]
        rw [hrun]
        refine .inr ⟨_, rfl, prim_post hinv fun m' => ⟨rfl, ?_⟩⟩
        simp only [BitVec.toNat_umod, ite_false, Bool.false_eq_true]
        rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt)]
      · have hrun : runFuncCFG T call (k + 2) (uDivFn name w true)
            [RuntimeValue.int w (.val x), .int w (.val y)].toArray m =
            .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth,
              #[.int w (.val (x / y))]) := by
          simp [uDivFn, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
        Regs.set, castSem, binopSem, LLVM.Int.icmp, LLVM.Int.udiv, LLVM.Int.urem, LLVM.Int.shl,
        LLVM.Int.zext, Id.run, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
        show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval, hy, hy', hy0, hub]
        rw [hrun]
        refine .inr ⟨_, rfl, prim_post hinv fun m' => ⟨rfl, ?_⟩⟩
        simp only [BitVec.toNat_udiv, ite_true]
        rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

/-! ## Comparisons -/

/-- The function the emitter emits for `UIntN.decEq`, `decLt`, `decLe` (`icmp` with `pred`). -/
def uCmpFn (name : String) (w : Nat) (pred : Nat) : MFunc :=
  { name := name, params := [.i w, .i w], ret := .i 8,
    blocks := [
      { label := "entry", args := [("x0", .i w), ("x1", .i w)],
        ops := #[.icmp "v2" pred (.i w) "x0" "x1", .cast "v3" "zext" (.i 1) (.i 8) "v2"],
        term := .ret ("v3", .i 8) }] }

theorem uCmp_spec (R : RtCtx) (T : MTy → TypeAttr) {g : Name} (name : String) {w : Nat}
    {pred : Nat} {pr : LLVM.IntPred} (hpr : LLVM.IntPred.fromNat pred = some pr)
    {f : Nat → Nat → Bool} (h0 : impurePrims false g = some (ofMono (Mono.ub f)))
    (hf : ∀ x y : BitVec w, LLVM.IntPred.eval pr x y = f x.toNat y.toNat) :
    PrimFnSpec R T g [.u w, .u w] (.u 8) (uCmpFn name w pred) := by
  intro _ call _ _ k m vs args v hinv hrl hres
  obtain ⟨a, b, rfl, rfl⟩ := primRes_ub h0 hres
  obtain ⟨x, y, rfl, rfl, rfl⟩ := rvList_u2 hrl
  cases k with
  | zero => exact .inl (runFuncCFG_zero T call _ _ m)
  | succ k =>
    have hrun : runFuncCFG T call (k + 1) (uCmpFn name w pred)
        [RuntimeValue.int w (.val x), .int w (.val y)].toArray m =
        .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth,
          #[.int 8 (.val ((BitVec.ofBool (LLVM.IntPred.eval pr x y)).zeroExtend 8))]) := by
      simp [runFuncCFG, uCmpFn, bindArgs, runFrom, execOps, execOp, Regs.int, Regs.set, castSem,
        LLVM.Int.icmp, LLVM.Int.zext, Id.run, hpr]
    rw [hrun]
    refine .inr ⟨_, rfl, prim_post hinv fun m' => ⟨rfl, ?_⟩⟩
    rw [toNat_zext_ofBool, hf]

/-! ## The shift `UInt64.shiftLeft` -/

/-- The function the emitter emits for `UIntN.shiftLeft`. -/
def uShlFn (name : String) (w : Nat) : MFunc :=
  { name := name, params := [.i w, .i w], ret := .i w,
    blocks := [
      { label := "entry", args := [("x0", .i w), ("x1", .i w)],
        ops := #[.const "c2" (.i w) w, .binop "v3" "urem" (.i w) "x1" "c2",
          .binop "v4" "shl" (.i w) "x0" "v3"],
        term := .ret ("v4", .i w) }] }

theorem uShl_spec (R : RtCtx) (T : MTy → TypeAttr) {g : Name} (name : String) {w : Nat}
    (hw : 0 < w) (hw' : w < 2 ^ w)
    (h0 : impurePrims false g = some (ofMono (Mono.u2 w fun a b => a <<< (b % w)))) :
    PrimFnSpec R T g [.u w, .u w] (.u w) (uShlFn name w) := by
  intro _ call _ _ k m vs args v hinv hrl hres
  obtain ⟨a, b, rfl, rfl⟩ := primRes_u2 h0 hres
  obtain ⟨x, y, rfl, rfl, rfl⟩ := rvList_u2 hrl
  have hwv : (BitVec.ofNat w w).toNat = w := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw']
  have hne : BitVec.ofNat w w ≠ 0#w := fun h => by
    have := congrArg BitVec.toNat h; rw [hwv] at this; simp at this; omega
  have hub : (LLVM.Int.val (BitVec.ofNat w w)).isUnsignedDivisionUB = false := by
    simp [LLVM.Int.isUnsignedDivisionUB, hne]
  have hlt : ¬ (y % BitVec.ofNat w w ≥ BitVec.ofNat w w) := by
    intro h
    simp only [GE.ge, BitVec.le_def, BitVec.toNat_umod, hwv] at h
    have := Nat.mod_lt y.toNat hw; omega
  cases k with
  | zero => exact .inl (runFuncCFG_zero T call _ _ m)
  | succ k =>
    have hrun : runFuncCFG T call (k + 1) (uShlFn name w)
        [RuntimeValue.int w (.val x), .int w (.val y)].toArray m =
        .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth,
          #[.int w (.val (x <<< (y % BitVec.ofNat w w)))]) := by
      simp [runFuncCFG, uShlFn, bindArgs, runFrom, execOps, execOp, Regs.int, Regs.set, binopSem,
        LLVM.Int.urem, LLVM.Int.shl, Id.run, hub, hne, hlt]
    rw [hrun]
    refine .inr ⟨_, rfl, prim_post hinv fun m' => ⟨rfl, ?_⟩⟩
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_umod, hwv]

/-! ## Conversions from `Nat` -/

theorem toBitVec_and_one1 {p : Pointer} {a : Nat} (ha : p.address.toNat = 2 * a + 1) :
    p.address.toBitVec &&& 1#64 = 1#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, UInt64.toNat_toBitVec, ha]
  rw [show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod]
  omega

/-- The first block of an emitted `ofNat`: is the argument a box? -/
def ofNatEntry : MBlock :=
  { label := "entry", args := [("x0", .ptr)],
    ops := #[.cast "v1" "ptrtoint" .ptr (.i 64) "x0", .const "c2" (.i 64) 1,
      .binop "v3" "and" (.i 64) "v1" "c2", .icmp "v4" 0 (.i 64) "v3" "c2"],
    term := .condBr "v4" "small" [] "big" [] }

/-- The slow path of an emitted `ofNat`: `lean_uintN_of_big_nat`. -/
def ofNatBig (w : Nat) (g : String) : MBlock :=
  { label := "big", args := [], ops := #[.call "v5" (.i w) g [("x0", .ptr)]],
    term := .ret ("v5", .i w) }

/-- The function the emitter emits for `UIntN.ofNat` (and `Nat.toUIntN`), `N < 64`. -/
def ofNatFn (name : String) (w : Nat) (g : String) : MFunc :=
  { name := name, params := [.ptr], ret := .i w,
    blocks := [ofNatEntry, ofNatBig w g,
      { label := "small", args := [],
        ops := #[.binop "v6" "lshr" (.i 64) "v1" "c2", .cast "v7" "trunc" (.i 64) (.i w) "v6"],
        term := .ret ("v7", .i w) }] }

/-- The function the emitter emits for `UInt64.ofNat` (`USize.ofNat`). -/
def ofNat64Fn (name : String) (g : String) : MFunc :=
  { name := name, params := [.ptr], ret := .i 64,
    blocks := [ofNatEntry, ofNatBig 64 g,
      { label := "small", args := [],
        ops := #[.binop "v6" "lshr" (.i 64) "v1" "c2"],
        term := .ret ("v6", .i 64) }] }

theorem toBitVec_and_one1_even {p : Pointer} (h : p.address.toNat % 2 = 0) :
    (p.address.toBitVec &&& 1#64 == 1#64) = false := by
  rw [beq_eq_false_iff_ne]
  intro he
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_and, UInt64.toNat_toBitVec] at this
  rw [show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod] at this
  omega

set_option maxRecDepth 20000 in
theorem run_ofNat_big (T : MTy → TypeAttr) (call : CallOracle) (fn : MFunc) (w : Nat) (g : String)
    (rest : List MBlock) (hb : fn.blocks = ofNatEntry :: ofNatBig w g :: rest) (k : Nat)
    (m : MemoryState) (p : Pointer) (hev : p.address.toNat % 2 = 0) :
    runFuncCFG T call (k + 2) fn #[.addr (.val p)] m =
      (call (sym g) #[.addr (.val p)] { m with depth := m.depth + 1 }) >>=
        fun r => match r.2.toList with
          | [rv] => .ok (r.1.popFrame m.depth, #[rv])
          | _ => .fail none := by
  simp only [runFuncCFG, hb]
  simp [ofNatEntry, ofNatBig, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
    Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, Id.run,
    toBitVec_and_one1_even hev, show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval]
  rcases call (sym g) #[.addr (.val p)] { m with depth := m.depth + 1 } with
    _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

set_option maxRecDepth 20000 in
theorem run_ofNat_one (T : MTy → TypeAttr) (call : CallOracle) (fn : MFunc) (w : Nat) (g : String)
    (rest : List MBlock) (hb : fn.blocks = ofNatEntry :: ofNatBig w g :: rest)
    (m : MemoryState) (p : Pointer) :
    ∃ e, runFuncCFG T call 1 fn #[.addr (.val p)] m = .fail e := by
  refine ⟨none, ?_⟩
  simp only [runFuncCFG, hb]
  simp [ofNatEntry, ofNatBig, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
    Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, Id.run,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval]
  split
  · cases List.find? (fun x => x.label == "small") rest with
    | none => rfl
    | some b => simp only; split <;> rfl
  · rfl

/-- The slow path of an emitted `ofNat`: the model of `lean_uintN_of_big_nat`. -/
theorem ofNat_big_spec (R : RtCtx) (T : MTy → TypeAttr) (call : CallOracle) (fn : MFunc) (w : Nat)
    (g : String) (rest : List MBlock) (hb : fn.blocks = ofNatEntry :: ofNatBig w g :: rest)
    (hmodel : UOfBigNat R.nat w (call (sym g))) (k : Nat) (m : MemoryState) (hinv : HeapInv m)
    {p : Pointer} {a : Nat} (hbig : 2 ^ 63 ≤ a) (hA : R.nat.At m p.address.toNat a) :
    OkOrFail (runFuncCFG T call k fn #[.addr (.val p)] m)
      fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 (.u w) (.num (a % 2 ^ w)) rv := by
  match k with
  | 0 => exact .inl (runFuncCFG_zero T call _ _ m)
  | 1 => exact .inl (run_ofNat_one T call fn w g rest hb m p)
  | k + 2 =>
    rw [run_ofNat_big T call fn w g rest hb k m p (R.nat.tag hA).2.1]
    refine callRet_spec (fun m' rv => Rv R m' (.u w) (.num (a % 2 ^ w)) rv) rv_num_mono ?_
    rcases hmodel { m with depth := m.depth + 1 } p a (heapInv_depth hinv _) hbig
      (R.nat.mono (extends_depth m _) hA) with h | ⟨⟨m', rs⟩, he, h1, h2⟩
    · exact .inl h
    · simp only at h1 h2; subst h1 h2
      exact .inr ⟨_, he, RtAlloc.refl (heapInv_depth hinv _), _, rfl, rfl, by simp⟩

set_option maxRecDepth 20000 in
theorem ofNat_spec (R : RtCtx) (T : MTy → TypeAttr) {g : Name} (name : String) {w : Nat}
    (hw : w < 64) (gs : String) (hrt : ∀ {N E}, RtModels N E → UOfBigNat N w (E (sym gs)))
    (h0 : impurePrims false g = some (ofMono (Mono.u1 w id))) :
    PrimFnSpec R T g [.obj] (.u w) (ofNatFn name w gs) := by
  intro _ call _ hmod k m vs args v hinv hrl hres
  obtain ⟨a, rfl, rfl⟩ := primRes_u1 h0 hres
  obtain ⟨p, rfl, hp0⟩ := rvList_obj1 hrl
  rcases hp0 with ⟨ha, hp⟩ | ⟨hbig, hA⟩
  case inr => exact ofNat_big_spec R T call _ w gs _ rfl (hrt hmod) k m hinv hbig hA
  simp only [boxWord] at hp
  match k with
  | 0 => exact .inl (runFuncCFG_zero T call _ _ m)
  | 1 =>
    refine .inl ⟨none, ?_⟩
    simp [runFuncCFG, ofNatFn, ofNatEntry, ofNatBig, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, Id.run,
      toBitVec_and_one1 hp, show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval]
  | k + 2 =>
    have hrun : runFuncCFG T call (k + 2) (ofNatFn name w gs) [RuntimeValue.addr (.val p)].toArray m =
        .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth,
          #[.int w (.val ((BitVec.ofNat 64 a).setWidth w))]) := by
      simp [runFuncCFG, ofNatFn, ofNatEntry, ofNatBig, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
        Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
        LLVM.Int.trunc, Id.run, toBitVec_and_one1 hp, toBitVec_lshr_one' hp,
        show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval, hw]
    rw [hrun]
    refine .inr ⟨_, rfl, prim_post hinv fun m' => ⟨rfl, ?_⟩⟩
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, id]
    rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]

set_option maxRecDepth 20000 in
theorem ofNat64_spec (R : RtCtx) (T : MTy → TypeAttr) {g : Name} (name : String)
    (gs : String) (hrt : ∀ {N E}, RtModels N E → UOfBigNat N 64 (E (sym gs)))
    (h0 : impurePrims false g = some (ofMono (Mono.u1 64 id))) :
    PrimFnSpec R T g [.obj] (.u 64) (ofNat64Fn name gs) := by
  intro _ call _ hmod k m vs args v hinv hrl hres
  obtain ⟨a, rfl, rfl⟩ := primRes_u1 h0 hres
  obtain ⟨p, rfl, hp0⟩ := rvList_obj1 hrl
  rcases hp0 with ⟨ha, hp⟩ | ⟨hbig, hA⟩
  case inr => exact ofNat_big_spec R T call _ 64 gs _ rfl (hrt hmod) k m hinv hbig hA
  simp only [boxWord] at hp
  match k with
  | 0 => exact .inl (runFuncCFG_zero T call _ _ m)
  | 1 =>
    refine .inl ⟨none, ?_⟩
    simp [runFuncCFG, ofNat64Fn, ofNatEntry, ofNatBig, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, Id.run,
      toBitVec_and_one1 hp, show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval]
  | k + 2 =>
    have hrun : runFuncCFG T call (k + 2) (ofNat64Fn name gs) [RuntimeValue.addr (.val p)].toArray m =
        .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth,
          #[.int 64 (.val (BitVec.ofNat 64 a))]) := by
      simp [runFuncCFG, ofNat64Fn, ofNatEntry, ofNatBig, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
        Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
        Id.run, toBitVec_and_one1 hp, toBitVec_lshr_one' hp,
        show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval]
    rw [hrun]
    refine .inr ⟨_, rfl, prim_post hinv fun m' => ⟨rfl, ?_⟩⟩
    simp

/-! ## Conversions to `Nat` -/

/-- The function the emitter emits for `UIntN.toNat`, `N < 64`. -/
def toNatFn (name : String) (w : Nat) : MFunc :=
  { name := name, params := [.i w], ret := .ptr,
    blocks := [
      { label := "entry", args := [("x0", .i w)],
        ops := #[.cast "v1" "zext" (.i w) (.i 64) "x0", .const "c2" (.i 64) 1,
          .binop "v3" "shl" (.i 64) "v1" "c2", .binop "v4" "or" (.i 64) "v3" "c2",
          .cast "v5" "inttoptr" (.i 64) .ptr "v4"],
        term := .ret ("v5", .ptr) }] }

theorem toNat_spec (R : RtCtx) (T : MTy → TypeAttr) {g : Name} (name : String) {w : Nat}
    (hw : w < 64) (h0 : impurePrims false g = some (ofMono (Mono.u1 w id))) :
    PrimFnSpec R T g [.u w] .obj (toNatFn name w) := by
  intro _ call _ _ k m vs args v hinv hrl hres
  obtain ⟨a, rfl, rfl⟩ := primRes_u1 h0 hres
  obtain ⟨x, rfl, rfl⟩ := rvList_u1 hrl
  have hx : x.toNat < 2 ^ 63 := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega))
  have hbox := box_toNat (x := x.setWidth 64) (by simp; omega)
  cases k with
  | zero => exact .inl (runFuncCFG_zero T call _ _ m)
  | succ k =>
    have hrun : runFuncCFG T call (k + 1) (toNatFn name w) [RuntimeValue.int w (.val x)].toArray m =
        .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth,
          #[.addr (({ m with depth := m.depth + 1 } : MemoryState).ptrFromInt
            (.val ((x.setWidth 64 <<< 1) ||| 1#64)))]) := by
      simp [runFuncCFG, toNatFn, bindArgs, runFrom, execOps, execOp, Regs.int, Regs.set, castSem,
        binopSem, LLVM.Int.zext, LLVM.Int.shl, LLVM.Int.or, Id.run, hw]
    rw [hrun]
    obtain ⟨q, hq, hqa⟩ := ptrFromInt_val ({ m with depth := m.depth + 1 } : MemoryState)
      ((x.setWidth 64 <<< 1) ||| 1#64)
    rw [hq]
    refine .inr ⟨_, rfl, prim_post hinv fun m' => ?_⟩
    simp only [Rv, RObj, NatObj, boxWord, id, Nat.mod_eq_of_lt x.isLt]
    refine .inl ⟨hx, ?_⟩
    rw [hqa, hbox]; simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by omega)]

/-- The function the emitter emits for `UInt64.toNat` (`USize.toNat`); a number of `2^63` or
    more goes to `g` (`lean_big_uint64_to_nat`, `lean_big_usize_to_nat`, the Lean-runtime development). -/
def toNat64Fn (name : String) (g : String) : MFunc :=
  { name := name, params := [.i 64], ret := .ptr,
    blocks := [
      { label := "entry", args := [("x0", .i 64)],
        ops := #[.const "c1" (.i 64) 9223372036854775808, .icmp "v2" 6 (.i 64) "x0" "c1"],
        term := .condBr "v2" "small" [] "big" [] },
      { label := "big", args := [],
        ops := #[.call "v3" .ptr g [("x0", .i 64)]],
        term := .ret ("v3", .ptr) },
      { label := "small", args := [],
        ops := #[.const "c4" (.i 64) 1, .binop "v5" "shl" (.i 64) "x0" "c4",
          .binop "v6" "or" (.i 64) "v5" "c4", .cast "v7" "inttoptr" (.i 64) .ptr "v6"],
        term := .ret ("v7", .ptr) }] }

set_option maxRecDepth 20000 in
theorem toNat64_spec (R : RtCtx) (T : MTy → TypeAttr) {g : Name} (name : String)
    (gs : String) (hrt : ∀ {N E}, RtModels N E → NatOfWord N (E (sym gs)))
    (h0 : impurePrims false g = some (ofMono (Mono.u1 64 id))) :
    PrimFnSpec R T g [.u 64] .obj (toNat64Fn name gs) := by
  intro _ call hcall hmod k m vs args v hinv hrl hres
  obtain ⟨a, rfl, rfl⟩ := primRes_u1 h0 hres
  obtain ⟨x, rfl, rfl⟩ := rvList_u1 hrl
  have hult : x.ult (9223372036854775808#64) = decide (x.toNat < 2 ^ 63) := by
    simp [BitVec.ult]
  match k with
  | 0 => exact .inl (runFuncCFG_zero T call _ _ m)
  | 1 =>
    refine .inl ⟨none, ?_⟩
    simp [runFuncCFG, toNat64Fn, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Int.icmp, Id.run,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]
  | k + 2 =>
    by_cases hx : x.toNat < 2 ^ 63
    · have hu : x.ult (9223372036854775808#64) = true := by rw [hult]; simpa using hx
      have hbox := box_toNat (x := x) hx
      have hrun : runFuncCFG T call (k + 2) (toNat64Fn name gs) [RuntimeValue.int 64 (.val x)].toArray m =
          .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth,
            #[.addr (({ m with depth := m.depth + 1 } : MemoryState).ptrFromInt
              (.val ((x <<< 1) ||| 1#64)))]) := by
        simp [runFuncCFG, toNat64Fn, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
          Regs.set, castSem, binopSem, LLVM.Int.icmp, LLVM.Int.shl, LLVM.Int.or, Id.run, hu,
          show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]
      rw [hrun]
      obtain ⟨q, hq, hqa⟩ := ptrFromInt_val ({ m with depth := m.depth + 1 } : MemoryState)
        ((x <<< 1) ||| 1#64)
      rw [hq]
      refine .inr ⟨_, rfl, prim_post hinv fun m' => ?_⟩
      simp only [Rv, RObj, NatObj, boxWord, id, Nat.mod_eq_of_lt x.isLt]
      exact .inl ⟨hx, by rw [hqa, hbox]⟩
    · have hu : x.ult (9223372036854775808#64) = false := by rw [hult]; simpa using hx
      have hrun : runFuncCFG T call (k + 2) (toNat64Fn name gs) [RuntimeValue.int 64 (.val x)].toArray m =
          (call (sym gs) #[.int 64 (.val x)] { m with depth := m.depth + 1 }) >>=
            fun r => match r.2.toList with
              | [rv] => .ok (r.1.popFrame m.depth, #[rv])
              | _ => .fail none := by
        simp [runFuncCFG, toNat64Fn, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
          Regs.set, castSem, binopSem, LLVM.Int.icmp, Id.run, hu,
          show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]
        rcases call (sym gs) #[.int 64 (.val x)] { m with depth := m.depth + 1 } with
          _ | _ | ⟨m', rs⟩ <;> simp
        rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]
      rw [hrun]
      have h1 := (hrt hmod) { m with depth := m.depth + 1 } x (heapInv_depth hinv _) (by omega)
      refine callRet_spec _ rv_num_mono (natRes_post ?_)
      simpa only [id, Nat.mod_eq_of_lt x.isLt] using h1

/-! ## Instances -/

theorem u8div_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt8.div [.u 8, .u 8] (.u 8) (uDivFn (mangle (nameStr ``UInt8.div)) 8 true) :=
  uDiv_spec R T _ true (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))
theorem u64mod_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt64.mod [.u 64, .u 64] (.u 64) (uDivFn (mangle (nameStr ``UInt64.mod)) 64 false) :=
  uDiv_spec R T _ false (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))
theorem u64decEq_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt64.decEq [.u 64, .u 64] (.u 8) (uCmpFn (mangle (nameStr ``UInt64.decEq)) 64 0) :=
  uCmp_spec R T _ (pr := .eq) rfl (f := (· == ·)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) fun x y => by
    simp only [LLVM.IntPred.eval]
    by_cases h : x = y
    · subst h; simp
    · have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
      rw [beq_false_of_ne h, beq_false_of_ne this]
theorem u32decLt_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt32.decLt [.u 32, .u 32] (.u 8) (uCmpFn (mangle (nameStr ``UInt32.decLt)) 32 6) :=
  uCmp_spec R T _ (pr := .ult) rfl (f := fun a b => decide (a < b)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) fun x y => by
    simp [LLVM.IntPred.eval, BitVec.ult]
theorem u64shiftLeft_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt64.shiftLeft [.u 64, .u 64] (.u 64) (uShlFn (mangle (nameStr ``UInt64.shiftLeft)) 64) :=
  uShl_spec R T _ (by decide) (by decide) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))
theorem u8ofNat_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt8.ofNat [.obj] (.u 8) (ofNatFn (mangle (nameStr ``UInt8.ofNat)) 8 "lean_uint8_of_big_nat") :=
  ofNat_spec R T _ (by decide) _ (fun h => h.uint8OfNat) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))
theorem u16ofNat_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt16.ofNat [.obj] (.u 16) (ofNatFn (mangle (nameStr ``UInt16.ofNat)) 16 "lean_uint16_of_big_nat") :=
  ofNat_spec R T _ (by decide) _ (fun h => h.uint16OfNat) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))
theorem u32ofNat_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt32.ofNat [.obj] (.u 32) (ofNatFn (mangle (nameStr ``UInt32.ofNat)) 32 "lean_uint32_of_big_nat") :=
  ofNat_spec R T _ (by decide) _ (fun h => h.uint32OfNat) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))
theorem u64ofNat_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt64.ofNat [.obj] (.u 64) (ofNat64Fn (mangle (nameStr ``UInt64.ofNat)) "lean_uint64_of_big_nat") :=
  ofNat64_spec R T _ _ (fun h => h.uint64OfNat) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))
theorem u8toNat_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt8.toNat [.u 8] .obj (toNatFn (mangle (nameStr ``UInt8.toNat)) 8) :=
  toNat_spec R T _ (by decide) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))
theorem u16toNat_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt16.toNat [.u 16] .obj (toNatFn (mangle (nameStr ``UInt16.toNat)) 16) :=
  toNat_spec R T _ (by decide) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))
theorem u32toNat_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt32.toNat [.u 32] .obj (toNatFn (mangle (nameStr ``UInt32.toNat)) 32) :=
  toNat_spec R T _ (by decide) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))
theorem u64toNat_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt64.toNat [.u 64] .obj (toNat64Fn (mangle (nameStr ``UInt64.toNat)) "lean_big_uint64_to_nat") :=
  toNat64_spec R T _ _ (fun h => h.uint64ToNat) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

/-! ## `USize`, on a 64-bit platform

The λpure semantics gives `USize` the width `System.Platform.numBits` (`Mono.uintTypes`); the
emitter computes on `i64`. The emitted functions are those of `UInt64`; their specifications hold
when `System.Platform.numBits = 64`. -/

theorem usizeMul_spec (hnb : System.Platform.numBits = 64) (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``USize.mul [.u 64, .u 64] (.u 64) (uBinFn (mangle (nameStr ``USize.mul)) 64 "mul") :=
  uBin_spec R T _ (impurePrims_uint rfl rfl rfl rfl
    (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp, hnb])) (hop_mul 64)
theorem usizeSub_spec (hnb : System.Platform.numBits = 64) (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``USize.sub [.u 64, .u 64] (.u 64) (uBinFn (mangle (nameStr ``USize.sub)) 64 "sub") :=
  uBin_spec R T _ (f := fun a b => a + (2 ^ 64 - b)) (impurePrims_uint rfl rfl rfl rfl
    (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp, hnb])) (hop_sub 64)
theorem usizeOfNat_spec (hnb : System.Platform.numBits = 64) (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``USize.ofNat [.obj] (.u 64) (ofNat64Fn (mangle (nameStr ``USize.ofNat)) "lean_usize_of_big_nat") :=
  ofNat64_spec R T _ _ (fun h => h.usizeOfNat) (impurePrims_uint rfl rfl rfl rfl
    (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp, hnb]))
theorem usizeToNat_spec (hnb : System.Platform.numBits = 64) (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``USize.toNat [.u 64] .obj (toNat64Fn (mangle (nameStr ``USize.toNat)) "lean_big_usize_to_nat") :=
  toNat64_spec R T _ _ (fun h => h.usizeToNat) (impurePrims_uint rfl rfl rfl rfl
    (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp, hnb]))

end PureVeir.Proof
