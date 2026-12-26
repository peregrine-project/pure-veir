module

public import PureVeir.Proof.PrimArith
public import PureVeir.Proof.UIntPassB.Spec64
public import PureVeir.Proof.BitOp
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Interpreter.Memory

/-!
# Builtins that are one word operation on the unboxed numbers: `Nat.land`, `Nat.lor`, `Nat.xor`

The bit-operation development. The emitted function `bitFn name op g` unboxes the two arguments, applies the word operation
`op`, and boxes the result; an argument that is not a box goes to the runtime's entry point `g`.
`bit_spec` is its specification for every `op` whose meaning on 64-bit words is `f` (`hop`, the form of
`hop_and`, …) and that keeps numbers below `2^63` below `2^63`. `land_spec`, `lor_spec` and `xor_spec`
are instances: a further operation of this form is one more instance.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The function the emitter emits for a binary `Nat` builtin that is the word operation `op`, with the
    runtime entry point `g`. -/
def bitFn (name op g : String) : MFunc :=
  { name := name, params := [.ptr, .ptr], ret := .ptr,
    blocks := [
      natEntry, natBig .ptr g,
      { label := "small", args := [],
        ops := #[.binop "v9" "lshr" (.i 64) "v2" "c4",
                 .binop "v10" "lshr" (.i 64) "v3" "c4",
                 .const "c11" (.i 64) 0,
                 .binop "v12" op (.i 64) "v9" "v10"],
        term := .br "box" [("v12", .i 64)] },
      { label := "box", args := [("n", .i 64)],
        ops := #[.binop "v13" "shl" (.i 64) "n" "c4",
                 .binop "v14" "or" (.i 64) "v13" "c4",
                 .cast "v15" "inttoptr" (.i 64) .ptr "v14"],
        term := .ret ("v15", .ptr) }] }

/-- The function the emitter emits for `Nat.land`. -/
def landFn (name : String) : MFunc := bitFn name "and" "lean_nat_big_land"

/-- The function the emitter emits for `Nat.lor`. -/
def lorFn (name : String) : MFunc := bitFn name "or" "lean_nat_big_lor"

/-- The function the emitter emits for `Nat.xor`. -/
def xorFn (name : String) : MFunc := bitFn name "xor" "lean_nat_big_xor"

section
variable {op : String} {f : Nat → Nat → Nat}


/-- The run of `bitFn` on two boxes. -/
theorem run_bit (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name g : String)
    (hop : ∀ x y : BitVec 64, binopSem op (LLVM.Int.val x) (LLVM.Int.val y) =
      some (.val (BitVec.ofNat 64 (f x.toNat y.toNat))))
    (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (ha' : a < 2 ^ 63) (hb' : b < 2 ^ 63) (hf : f a b < 2 ^ 63) :
    ∃ p' : Pointer, runFuncCFG T call (k + 3) (bitFn name op g) #[.addr (.val p), .addr (.val q)] m =
      .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth, #[.addr (.val p')]) ∧
        p'.address.toNat = 2 * f a b + 1 := by
  have h1 : ∀ x y : BitVec 64, binopSem "and" (.val x) (.val y) = some (.val (x &&& y)) := fun _ _ => rfl
  have h2 : ∀ x y : BitVec 64, binopSem "or" (.val x) (.val y) = some (.val (x ||| y)) := fun _ _ => rfl
  have h3 : ∀ x : BitVec 64, binopSem "lshr" (.val x) (.val 1#64) = some (.val (x >>> 1#64)) := fun _ => rfl
  have h4 : ∀ x : BitVec 64, binopSem "shl" (.val x) (.val 1#64) = some (.val (x <<< 1#64)) := fun _ => rfl
  have h5 := hop (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)] at h5
  have hbox := box_toNat (x := BitVec.ofNat 64 (f a b))
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show f a b < 2 ^ 64 by omega)]; exact hf)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show f a b < 2 ^ 64 by omega)] at hbox
  obtain ⟨p', hp', hv⟩ := ptrFromInt_val { m with depth := m.depth + 1 }
    ((BitVec.ofNat 64 (f a b) <<< 1) ||| 1#64)
  refine ⟨p', ?_, hv.trans hbox⟩
  generalize f a b = c at h5 hp'
  simp [bitFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
    Regs.set, castSem, LLVM.Ptr.toInt, LLVM.Int.icmp, h1, h2, h3, h4, h5, hp', toBitVec_and_one ha hb,
    toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, Id.run,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval]


/-- Below fuel 3 the run stops before the boxing block. -/
theorem run_bit_low (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (hk : k < 3) (name g : String)
    (hop : ∀ x y : BitVec 64, binopSem op (LLVM.Int.val x) (LLVM.Int.val y) =
      some (.val (BitVec.ofNat 64 (f x.toNat y.toNat))))
    (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1) :
    ∃ e, runFuncCFG T call k (bitFn name op g) #[.addr (.val p), .addr (.val q)] m = .fail e := by
  have h1 : ∀ x y : BitVec 64, binopSem "and" (.val x) (.val y) = some (.val (x &&& y)) := fun _ _ => rfl
  have h3 : ∀ x : BitVec 64, binopSem "lshr" (.val x) (.val 1#64) = some (.val (x >>> 1#64)) := fun _ => rfl
  match k, hk with
  | 0, _ => exact runFuncCFG_zero T call _ _ m
  | 1, _ => exact run_big2_one T call _ .ptr g _ rfl m p q
  | 2, _ =>
    refine ⟨none, ?_⟩
    simp [bitFn, natEntry, natBig, runFuncCFG, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, LLVM.Ptr.toInt, LLVM.Int.icmp, h1, h3, hop, toBitVec_and_one ha hb, Id.run,
      show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval]

/-- **The specification of a builtin that is one word operation.** -/
theorem bit_spec (R : RtCtx) (T : MTy → TypeAttr) (n : Name) (g : String)
    (hop : ∀ x y : BitVec 64, binopSem op (LLVM.Int.val x) (LLVM.Int.val y) =
      some (.val (BitVec.ofNat 64 (f x.toNat y.toNat))))
    (hlt : ∀ a b, a < 2 ^ 63 → b < 2 ^ 63 → f a b < 2 ^ 63)
    (hn0 : impurePrims false n = (Mono.monoNatPrims false n).map ofMono)
    (hn1 : natPrims false n = some (nat2 fun a b => .nat (f a b)))
    (hmodel : ∀ {N : NatRep} {E : CallOracle}, RtModels N E → NatFn2 N (E (sym g)) f) :
    PrimFnSpec R T n [.obj, .obj] .obj (bitFn (mangle (nameStr n)) op g) := by
  intro _ call _ hmod k m vs args w hinv hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims hn0 hn1 hres
  have hw' := ofMono_nat hw
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr =>
    rw [hw']; exact big2_natFn R T call _ _ _ rfl k m hinv hp0 hq0 hbig hev _ (hmodel hmod)
  by_cases hk : k < 3
  · exact .inl (run_bit_low T call k hk _ g hop m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have hf := hlt a b ha hb
  obtain ⟨p', he, hp'⟩ := run_bit T call k (mangle (nameStr n)) g hop m hp hq ha hb hf
  refine .inr ⟨_, he, prim_post hinv fun m'' => ?_⟩
  rw [hw']
  simp only [Rv, RObj, NatObj, boxWord]
  exact .inl ⟨by omega, by omega⟩

end

theorem impurePrims_land :
    impurePrims false ``Nat.land = (Mono.monoNatPrims false ``Nat.land).map ofMono := rfl

theorem impurePrims_lor :
    impurePrims false ``Nat.lor = (Mono.monoNatPrims false ``Nat.lor).map ofMono := rfl

theorem impurePrims_xor :
    impurePrims false ``Nat.xor = (Mono.monoNatPrims false ``Nat.xor).map ofMono := rfl

/-! ## The facts of every operation of the table `BitOp` -/

theorem BitOp.hop (o : BitOp) (x y : BitVec 64) : binopSem o.word (LLVM.Int.val x) (LLVM.Int.val y) =
    some (.val (BitVec.ofNat 64 (o.sem x.toNat y.toNat))) := by
  cases o
  · exact hop_and 64 x y
  · exact hop_or 64 x y
  · exact hop_xor 64 x y

theorem BitOp.prim_impure (o : BitOp) :
    impurePrims false o.prim = (Mono.monoNatPrims false o.prim).map ofMono := by cases o <;> rfl

theorem BitOp.prim_nat (o : BitOp) :
    natPrims false o.prim = some (nat2 fun a b => .nat (o.sem a b)) := by cases o <;> rfl

theorem RtModels.bit {N : NatRep} {E : CallOracle} (h : RtModels N E) (o : BitOp) :
    NatFn2 N (E (sym o.big)) o.sem := by
  cases o
  · exact h.land
  · exact h.lor
  · exact h.xor

/-- **The emitted `Nat.land`.** -/
theorem land_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``Nat.land [.obj, .obj] .obj (landFn (mangle (nameStr ``Nat.land))) :=
  bit_spec (f := (· &&& ·)) R T ``Nat.land _ (hop_and 64) (fun a _ _ hb => Nat.and_lt_two_pow a hb)
    impurePrims_land rfl fun h => h.land

/-- **The emitted `Nat.lor`.** -/
theorem lor_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``Nat.lor [.obj, .obj] .obj (lorFn (mangle (nameStr ``Nat.lor))) :=
  bit_spec (f := (· ||| ·)) R T ``Nat.lor _ (hop_or 64) (fun _ _ ha hb => Nat.or_lt_two_pow ha hb)
    impurePrims_lor rfl fun h => h.lor

/-- **The emitted `Nat.xor`.** -/
theorem xor_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``Nat.xor [.obj, .obj] .obj (xorFn (mangle (nameStr ``Nat.xor))) :=
  bit_spec (f := (· ^^^ ·)) R T ``Nat.xor _ (hop_xor 64) (fun _ _ ha hb => Nat.xor_lt_two_pow ha hb)
    impurePrims_xor rfl fun h => h.xor

end PureVeir.Proof
