module

public import PureVeir.Proof.RcNumRt.OvfMul
public import PureVeir.Proof.RcLink.KnotLink
import all Veir.Interpreter.Memory

/-!
# The runtime with counts has good results at `lean_nat_overflow_mul`

The counted knots answer `lean_nat_overflow_mul` by the linked function with a check of its result
(`ovfRt`, `RcMul/Model.lean`). This file proves that the check removes nothing for the runtimes with counts:

* `ovfRes_of_rtCnt`: the field `ovf` of the contract `RtCnt` gives a good result, for every product below
  `2^63`, in a tidy mode. `ovfRt_of_rtCnt`: so the knot's answer is the linked function.
* `ovfRes_of_dead`: the same from `OvfMulDead`.
* `ovfRt_module`: in a module with the functions of the counted runtime, wherever the runtime returns, the
  knot's answer is VeIR's run of the module's function.
-/

@[expose] public section

namespace PureVeir.Proof

open PureVeir.Proof.RcMain.Free (NumM RtCnt)
open PureVeir.Proof.RcLink PureVeir.Proof.Mpn.Cnt
open PureVeir.Proof.Mpn (KernelRuns)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- **The contract of a runtime with counted numbers gives a good result** at a product below `2^63`. The
    contract says nothing on the depth and on the frames, so `E` keeps them by `OracleNLA`. -/
theorem ovfRes_of_rtCnt [NumM] (ht : NumM.tidy) {N : NatRep} {E : CallOracle} (hC : RtCnt N E)
    (hE : OracleNLA E) {m : MemoryState} (hinv : HeapInv m) (hnla : NLA m) {x y : BitVec 64}
    (hs : x.toNat * y.toNat < 2 ^ 63) :
    OkOrFail (E (sym "lean_nat_overflow_mul") #[.int 64 (.val x), .int 64 (.val y)] m)
      (OvfRes #[.int 64 (.val x), .int 64 (.val y)] m) := by
  rcases hC.ovf m x y hinv with h | ⟨r, hr, ⟨hinv', hmem⟩, p, hp, hn⟩
  · exact .inl h
  refine .inr ⟨r, hr, ?_⟩
  obtain ⟨hnla', hdep⟩ := hE _ _ _ _ hr hnla
  have ha : p.address.toNat = boxWord (x.toNat * y.toNat) := by
    rcases hn with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · omega
  have hodd : p.address.toNat % 2 = 1 := by rw [ha]; unfold boxWord; omega
  have hpp : p = ptrAt (boxWord (x.toNat * y.toNat)) := by
    obtain ⟨w⟩ := p
    unfold ptrAt
    rw [← ha, UInt64.ofNat_toNat]
  refine ⟨⟨x, y, rfl, hs, by rw [hp, hpp]⟩, ?_, hdep, fun _ => hnla'⟩
  rcases hmem with ⟨hq, -⟩ | ⟨p', hp', hf, -⟩ | ⟨p', e, hp', he, hnew⟩
  · exact ⟨hq.grow, hq.dead ht, fun _ => hinv'⟩
  · exact hf.elim
  · rw [hp] at hp'
    cases hp'
    obtain ⟨c, hc, -⟩ := hnew.num
    have := hc.even
    omega

/-- **The check of the knot removes nothing from a runtime with the contract `RtCnt`**: at a product below
    `2^63` both fail, or the knot's answer is the linked function. -/
theorem ovfRt_of_rtCnt [NumM] (ht : NumM.tidy) {N : NatRep} {E : CallOracle} (hC : RtCnt N E)
    (hE : OracleNLA E) {m : MemoryState} (hinv : HeapInv m) (hnla : NLA m) {x y : BitVec 64}
    (hs : x.toNat * y.toNat < 2 ^ 63) :
    letI : OvfRt := ⟨E (sym "lean_nat_overflow_mul")⟩
    (∃ e, E (sym "lean_nat_overflow_mul") #[.int 64 (.val x), .int 64 (.val y)] m = .fail e ∧
      ovfRt #[.int 64 (.val x), .int 64 (.val y)] m = .fail none) ∨
    ovfRt #[.int 64 (.val x), .int 64 (.val y)] m =
      E (sym "lean_nat_overflow_mul") #[.int 64 (.val x), .int 64 (.val y)] m :=
  letI : OvfRt := ⟨E (sym "lean_nat_overflow_mul")⟩
  ovfRt_eq (ovfRes_of_rtCnt ht hC hE hinv hnla hs)

/-- New objects that are dead keep `NLA`. -/
theorem deadGrow_nla {m m' : MemoryState} (h : DeadGrow m m') (hn : NLA m) : NLA m' := by
  intro o ho k hk hlt
  obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp ho
  cases hl : o.live with
  | false => rfl
  | true =>
    have h1 := h.live hj hl
    rw [h.depth] at hlt
    rw [← hl]
    exact hn o (Array.mem_of_getElem? h1) k hk hlt

/-- The box of a product below `2^63` with new objects only dead ones is a good result. -/
theorem ovfRes_of_dead {m : MemoryState} {x y : BitVec 64} {r : MemoryState × Array RuntimeValue}
    (hs : x.toNat * y.toNat < 2 ^ 63)
    (hr : r.2 = #[.addr (.val (ptrAt (boxWord (x.toNat * y.toNat))))]) (h : DeadGrow m r.1) :
    OvfRes #[.int 64 (.val x), .int 64 (.val y)] m r :=
  ⟨⟨x, y, rfl, hs, hr⟩, ⟨h.grow, fun j o hj hl _ => (h.dead j o hj hl).2, fun _ => h.heap⟩, h.depth,
    deadGrow_nla h⟩

/-- **The knot's answer in a module with the counted runtime**: at a product below `2^63`, the runtime fails
    at the fuel `F`, or the knot's answer is its result, the box of the product with only dead new objects. -/
theorem ovfRt_module {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} (hT : TOK T)
    (hM : RcHandlers M) (hrun : RcMain.Free.CntLink.cntShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (F : Nat) {m : MemoryState} {x y : BitVec 64} (hinv : HeapInv m)
    (hnla : NLA m) (hs : x.toNat * y.toNat < 2 ^ 63) :
    OkOrFail (RcMain.Free.CntLink.moduleCnt M T F (sym "lean_nat_overflow_mul")
        #[.int 64 (.val x), .int 64 (.val y)] m)
      fun r => @ovfRt (ovfOf M) #[.int 64 (.val x), .int 64 (.val y)] m = .ok r ∧
        OvfRes #[.int 64 (.val x), .int 64 (.val y)] m r :=
  (RcMain.Free.CntLink.ovfMulDead_module hT hM hrun hK F hinv hnla hs).mono fun r ⟨h1, h2, h3⟩ => by
    have hg := ovfRes_of_dead hs h2 h3
    exact ⟨(@ovfRt_iff (ovfOf M) _ _ _).mpr ⟨h1, hg⟩, hg⟩

end PureVeir.Proof
