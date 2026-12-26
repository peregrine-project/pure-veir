module

public import PureVeir.Proof.RcBig.MpnG.AddSub
public import PureVeir.Proof.Mpn.BitOp
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The bitwise operations only add objects

The proofs of `Mpn/Bits.lean` with the relations of `MpnG/Base.lean`, for every `BitOp`.
-/

@[expose] public section

namespace PureVeir.Proof.RcBig.MpnG

open PureVeir.Proof.Mpn
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- The operations `ops` return `op a b` for operands of which the first is not shorter. -/
def SortedOps (T : MTy → TypeAttr) (call : CallOracle) (ops : List MOp) (op : Nat → Nat → Nat) : Prop :=
  ∀ {m : MemoryState}, HeapInv m → NLA m → ∀ {a b : Nat} {as bs : List Nat}, a < 2 ^ 64 →
    b < 2 ^ 64 → View m a as → View m b bs → (a % 2 = 0 ∨ b % 2 = 0) → bs.length ≤ as.length →
    ∀ {regs : Regs} {bl : List MBlock}, regs "a" = some (argPtr a) → regs "b" = some (argPtr b) →
      regs "an" = some (argWord as.length) → regs "bn" = some (argWord bs.length) →
      OkOrFail (execOps T call ops (regs, enter m)) fun s =>
        Exits T call bl (fun r => RetNum m (op (lval as) (lval bs)) (r.2.popFrame m.depth, #[r.1])) s.1 s.2
          (.ret ("res", .ptr))

theorem sortFn_spec {name : String} {ops : List MOp} {op : Nat → Nat → Nat}
    (hcomm : ∀ a b, op a b = op b a) (hlen : LenSpec (call (sym "pg_nat_len")))
    (hgo : SortedOps T call ops op) (F : Nat) :
    GoodFn2 (runFuncCFG T call F (sortFn name ops)) Big2 op := by
  refine goodFn2_of_views fun m x y as bs hinv hnla hx hy hva hvb hxy => ?_
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hbs := hvb.size
  have has := hva.size
  refine Safe.func (b := addEntry) (rest := [hopBlock "swap" "go" swapArgs,
    hopBlock "keep" "go" keepArgs, sortGo ops]) rfl rfl (P := RetNum m (op (lval as) (lval bs))) ?_ F
  have b1 : blockOf (sortFn name ops).blocks "go" = some (sortGo ops) := rfl
  refine Safe.step ?_
  simp only [addEntry]
  refine okOrFail_call [argPtr x] (by run_ops [])
    (hlen _ x as hinv' hnla.depth_succ hx (hva.mono (extends_depth m _))) ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  refine okOrFail_call [argPtr y] (by run_ops [])
    (hlen _ y bs hinv' hnla.depth_succ hy (hvb.mono (extends_depth m _))) ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  run_ops [word_ult (show as.length < 2 ^ 64 by omega) (show bs.length < 2 ^ 64 by omega)]
  refine .ok ⟨as.length < bs.length, inferInstance, by run_ops [argBit], fun h => ?_, fun h => ?_⟩
  · refine Enters.hop (t := "go") (args := swapArgs) rfl ?_
    simp only [Enters, b1, swapArgs]
    run_ops [sortGo, bindInto, Option.map_some]
    rw [hcomm]
    exact Safe.step (hgo hinv hnla hy hx hvb hva hxy.symm (by omega) (by run_ops [])
      (by run_ops []) (by run_ops []) (by run_ops []))
  · refine Enters.hop (t := "go") (args := keepArgs) rfl ?_
    simp only [Enters, b1, keepArgs]
    run_ops [sortGo, bindInto, Option.map_some]
    exact Safe.step (hgo hinv hnla hx hy hva hvb hxy (by omega) (by run_ops [])
      (by run_ops []) (by run_ops []) (by run_ops []))

/-- The array of `k` words, the limbs of the operands, and the kernel on the common length. -/
theorem bitPre_rule (hC : LimbCalls call) {op : Nat → Nat → Nat} {kn : String}
    (hK : BitRun op (call (sym kn))) {m : MemoryState} (hinv : HeapInv m) (hnla : NLA m)
    {a b : Nat} {as bs : List Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hva : View m a as)
    (hvb : View m b bs) (hab : a % 2 = 0 ∨ b % 2 = 0) (hl : bs.length ≤ as.length) {k : Nat}
    (hk : bs.length ≤ k) (hk' : k ≤ as.length) {regs : Regs} {kr : String}
    (r1 : regs "a" = some (argPtr a)) (r2 : regs "b" = some (argPtr b))
    (r4 : regs "bn" = some (argWord bs.length)) (r5 : regs kr = some (argWord k)) (n1 : kr ≠ "c8")
    {os : List MOp} {R : Regs × MemoryState → Prop}
    (h : ∀ m' regs' rp p, RtAlloc (enter m) m' → NLA m' → HeapHolds m' rp (8 * k) →
      FreshIn (enter m) rp (8 * k) → 65536 ≤ rp →
      WordsAt m' rp (List.zipWith op (as.take bs.length) bs) →
      WordsAt m' (p + 8 * bs.length) (as.drop bs.length) →
      BelowOrPast (rp + 8 * bs.length) (p + 8 * bs.length) (as.length - bs.length) →
      regs' "rp" = some (argPtr rp) → regs' "ap" = some (argPtr p) → regs' "c8" = some (argWord 8) →
      (∀ t, t ∉ ["c8", "sz", "rp", "ap", "bp", "kv"] → regs' t = regs t) →
      OkOrFail (execOps T call os (regs', m')) R) :
    OkOrFail (execOps T call (bitPre kr kn ++ os) (regs, enter m)) R := by
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hsz := hva.size
  have hbp := hvb.length_pos
  simp only [bitPre, List.cons_append, List.nil_append]
  run_ops [n1, r5]
  refine okOrFail_call [argWord (8 * k)] (by run_ops []) (by
    rw [hC.alloc]
    exact alloc_rule (RtAlloc.refl hinv') hnla.depth_succ (n := 8 * k) (by omega)) ?_
  rintro m1 rs ⟨hr1, hn1, -, rp, rfl, -, hrp, hrlt, hh1, -, hfr⟩
  refine ⟨_, rfl, ?_⟩
  refine operands_rule hC.limbs hinv' hr1 hn1 (by omega) hh1 hfr ha hb
    (hva.mono (extends_depth m _)) (hvb.mono (extends_depth m _)) hab (by run_ops [r1])
    (by run_ops [r2]) (by run_ops []) (by decide) (by decide) ?_
  intro m2 p q hr2 hn2 hh2 hsa hsb
  have hlt : (as.take bs.length).length = bs.length := by rw [List.length_take]; omega
  refine okOrFail_call [argPtr rp, argPtr p, argPtr q, argWord bs.length] (by run_ops [r4])
    (hK m2 rp p q (as.take bs.length) bs bs.length
      ⟨hr2.heap, hlt, rfl, hsa.words.take _, hsb.words,
        LiveHolds.of_heapHolds (hh2.sub (Nat.le_refl _) (by omega)), hsa.below hl,
        hsb.below (Nat.le_refl _)⟩) ?_
  rintro m3 rs ⟨rv, h1, w3, d3⟩
  refine ⟨_, h1, ?_⟩
  refine h m3 _ rp p (hr2.writes w3 (hfr.sub (Nat.le_refl _) (by omega)) hinv') (w3.nla hn2)
    (w3.heapHolds hh2) hfr hrp d3 (hsa.rest hl (by omega) w3) ?_ (by run_ops []) (by run_ops [])
    (by run_ops []) ?_
  · unfold BelowOrPast
    rcases hsa.place with ⟨rfl, -⟩ | h | h <;> omega
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ht
    simp only [regs_set_apply, t1, t2, t3, t4, t5, t6, ite_false]

theorem land_sorted (hC : LimbCalls call) (hK : BitRun (· &&& ·) (call (sym andName))) :
    SortedOps T call landOps (· &&& ·) := by
  intro m hinv hnla a b as bs ha hb hva hvb hab hl regs bl r1 r2 r3 r4
  refine bitPre_rule hC hK hinv hnla ha hb hva hvb hab hl (Nat.le_refl _) hl r1 r2 r4 r4
    (by decide) ?_
  intro m1 regs1 rp p hr1 hn1 hh1 hfr hrp hw _ _ q1 _ _ hreg
  obtain ⟨hlen, hval⟩ := bitwise_and.sorted hva.limbs hvb.limbs hl
  have q2 : regs1 "bn" = some (argWord bs.length) := (hreg "bn" (by simp)).trans r4
  refine nat_ret hC.nat hnla hr1 hn1 (n := bs.length) ⟨by rw [hlen]; exact hh1, hw.2⟩ hlen hrp ?_ hfr q1 q2
  show _ = lval as &&& lval bs
  rw [hval, Nat.and_zero, Nat.mul_zero, Nat.add_zero]

theorem tail_sorted (hC : LimbCalls call) {f : Nat → Nat → Nat} {g : Bool → Bool → Bool}
    (hf : Bitwise f g) (h0 : ∀ x, f x 0 = x) {kn : String} (hK : BitRun f (call (sym kn))) :
    SortedOps T call (tailOps kn) f := by
  intro m hinv hnla a b as bs ha hb hva hvb hab hl regs bl r1 r2 r3 r4
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  refine bitPre_rule hC hK hinv hnla ha hb hva hvb hab hl hl (Nat.le_refl _) r1 r2 r4 r3
    (by decide) ?_
  intro m1 regs1 rp p hr1 hn1 hh1 hfr hrp hw hrest hbp q1 q3 q4 hreg
  obtain ⟨hlen, hval⟩ := hf.sorted hva.limbs hvb.limbs hl
  have q2 : regs1 "bn" = some (argWord bs.length) := (hreg "bn" (by simp)).trans r4
  have q5 : regs1 "an" = some (argWord as.length) := (hreg "an" (by simp)).trans r3
  have hld : (as.drop bs.length).length = as.length - bs.length := List.length_drop
  run_ops [q1, q2, q3, q4, q5, word_sub hl]
  refine okOrFail_call [argPtr (rp + 8 * bs.length), argPtr (p + 8 * bs.length),
      argWord (as.length - bs.length), argWord 0] (by run_ops [])
    (copy_rule hC.incr hr1.heap hn1 hld hrest
      (LiveHolds.of_heapHolds (hh1.sub (by omega) (by omega))) hbp) ?_
  rintro m2 rs ⟨h1, w2, d2⟩
  refine ⟨_, h1, ?_⟩
  obtain ⟨c1, c2⟩ := lo_hi hw hlen d2 w2
  have hr2 := hr1.writes w2 (hfr.sub (by omega) (by omega)) hinv'
  have hlen' : (List.zipWith f (as.take bs.length) bs ++ as.drop bs.length).length = as.length := by
    rw [List.length_append, hlen, hld]; omega
  refine nat_ret hC.nat hnla hr2 (w2.nla hn1) (n := as.length)
    ⟨by rw [hlen']; exact w2.heapHolds hh1, c2, c1⟩ hlen' hrp ?_ hfr (by run_ops [q1]) (by run_ops [q5])
  rw [hval, h0, lval_append, hlen]

/-- **The bitwise operations** meet their fields on the memories with `NLA`, for `limbRep`. -/
theorem bitFn_spec (hC : MulCalls call) (o : BitOp) (F : Nat) :
    GoodFn2 (runFuncCFG T call F o.fn) Big2 o.sem := by
  cases o
  · exact sortFn_spec Nat.and_comm hC.limb.len (land_sorted hC.limb hC.1.and) F
  · exact sortFn_spec Nat.or_comm hC.limb.len (tail_sorted hC.limb bitwise_or Nat.or_zero hC.1.ior) F
  · exact sortFn_spec Nat.xor_comm hC.limb.len (tail_sorted hC.limb bitwise_xor Nat.xor_zero hC.1.xor) F

end PureVeir.Proof.RcBig.MpnG
