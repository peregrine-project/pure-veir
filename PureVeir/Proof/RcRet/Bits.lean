module

public import PureVeir.Proof.RcRet.Mul
public import PureVeir.Proof.Mpn.BitOp
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The bitwise operations return

Restated from `RcNumRt/Bits.lean` for runs that return, with the bytes `bitB`.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open PureVeir.Proof.RcMain.Free (CntObj cntRep)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Mpn PureVeir.Proof.Mpn.Cnt

variable {T : MTy → TypeAttr} {call : CallOracle} {lim c : Nat}

/-- The operations `ops` return `op a b` for operands of which the first is not shorter. -/
def SortedOpsC (lim : Nat) (T : MTy → TypeAttr) (call : CallOracle) (ops : List MOp) (op : Nat → Nat → Nat) : Prop :=
  ∀ {c : Nat} {m : MemoryState}, HeapInv m → NLA m → ∀ {a b : Nat} {as bs : List Nat},
    Room lim (cell (8 * as.length) + 48 + c) m → a < 2 ^ 64 →
    b < 2 ^ 64 → ViewC m a as → ViewC m b bs → (a % 2 = 0 ∨ b % 2 = 0) → bs.length ≤ as.length →
    ∀ {regs : Regs} {bl : List MBlock}, regs "a" = some (argPtr a) → regs "b" = some (argPtr b) →
      regs "an" = some (argWord as.length) → regs "bn" = some (argWord bs.length) →
      OkOrFail (execOps T call ops (regs, enter m)) fun s =>
        Exits T call bl (fun r => RetN lim c m (op (lval as) (lval bs)) (r.2.popFrame m.depth, #[r.1])) s.1 s.2
          (.ret ("res", .ptr))

theorem sortFn_specC {name : String} {ops : List MOp} {op : Nat → Nat → Nat}
    (hcomm : ∀ a b, op a b = op b a) (hlen : LenSpecC (call (sym "pg_nat_len")))
    (hgo : SortedOpsC lim T call ops op) (F : Nat) :
    FnC2 lim (runFuncCFG T call F (sortFn name ops)) Big2 bitB op := by
  refine fnC2_of_views fun c m x y as bs hinv hnla hrm hx hy hva hvb hxy => ?_
  simp only [bitB, ← viewC_wl hva, ← viewC_wl hvb] at hrm
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hbs := hvb.size
  have has := hva.size
  refine Safe.func (b := addEntry) (rest := [hopBlock "swap" "go" swapArgs,
    hopBlock "keep" "go" keepArgs, sortGo ops]) rfl rfl (P := RetN lim c m (op (lval as) (lval bs))) ?_ F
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
    exact Safe.step (hgo hinv hnla (hrm.sub (by unfold cell; omega)) hy hx hvb hva hxy.symm (by omega) (by run_ops [])
      (by run_ops []) (by run_ops []) (by run_ops []))
  · refine Enters.hop (t := "go") (args := keepArgs) rfl ?_
    simp only [Enters, b1, keepArgs]
    run_ops [sortGo, bindInto, Option.map_some]
    exact Safe.step (hgo hinv hnla (hrm.sub (by unfold cell; omega)) hx hy hva hvb hxy (by omega) (by run_ops [])
      (by run_ops []) (by run_ops []) (by run_ops []))

/-- The array of `k` words, the limbs of the operands, and the kernel on the common length. -/
theorem bitPre_ruleC (hC : CallsC lim call) {op : Nat → Nat → Nat} {kn : String}
    (hK : BitRun lim op (call (sym kn))) {m : MemoryState} (hinv : HeapInv m) (hnla : NLA m)
    {a b : Nat} {as bs : List Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hva : ViewC m a as)
    (hvb : ViewC m b bs) (hab : a % 2 = 0 ∨ b % 2 = 0) (hl : bs.length ≤ as.length) {k : Nat}
    (hrm : Room lim (cell (8 * k) + 48 + c) m)
    (hk : bs.length ≤ k) (hk' : k ≤ as.length) {regs : Regs} {kr : String}
    (r1 : regs "a" = some (argPtr a)) (r2 : regs "b" = some (argPtr b))
    (r4 : regs "bn" = some (argWord bs.length)) (r5 : regs kr = some (argWord k)) (n1 : kr ≠ "c8")
    {os : List MOp} {R : Regs × MemoryState → Prop}
    (h : ∀ m' regs' rp p, Own lim (48 + c) (enter m) m' [m.objects.size] → NLA m' →
      ObjAt m' m.objects.size rp (8 * k) →
      Fresh (enter m) rp (8 * k) → 65536 ≤ rp →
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
    exact alloc_ruleC (c := 48 + c) (Own.refl hinv' (hrm.enter.sub (by omega))) hnla.depth_succ (n := 8 * k)
      (by omega)) ?_
  rintro m1 rs ⟨hr1, hn1, -, rp, rfl, -, hrp, hrlt, ho1, -, hfr⟩
  refine ⟨_, rfl, ?_⟩
  refine operands_ruleC hC.limbs hinv' hr1 hn1 (by omega) (objAt_holds ho1) hfr ha hb
    (hva.mono (extends_depth m _)) (hvb.mono (extends_depth m _)) hab (by run_ops [r1])
    (by run_ops [r2]) (by run_ops []) (by decide) (by decide) ?_
  intro m2 p q hr2 hn2 hh2 e2 hsa hsb
  have hlt : (as.take bs.length).length = bs.length := by rw [List.length_take]; omega
  refine okOrFail_call [argPtr rp, argPtr p, argPtr q, argWord bs.length] (by run_ops [r4])
    (hK m2 rp p q (as.take bs.length) bs bs.length hr2.next
      ⟨hr2.heap, hlt, rfl, hsa.words.take _, hsb.words,
        LiveHolds.of_heapHolds (hh2.sub (Nat.le_refl _) (by omega)), hsa.below hl,
        hsb.below (Nat.le_refl _)⟩) ?_
  rintro m3 rs ⟨rv, h1, w3, d3⟩
  refine ⟨_, h1, ?_⟩
  refine h m3 _ rp p (hr2.writes w3 (hfr.sub (Nat.le_refl _) (by omega)) hinv') (w3.nla hn2)
    (objAt_congr ho1 (w3.objects.trans e2)) hfr hrp d3 (hsa.rest hl (by omega) w3) ?_ (by run_ops []) (by run_ops [])
    (by run_ops []) ?_
  · unfold BelowOrPast
    rcases hsa.place with ⟨rfl, -⟩ | h | h <;> omega
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ht
    simp only [regs_set_apply, t1, t2, t3, t4, t5, t6, ite_false]

theorem land_sortedC (hC : CallsC lim call) (hK : BitRun lim (· &&& ·) (call (sym andName))) :
    SortedOpsC lim T call landOps (· &&& ·) := by
  intro c m hinv hnla a b as bs hrm ha hb hva hvb hab hl regs bl r1 r2 r3 r4
  refine bitPre_ruleC (c := c) hC hK hinv hnla ha hb hva hvb hab hl (hrm.sub (by unfold cell; omega)) (Nat.le_refl _) hl
    r1 r2 r4 r4 (by decide) ?_
  intro m1 regs1 rp p hr1 hn1 ho1 hfr hrp hw _ _ q1 _ _ hreg
  obtain ⟨hlen, hval⟩ := bitwise_and.sorted hva.limbs hvb.limbs hl
  have hbp := hvb.length_pos
  have q2 : regs1 "bn" = some (argWord bs.length) := (hreg "bn" (by simp)).trans r4
  refine nat_retC hC.nat hinv hnla hr1 hn1 (j := m.objects.size) (Nat.le_refl _) ho1 (by omega)
    (Nat.le_refl _) hw.2.1 hw.2.2 hlen hrp ?_ (by simp) (fun _ h => h) q1 q2
  show _ = lval as &&& lval bs
  rw [hval, Nat.and_zero, Nat.mul_zero, Nat.add_zero]

theorem tail_sortedC (hC : CallsC lim call) {f : Nat → Nat → Nat} {g : Bool → Bool → Bool}
    (hf : Bitwise f g) (h0 : ∀ x, f x 0 = x) {kn : String} (hK : BitRun lim f (call (sym kn))) :
    SortedOpsC lim T call (tailOps kn) f := by
  intro c m hinv hnla a b as bs hrm ha hb hva hvb hab hl regs bl r1 r2 r3 r4
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  refine bitPre_ruleC hC hK hinv hnla ha hb hva hvb hab hl hrm hl (Nat.le_refl _) r1 r2 r4 r3
    (by decide) ?_
  intro m1 regs1 rp p hr1 hn1 ho1 hfr hrp hw hrest hbp q1 q3 q4 hreg
  obtain ⟨hlen, hval⟩ := hf.sorted hva.limbs hvb.limbs hl
  have hap := hva.length_pos
  have hh1 := objAt_holds ho1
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
  refine nat_retC hC.nat hinv hnla hr2 (w2.nla hn1) (j := m.objects.size) (Nat.le_refl _)
    (objAt_congr ho1 w2.objects) (by omega) (Nat.le_refl _) c2 c1 hlen' hrp ?_ (by simp) (fun _ h => h)
    (by run_ops [q1]) (by run_ops [q5])
  rw [hval, h0, lval_append, hlen]

/-- **The bitwise operations return**: the result, as a box or a new number of count 1. -/
theorem bitFn_specC (hC : MulCallsC lim call) (o : BitOp) (F : Nat) :
    FnC2 lim (runFuncCFG T call F o.fn) Big2 bitB o.sem := by
  have hK := hC.bit o
  cases o
  · exact sortFn_specC Nat.and_comm hC.limb.len (land_sortedC hC.limb hK) F
  · exact sortFn_specC Nat.or_comm hC.limb.len (tail_sortedC hC.limb bitwise_or Nat.or_zero hK) F
  · exact sortFn_specC Nat.xor_comm hC.limb.len (tail_sortedC hC.limb bitwise_xor Nat.xor_zero hK) F

end PureVeir.Proof.RcRet
