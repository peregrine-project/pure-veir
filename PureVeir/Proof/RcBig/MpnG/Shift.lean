module

public import PureVeir.Proof.RcBig.MpnG.Base
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The shifts only add objects

The proofs of `Mpn/Shift.lean` with the relations of `MpnG/Base.lean`.
-/

@[expose] public section

namespace PureVeir.Proof.RcBig.MpnG

open PureVeir.Proof.Mpn
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- **`lean_nat_shiftl`** meets its field on the memories with `NLA`, for `limbRep`. -/
theorem shiftlFn_spec (hC : MulCalls call) (F : Nat) :
    NewFn2 (runFuncCFG T call F shiftlFn) (· <<< ·) := by
  refine newFn2_of_views fun m a b as bs hinv hnla ha hb hva hvb => ?_
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hva' := hva.mono (extends_depth m (m.depth + 1))
  have hvb' := hvb.mono (extends_depth m (m.depth + 1))
  have has := hva.size
  have hap := hva.length_pos
  have hbs := hvb.size
  refine Safe.func (b := slEntry) (rest := [slNz, slOne, slGo, slWhole, slBits, natZero, oomB])
    rfl rfl (P := RetNum m (lval as <<< lval bs)) ?_ F
  have b1 : blockOf shiftlFn.blocks "nz" = some slNz := rfl
  have b2 : blockOf shiftlFn.blocks "one" = some slOne := rfl
  have b3 : blockOf shiftlFn.blocks "go" = some slGo := rfl
  have b4 : blockOf shiftlFn.blocks "whole" = some slWhole := rfl
  have b5 : blockOf shiftlFn.blocks "bits" = some slBits := rfl
  have hoom : ∀ regs, Enters T call shiftlFn.blocks
      (fun r => RetNum m (lval as <<< lval bs) (r.2.popFrame m.depth, #[r.1])) regs (enter m)
      "oom" [] := fun _ => oom_enters hC.limb.alloc rfl hinv' hnla.depth_succ
  refine Safe.step ?_
  simp only [slEntry]
  run_ops [word_eq ha (show 1 < 2 ^ 64 by decide)]
  refine .ok ⟨a = 1, inferInstance, by run_ops [argBit], fun h1 => ?_, fun _ => ?_⟩
  · -- the number 0
    refine zero_enters rfl hnla (RtAlloc.refl hinv') ?_
    rcases hva with ⟨n, -, h2, rfl⟩ | ⟨d, ho, -⟩
    · have : n = 0 := by rw [h1] at h2; simp only [boxWord] at h2; omega
      subst this; simp
    · have := ho.even; omega
  simp only [Enters, b1, slNz]
  run_ops [bindInto]
  refine Safe.step ?_
  refine okOrFail_call [argPtr b] (by run_ops [])
    (hC.limb.len _ b bs hinv' hnla.depth_succ hb hvb') ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  run_ops [word_eq (show bs.length < 2 ^ 64 by omega) (show 1 < 2 ^ 64 by decide)]
  refine .ok ⟨bs.length = 1, inferInstance, by run_ops [argBit], fun h1 => ?_, fun _ => hoom _⟩
  obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp h1
  have hs := (limbs_cons.mp hvb.limbs).1
  rw [lval_singleton] at hoom ⊢
  simp only [Enters, b2, slOne]
  run_ops [bindInto]
  refine Safe.step ?_
  refine okOrFail_call [argPtr b] (by run_ops [])
    (hC.low _ b [s] hinv' hnla.depth_succ hb hvb') ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  refine okOrFail_call [argPtr a] (by run_ops [])
    (hC.limb.len _ a as hinv' hnla.depth_succ ha hva') ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  run_ops [List.headD_cons, word_div64 hs, word_ult (show s / 64 + as.length < 2 ^ 64 by omega)
    (show 2 ^ 60 < 2 ^ 64 by decide)]
  refine .ok ⟨s / 64 + as.length < 2 ^ 60, inferInstance, by run_ops [argBit], fun hk => ?_,
    fun _ => hoom _⟩
  -- the array of `q + an + 1` words
  have hval := fun ls => shl_value (lval as) s (ls := ls)
  generalize hqd : s / 64 = q at *
  simp only [Enters, b3, slGo]
  run_ops [bindInto]
  refine Safe.step ?_
  run_ops []
  refine okOrFail_call [argWord (8 * (q + as.length + 1))] (by run_ops []) (by
    rw [hC.limb.alloc]
    exact alloc_rule (RtAlloc.refl hinv') hnla.depth_succ (n := 8 * (q + as.length + 1))
      (by omega)) ?_
  rintro m1 rs ⟨hr1, hn1, -, rp, rfl, -, hrp, hrlt, hh1, -, hfr⟩
  refine ⟨_, rfl, ?_⟩
  run_ops []
  rw [Nat.add_assoc rp]
  refine okOrFail_call [argPtr a, argPtr (rp + (8 * q + 8))] (by run_ops [])
    (limbs_in hC.limb.limbs hinv' hr1 hn1 (by omega) hh1 hfr ha hva') ?_
  rintro m2 rs ⟨p, rfl, hr2, hn2, hw2, hs2, hpl⟩
  refine ⟨_, rfl, ?_⟩
  have hh2 := hw2.heapHolds hh1
  -- the zero words
  refine okOrFail_call [argPtr rp, argWord q] (by run_ops [])
    (hC.zero m2 rp q hr2.heap hn2 (LiveHolds.of_heapHolds (hh2.sub (by omega) (by omega)))) ?_
  rintro m3 rs ⟨h3, w3, d3⟩
  refine ⟨_, h3, ?_⟩
  have hh3 := w3.heapHolds hh2
  have hr3 := hr2.writes w3 (hfr.sub (by omega) (by omega)) hinv'
  have hn3 := w3.nla hn2
  have hsrc : WordsAt m3 p as := w3.wordsAt hs2 (by unfold Apart at hpl; omega)
  have hlr : (List.replicate q 0).length = q := List.length_replicate
  run_ops [word_mod64, word_eq (show s % 64 < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
  refine .ok ⟨s % 64 = 0, inferInstance, by run_ops [argBit], fun h0 => ?_, fun h0 => ?_⟩
  · -- whole limbs
    simp only [Enters, b4, slWhole]
    run_ops [bindInto]
    refine Safe.step ?_
    refine okOrFail_call [argPtr (rp + 8 * q), argPtr p, argWord as.length, argWord 0]
      (by run_ops [])
      (copy_rule hC.limb.incr hr3.heap hn3 rfl hsrc
        (LiveHolds.of_heapHolds (hh3.sub (by omega) (by omega)))
        (by unfold Apart at hpl; unfold BelowOrPast; omega)) ?_
    rintro m4 rs ⟨h4, w4, d4⟩
    refine ⟨_, h4, ?_⟩
    obtain ⟨c1, c2⟩ := lo_hi d3 hlr d4 w4
    have hlen : (List.replicate q 0 ++ as).length = q + as.length := by
      rw [List.length_append, hlr]
    exact nat_ret hC.limb.nat hnla (hr3.writes w4 (hfr.sub (by omega) (by omega)) hinv')
      (w4.nla hn3) (ls := List.replicate q 0 ++ as) (n := q + as.length)
      ⟨by rw [hlen]; exact (w4.heapHolds hh3).sub (by omega) (by omega), c2, c1⟩ hlen hrp
      (hval as (by rw [h0, Nat.pow_zero, Nat.mul_one])) (hfr.sub (by omega) (by omega)) (by run_ops []) (by run_ops [])
  · -- whole limbs and bits
    simp only [Enters, b5, slBits]
    run_ops [bindInto]
    refine Safe.step ?_
    obtain ⟨m4, st4, hr4, w4, d4⟩ := store_first (rp := rp + 8 * q) (n := 8 * (as.length + 1)) hinv'
      hr3 (hh3.sub (by omega) (by omega)) (by omega) (hfr.sub (by omega) (by omega))
    simp only [argWord] at st4
    run_ops [st4]
    have hh4 := w4.heapHolds hh3
    refine okOrFail_call [argPtr (rp + 8 * q), argPtr p, argWord as.length, argWord (s % 64)]
      (by run_ops [])
      (hC.shift m4 (rp + 8 * q) p as (s % 64) 0
        ⟨hr4.heap, w4.wordsAt hsrc (by unfold Apart at hpl; omega),
          LiveHolds.of_heapHolds (hh4.sub (by omega) (by omega)), d4, by omega, by omega,
          Nat.pow_pos (by decide), by unfold Apart at hpl; omega⟩) ?_
    rintro m5 rs ⟨rv, h5, w5, d5⟩
    refine ⟨_, h5, ?_⟩
    have hkl : (kShl as (s % 64) 0).length = as.length + 1 := by simp only [kShl, toWords_length]
    obtain ⟨c1, c2⟩ := lo_hi (w4.wordsAt d3 (by rw [hlr]; omega)) hlr d5 w5
    have hlen : (List.replicate q 0 ++ kShl as (s % 64) 0).length = q + as.length + 1 := by
      rw [List.length_append, hlr, hkl]; omega
    refine nat_ret hC.limb.nat hnla (hr4.writes w5 (hfr.sub (by omega) (by omega)) hinv')
      (w5.nla (w4.nla hn3)) (ls := List.replicate q 0 ++ kShl as (s % 64) 0)
      (n := q + as.length + 1) ⟨by rw [hlen]; exact w5.heapHolds hh4, c2, c1⟩ hlen hrp
      (hval _ ?_) hfr (by run_ops []) (by run_ops [])
    rw [lval_kShl hva.limbs (by omega) (Nat.pow_pos (by decide)), Nat.add_zero]

/-- **`lean_nat_big_shiftr`** on all numbers. -/
theorem shiftrFn_spec (hC : MulCalls call) (F : Nat) :
    NewFn2 (runFuncCFG T call F shiftrFn) (· >>> ·) := by
  refine newFn2_of_views fun m a b as bs hinv hnla ha hb hva hvb => ?_
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hva' := hva.mono (extends_depth m (m.depth + 1))
  have hvb' := hvb.mono (extends_depth m (m.depth + 1))
  have has := hva.size
  have hbs := hvb.size
  refine Safe.func (b := srEntry) (rest := [srBig, srOne, srGo, srWhole, srBits, natZero, oomB])
    rfl rfl (P := RetNum m (lval as >>> lval bs)) ?_ F
  have b1 : blockOf shiftrFn.blocks "big" = some srBig := rfl
  have b2 : blockOf shiftrFn.blocks "one" = some srOne := rfl
  have b3 : blockOf shiftrFn.blocks "go" = some srGo := rfl
  have b4 : blockOf shiftrFn.blocks "whole" = some srWhole := rfl
  have b5 : blockOf shiftrFn.blocks "bits" = some srBits := rfl
  refine Safe.step ?_
  simp only [srEntry]
  refine okOrFail_call [argPtr b] (by run_ops [])
    (hC.limb.len _ b bs hinv' hnla.depth_succ hb hvb') ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  refine okOrFail_call [argPtr a] (by run_ops [])
    (hC.limb.len _ a as hinv' hnla.depth_succ ha hva') ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  run_ops [word_eq (show bs.length < 2 ^ 64 by omega) (show 1 < 2 ^ 64 by decide)]
  refine .ok ⟨bs.length = 1, inferInstance, by run_ops [argBit], fun h1 => ?_, fun h1 => ?_⟩
  rotate_left
  · -- a shift amount of two or more limbs
    have h64 := hvb.two_limbs h1
    simp only [Enters, b1, srBig]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [word_ult (show as.length < 2 ^ 64 by omega) (show 2 ^ 58 < 2 ^ 64 by decide)]
    refine .ok ⟨as.length < 2 ^ 58, inferInstance, by run_ops [argBit], fun h => ?_,
      fun _ => oom_enters hC.limb.alloc rfl hinv' hnla.depth_succ⟩
    exact zero_enters rfl hnla (RtAlloc.refl hinv') (shr_zero hva.limbs (by omega))
  obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp h1
  have hs := (limbs_cons.mp hvb.limbs).1
  rw [lval_singleton]
  simp only [Enters, b2, srOne]
  run_ops [bindInto]
  refine Safe.step ?_
  refine okOrFail_call [argPtr b] (by run_ops [])
    (hC.low _ b [s] hinv' hnla.depth_succ hb hvb') ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  run_ops [List.headD_cons, word_div64 hs, word_ult (show s / 64 < 2 ^ 64 by omega)
    (show as.length < 2 ^ 64 by omega)]
  refine .ok ⟨s / 64 < as.length, inferInstance, by run_ops [argBit], fun hq => ?_, fun hq =>
    zero_enters rfl hnla (RtAlloc.refl hinv') (shr_zero hva.limbs (by omega))⟩
  -- the array of `hn + 1` words
  have hval := shr_value hva.limbs (Nat.le_of_lt hq)
  generalize hqd : s / 64 = q at *
  have hld : (as.drop q).length = as.length - q := List.length_drop
  simp only [Enters, b3, srGo]
  run_ops [bindInto]
  refine Safe.step ?_
  run_ops [word_sub (Nat.le_of_lt hq)]
  refine okOrFail_call [argWord (8 * (as.length - q + 1))] (by run_ops []) (by
    rw [hC.limb.alloc]
    exact alloc_rule (RtAlloc.refl hinv') hnla.depth_succ (n := 8 * (as.length - q + 1))
      (by omega)) ?_
  rintro m1 rs ⟨hr1, hn1, -, rp, rfl, -, hrp, hrlt, hh1, -, hfr⟩
  refine ⟨_, rfl, ?_⟩
  run_ops []
  refine okOrFail_call [argPtr a, argPtr (rp + 8)] (by run_ops [])
    (limbs_in hC.limb.limbs hinv' hr1 hn1 (by omega) hh1 hfr ha hva') ?_
  rintro m2 rs ⟨p, rfl, hr2, hn2, hw2, hs2, hp2⟩
  refine ⟨_, rfl, ?_⟩
  have hh2 := hw2.heapHolds hh1
  have hsrc : WordsAt m2 (p + 8 * q) (as.drop q) := hs2.drop (Nat.le_of_lt hq)
  -- the source is above the lowest word of the result, or below the array
  have hpl : rp + 8 ≤ p + 8 * q ∨ p + 8 * q + 8 * (as.length - q) ≤ rp := by
    unfold Apart at hp2; omega
  run_ops [word_mod64, word_eq (show s % 64 < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
  refine .ok ⟨s % 64 = 0, inferInstance, by run_ops [argBit], fun h0 => ?_, fun h0 => ?_⟩
  · -- whole limbs
    simp only [Enters, b4, srWhole]
    run_ops [bindInto]
    refine Safe.step ?_
    refine okOrFail_call [argPtr rp, argPtr (p + 8 * q), argWord (as.length - q), argWord 0]
      (by run_ops [])
      (copy_rule hC.limb.incr hr2.heap hn2 hld hsrc
        (LiveHolds.of_heapHolds (hh2.sub (by omega) (by omega)))
        (hpl.imp (fun h => by omega) (fun h => h))) ?_
    rintro m3 rs ⟨h3, w3, d3⟩
    refine ⟨_, h3, ?_⟩
    refine nat_ret hC.limb.nat hnla (hr2.writes w3 (hfr.sub (by omega) (by omega)) hinv')
      (w3.nla hn2) (ls := as.drop q) (n := as.length - q)
      ⟨by rw [hld]; exact (w3.heapHolds hh2).sub (by omega) (by omega), d3.2⟩ hld hrp ?_
      (hfr.sub (by omega) (by omega)) (by run_ops []) (by run_ops [])
    rw [hval, h0, Nat.pow_zero, Nat.div_one]
  · -- whole limbs and bits
    simp only [Enters, b5, srBits]
    run_ops [bindInto]
    refine Safe.step ?_
    obtain ⟨m3, st3, hr3, w3, d3⟩ := store_first hinv' hr2 hh2 (by omega) hfr
    simp only [argWord] at st3
    run_ops [st3, word_sub (show s % 64 ≤ 64 by omega)]
    have hh3 := w3.heapHolds hh2
    refine okOrFail_call [argPtr rp, argPtr (p + 8 * q), argWord (as.drop q).length,
        argWord (64 - s % 64)] (by rw [hld]; run_ops [])
      (hC.shift m3 rp (p + 8 * q) (as.drop q) (64 - s % 64) 0
        ⟨hr3.heap, w3.wordsAt hsrc (by rw [hld]; omega),
          LiveHolds.of_heapHolds (hh3.sub (by omega) (by rw [hld]; omega)), d3, by omega, by omega,
          Nat.pow_pos (by decide), by rw [hld]; omega⟩) ?_
    rintro m4 rs ⟨rv, h4, w4, d4⟩
    refine ⟨_, h4, ?_⟩
    rw [hld] at w4
    have hkl : (kShl (as.drop q) (64 - s % 64) 0).length = as.length - q + 1 := by
      simp only [kShl, toWords_length, hld]
    have d5 := d4.drop (k := 1) (by omega)
    have hdl : ((kShl (as.drop q) (64 - s % 64) 0).drop 1).length = as.length - q := by
      rw [List.length_drop, hkl]; omega
    refine nat_ret hC.limb.nat hnla (hr3.writes w4 hfr hinv')
      (w4.nla (w3.nla hn2)) (ls := (kShl (as.drop q) (64 - s % 64) 0).drop 1) (n := as.length - q)
      (d := rp + 8)
      ⟨by rw [hdl]; exact (w4.heapHolds hh3).sub (by omega) (by omega), d5.2⟩ hdl (by omega) ?_
      (hfr.sub (by omega) (by omega)) (by run_ops []) (by run_ops [])
    rw [hval, lval_shr (hva.limbs.drop q) (by omega) (by omega)]

end PureVeir.Proof.RcBig.MpnG
