module

public import PureVeir.Proof.RcBig.MpnG.Base
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Addition and subtraction only add objects

The proofs of `Mpn/AddSub.lean` with the relations of `MpnG/Base.lean`: the result is a box or a new
object, whose limbs are in the array that the function allocates.
-/

@[expose] public section

namespace PureVeir.Proof.RcBig.MpnG

open PureVeir.Proof.Mpn
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}


/-- **The two operands of a function**, not both boxes, with a new array of `N` bytes at `rp`: the
    calls of `pg_nat_limbs` give the addresses `p`, `q` of their limbs, both sources for the array.
    `m₀` is the memory at the start of the function. -/
theorem operands_rule (hf : LimbsSpec (call (sym "pg_nat_limbs"))) {m₀ m : MemoryState}
    (hinv : HeapInv m₀) (hr : RtAlloc m₀ m) (hn : NLA m) {rp N a b : Nat} {as bs : List Nat}
    (hN : 8 ≤ N) (hh : HeapHolds m rp N) (hfr : FreshIn m₀ rp N) (ha : a < 2 ^ 64)
    (hb : b < 2 ^ 64) (hva : View m₀ a as) (hvb : View m₀ b bs) (hab : a % 2 = 0 ∨ b % 2 = 0)
    {ra rb rr ap bp : String} {os : List MOp} {regs : Regs} {R : Regs × MemoryState → Prop}
    (r1 : regs ra = some (argPtr a)) (r2 : regs rb = some (argPtr b))
    (r3 : regs rr = some (argPtr rp)) (n1 : rb ≠ ap) (n2 : rr ≠ ap)
    (h : ∀ m' p q, RtAlloc m₀ m' → NLA m' → HeapHolds m' rp N → Source m' rp N p as →
      Source m' rp N q bs →
      OkOrFail (execOps T call os ((regs.set ap (argPtr p)).set bp (argPtr q), m')) R) :
    OkOrFail (execOps T call (.call ap .ptr "pg_nat_limbs" [(ra, .ptr), (rr, .ptr)] ::
      .call bp .ptr "pg_nat_limbs" [(rb, .ptr), (rr, .ptr)] :: os) (regs, m)) R := by
  refine okOrFail_call [argPtr a, argPtr rp] (by simp [r1, r3])
    (limbs_rule hf hinv hr hn hN hh hfr ha hva) ?_
  rintro m1 rs ⟨p, rfl, hr1, hn1, hh1, hw1, hs1, hc1⟩
  refine ⟨_, rfl, ?_⟩
  refine okOrFail_call [argPtr b, argPtr rp]
    (by simp [Regs.set_other _ _ n1, Regs.set_other _ _ n2, r2, r3])
    (limbs_rule hf hinv hr1 hn1 hN hh1 hfr hb hvb) ?_
  rintro m2 rs ⟨q, rfl, hr2, hn2, hh2, hw2, hs2, hc2⟩
  refine ⟨_, rfl, h m2 p q hr2 hn2 hh2 ?_ hs2⟩
  rcases hc2 with ⟨-, h1, -⟩ | h1
  · have h1 : m2 = m1 := h1
    subst h1; exact hs1
  · rcases hc1 with ⟨-, -, h3⟩ | h3
    · exact ⟨hw2.wordsAt hs1.words (by unfold Apart at h3; omega), .inr h3⟩
    · omega

theorem lin_rule {K : List Nat → List Nat → List Nat × Nat} {g : Nat → Nat → Nat × Nat}
    {P : Nat → Prop} {kn ln : String} (hK : LinRun K (call (sym kn)))
    (hL : ScanSpec g P (call (sym ln)))
    (hKs : ∀ as bs, Limbs as → Limbs bs → as.length = bs.length →
      (K as bs).1.length = as.length ∧ P (K as bs).2)
    {m₀ m : MemoryState} (hinv : HeapInv m₀) (hr : RtAlloc m₀ m) (hn : NLA m) {rp N ap bp : Nat}
    {as bs : List Nat} (hh : HeapHolds m rp N) (hfr : FreshIn m₀ rp N)
    (hN : 8 * as.length ≤ N) (hl : bs.length ≤ as.length) (hsa : Source m rp N ap as)
    (hsb : Source m rp N bp bs) {os : List MOp} {regs : Regs} {R : Regs × MemoryState → Prop}
    (r1 : regs "rp" = some (argPtr rp)) (r2 : regs "ap" = some (argPtr ap))
    (r3 : regs "bp" = some (argPtr bp)) (r4 : regs "an" = some (argWord as.length))
    (r5 : regs "bn" = some (argWord bs.length)) (r6 : regs "c8" = some (argWord 8))
    (h : ∀ m' regs' ws, ws = (K (as.take bs.length) bs).1 ++
        (scan g (as.drop bs.length) (K (as.take bs.length) bs).2).1 →
      RtAlloc m₀ m' → NLA m' → HeapHolds m' rp N → ws.length = as.length → WordsAt m' rp ws →
      regs' "cz" = some (argWord (scan g (as.drop bs.length) (K (as.take bs.length) bs).2).2) →
      (∀ t, t ∉ ["cy", "o", "r1", "a1", "hn", "cz"] → regs' t = regs t) →
      OkOrFail (execOps T call os (regs', m')) R) :
    OkOrFail (execOps T call (linOps kn ln ++ os) (regs, m)) R := by
  have hlt : (as.take bs.length).length = bs.length := by rw [List.length_take]; omega
  have hld : (as.drop bs.length).length = as.length - bs.length := List.length_drop
  have hroom := hh.lt
  obtain ⟨k1, k2⟩ := hKs _ _ (hsa.words.2.1.take bs.length) hsb.words.2.1 hlt
  rw [hlt] at k1
  simp only [linOps, List.cons_append, List.nil_append]
  -- the kernel
  refine okOrFail_call [argPtr rp, argPtr ap, argPtr bp, argWord bs.length]
    (by simp [r1, r2, r3, r5]) (hK m rp ap bp (as.take bs.length) bs bs.length
      ⟨hr.heap, hlt, rfl, hsa.words.take _, hsb.words,
        LiveHolds.of_heapHolds (hh.sub (Nat.le_refl _) (by omega)), hsa.below hl,
        hsb.below (Nat.le_refl _)⟩) ?_
  rintro m1 rs ⟨e1, w1, d1⟩
  refine ⟨_, e1, ?_⟩
  have hr1 := hr.writes w1 (hfr.sub (Nat.le_refl _) (by omega)) hinv
  have hn1 := w1.nla hn
  have hh1 := w1.heapHolds hh
  have hrest := hsa.rest hl (by omega) w1
  run_ops [r1, r2, r3, r4, r5, r6, word_sub hl]
  -- the loop
  refine okOrFail_call [argPtr (rp + 8 * bs.length), argPtr (ap + 8 * bs.length),
      argWord (as.length - bs.length), argWord (K (as.take bs.length) bs).2] (by run_ops [])
    (hL m1 _ _ _ _ _ hr1.heap hn1 hld hrest
      (LiveHolds.of_heapHolds (hh1.sub (by omega) (by omega))) (by
        rcases hsa.below hl with h | h
        · exact .inl (by omega)
        · rcases hsa.place with ⟨h', -⟩ | h' | h'
          · exact .inl (by omega)
          · exact .inl (by omega)
          · exact .inr (by omega)) k2) ?_
  rintro m2 rs ⟨h1, w2, d2⟩
  refine ⟨_, h1, ?_⟩
  have w2' : Writes m1 m2 (rp + 8 * bs.length) (8 * (as.length - bs.length)) := w2
  obtain ⟨b1, b2⟩ := lo_hi d1 k1 d2 w2'
  have hlen : ((K (as.take bs.length) bs).1 ++
      (scan g (as.drop bs.length) (K (as.take bs.length) bs).2).1).length = as.length := by
    rw [List.length_append, k1, scan_length, hld]; omega
  have hh2 := w2'.heapHolds hh1
  refine h m2 _ _ rfl (hr1.writes w2' (hfr.sub (by omega) (by omega)) hinv) (w2'.nla hn1) hh2 hlen
    ⟨LiveHolds.of_heapHolds (hh2.sub (Nat.le_refl _) (by omega)), b2, b1⟩ (by run_ops []) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ht
  simp only [regs_set_apply, t1, t2, t3, t4, t5, t6, ite_false]

/-- The block `go`, for operands of which the first is not shorter. -/
theorem addGo_safe (hC : LimbCalls call) {m : MemoryState} (hinv : HeapInv m) (hnla : NLA m)
    {a b : Nat} {as bs : List Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hva : View m a as)
    (hvb : View m b bs) (hab : a % 2 = 0 ∨ b % 2 = 0) (hl : bs.length ≤ as.length) {regs : Regs}
    (r1 : regs "a" = some (argPtr a)) (r2 : regs "b" = some (argPtr b))
    (r3 : regs "an" = some (argWord as.length)) (r4 : regs "bn" = some (argWord bs.length)) :
    Safe T call Mpn.addFn.blocks (fun r => RetNum m (lval as + lval bs) (r.2.popFrame m.depth, #[r.1]))
      addGo.ops.toList addGo.term regs (enter m) := by
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hsz := hva.size
  refine Safe.step ?_
  simp only [addGo, addPre, List.cons_append, List.nil_append]
  run_ops [r3]
  refine okOrFail_call [argWord (8 * (as.length + 1))] (by run_ops []) (by
    rw [hC.alloc]
    exact alloc_rule (RtAlloc.refl hinv') hnla.depth_succ (n := 8 * (as.length + 1)) (by omega)) ?_
  rintro m1 rs ⟨hr1, hn1, -, rp, rfl, -, hrp, hrlt, hh1, -, hfr⟩
  refine ⟨_, rfl, ?_⟩
  refine operands_rule hC.limbs hinv' hr1 hn1 (by omega) hh1 hfr ha hb
    (hva.mono (extends_depth m _)) (hvb.mono (extends_depth m _)) hab (by run_ops [r1])
    (by run_ops [r2]) (by run_ops []) (by decide) (by decide) ?_
  intro m2 p q hr2 hn2 hh2 hsa hsb
  refine lin_rule (K := kAdd) hC.add hC.incr
    (fun as bs h1 h2 h3 => ⟨(kAdd_spec h1 h2 h3).1, (kAdd_spec h1 h2 h3).2.2.1⟩)
    hinv' hr2 hn2 hh2 hfr (by omega) hl hsa hsb (by run_ops []) (by run_ops []) (by run_ops [])
    (by run_ops [r3]) (by run_ops [r4]) (by run_ops []) ?_
  intro m3 regs3 ws hws hr3 hn3 hh3 hwl hw3 hcz hreg
  have q1 : regs3 "rp" = some (argPtr rp) := (hreg "rp" (by simp)).trans (by run_ops [])
  have q2 : regs3 "an" = some (argWord as.length) := (hreg "an" (by simp)).trans (by run_ops [r3])
  have q3 : regs3 "k" = some (argWord (as.length + 1)) := (hreg "k" (by simp)).trans (by run_ops [])
  have q4 : regs3 "c8" = some (argWord 8) := (hreg "c8" (by simp)).trans (by run_ops [])
  have hlt : (as.take bs.length).length = bs.length := by rw [List.length_take]; omega
  have hcy := (kAdd_spec (hva.limbs.take bs.length) hvb.limbs hlt).2.2.1
  rw [scan_incr] at hcz hws
  have hin := incr_spec (hva.limbs.drop bs.length) hcy
  generalize hhi : incr (as.drop bs.length) (kAdd (as.take bs.length) bs).2 = hi at hcz hws hin
  -- the top word
  have hroom : LiveHolds m3 rp (8 * (as.length + 1)) := LiveHolds.of_heapHolds hh3
  have hF : Filled m3 m3 rp (as.length + 1) ws :=
    ⟨hroom, by omega, Writes.refl _ _ _, hw3.2.1, hw3.2.2⟩
  obtain ⟨m4, hst, hF4⟩ := hF.snoc hr3.heap (by omega) (w := hi.2) (by omega)
  rw [hwl] at hst
  simp only [argWord] at hst
  have hw4 := hF4.writes
  have hlen4 : (ws ++ [hi.2]).length = as.length + 1 := by simp [hwl]
  rw [hlen4] at hw4
  have hr4 := hr3.writes hw4 hfr hinv'
  simp only [addPost]
  run_ops [q1, q2, q4, hcz, hst]
  refine okOrFail_call [argPtr rp, argWord (ws ++ [hi.2]).length] (by rw [hlen4]; run_ops [q1, q3])
    (hC.nat m4 rp (ws ++ [hi.2]) hr4.heap (hw4.nla hn3)
      ⟨by rw [hlen4]; exact hw4.heapHolds hh3, hF4.limbs, hF4.bytes⟩ hrp) ?_
  rintro m5 rs ⟨hr5, p5, hp5, rfl, hN5⟩
  refine ⟨_, rfl, ?_⟩
  rw [execOps_nil]
  have hval : lval (ws ++ [hi.2]) = lval as + lval bs := by
    rw [← (addLong_spec hva.limbs hvb.limbs hl).2]
    simp only [addLong]
    rw [lval_norm, hhi, hws, List.append_assoc]
  rw [hval] at hN5
  exact .ok ⟨argPtr p5, by run_ops [], ret_num hnla hr4 hr5 hp5 hN5
    (by rw [hlen4]; exact hw4.heapHolds hh3) (by rw [hlen4]; exact hfr)⟩

/-- **`lean_nat_big_add`** meets its field on the memories with `NLA`, for `limbRep`. -/
theorem addFn_spec (hC : LimbCalls call) (F : Nat) :
    GoodFn2 (runFuncCFG T call F Mpn.addFn) Big2 (· + ·) := by
  refine goodFn2_of_views fun m x y as bs hinv hnla hx hy hva hvb hxy => ?_
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hbs := hvb.size
  have has := hva.size
  refine Safe.func (b := addEntry) (rest := [hopBlock "swap" "go" swapArgs,
    hopBlock "keep" "go" keepArgs, addGo]) rfl rfl (P := RetNum m (lval as + lval bs)) ?_ F
  have b1 : blockOf Mpn.addFn.blocks "go" = some addGo := rfl
  refine Safe.step ?_
  simp only [addEntry]
  refine okOrFail_call [argPtr x] (by run_ops [])
    (hC.len _ x as hinv' hnla.depth_succ hx (hva.mono (extends_depth m _))) ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  refine okOrFail_call [argPtr y] (by run_ops [])
    (hC.len _ y bs hinv' hnla.depth_succ hy (hvb.mono (extends_depth m _))) ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  run_ops [word_ult (show as.length < 2 ^ 64 by omega) (show bs.length < 2 ^ 64 by omega)]
  refine .ok ⟨as.length < bs.length, inferInstance, by run_ops [argBit], fun h => ?_, fun h => ?_⟩
  · refine Enters.hop (t := "go") (args := swapArgs) rfl ?_
    simp only [Enters, b1, swapArgs]
    run_ops [addGo, bindInto, Option.map_some]
    rw [Nat.add_comm]
    exact addGo_safe hC hinv hnla hy hx hvb hva hxy.symm (by omega) (by run_ops [])
      (by run_ops []) (by run_ops []) (by run_ops [])
  · refine Enters.hop (t := "go") (args := keepArgs) rfl ?_
    simp only [Enters, b1, keepArgs]
    run_ops [addGo, bindInto, Option.map_some]
    exact addGo_safe hC hinv hnla hx hy hva hvb hxy (by omega) (by run_ops [])
      (by run_ops []) (by run_ops []) (by run_ops [])

/-- **`lean_nat_big_sub`** meets its field on the memories with `NLA`, for `limbRep`. -/
theorem subFn_spec (hC : LimbCalls call) (F : Nat) :
    GoodFn2 (runFuncCFG T call F Mpn.subFn) Big2 (· - ·) := by
  refine goodFn2_of_views fun m a b as bs hinv hnla ha hb hva hvb hab => ?_
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hbs := hvb.size
  have has := hva.size
  have hap := hva.length_pos
  refine Safe.func (b := subEntry) (rest := [subGo, subFin, natZero]) rfl rfl
    (P := RetNum m (lval as - lval bs)) ?_ F
  have b1 : blockOf Mpn.subFn.blocks "go" = some subGo := rfl
  have b2 : blockOf Mpn.subFn.blocks "fin" = some subFin := rfl
  have b3 : blockOf Mpn.subFn.blocks "zero" = some natZero := rfl
  -- the result 0
  have hzero : ∀ regs m', RtAlloc (enter m) m' → lval as - lval bs = 0 →
      Enters T call Mpn.subFn.blocks (fun r => RetNum m (lval as - lval bs)
        (r.2.popFrame m.depth, #[r.1])) regs m' "zero" [] := fun regs m' hr h => by
    simp only [Enters, b3, natZero]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops []
    refine .ok ⟨argPtr (boxWord 0), by run_ops [boxWord], ?_⟩
    exact ret_box hnla hr (by decide) h
  refine Safe.step ?_
  simp only [subEntry]
  refine okOrFail_call [argPtr a] (by run_ops [])
    (hC.len _ a as hinv' hnla.depth_succ ha (hva.mono (extends_depth m _))) ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  refine okOrFail_call [argPtr b] (by run_ops [])
    (hC.len _ b bs hinv' hnla.depth_succ hb (hvb.mono (extends_depth m _))) ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  run_ops [word_ult (show as.length < 2 ^ 64 by omega) (show bs.length < 2 ^ 64 by omega)]
  refine .ok ⟨as.length < bs.length, inferInstance, by run_ops [argBit], fun h => ?_, fun h => ?_⟩
  · refine hzero _ _ (RtAlloc.refl hinv') ?_
    rcases hvb with ⟨n, -, -, rfl⟩ | ⟨d, -, hN, -⟩
    · have h : as.length < 1 := h
      omega
    · have := lval_lt_of_length_lt hva.limbs hN h; omega
  have hl : bs.length ≤ as.length := by omega
  simp only [Enters, b1]
  run_ops [bindInto, subGo]
  refine Safe.step ?_
  simp only [subPre, List.cons_append, List.nil_append]
  run_ops []
  refine okOrFail_call [argWord (8 * as.length)] (by run_ops []) (by
    rw [hC.alloc]
    exact alloc_rule (RtAlloc.refl hinv') hnla.depth_succ (n := 8 * as.length) (by omega)) ?_
  rintro m1 rs ⟨hr1, hn1, -, rp, rfl, -, hrp, hrlt, hh1, -, hfr⟩
  refine ⟨_, rfl, ?_⟩
  refine operands_rule hC.limbs hinv' hr1 hn1 (by omega) hh1 hfr ha hb
    (hva.mono (extends_depth m _)) (hvb.mono (extends_depth m _)) hab (by run_ops [])
    (by run_ops []) (by run_ops []) (by decide) (by decide) ?_
  intro m2 p q hr2 hn2 hh2 hsa hsb
  refine lin_rule (K := kSub) hC.sub hC.decr
    (fun as bs h1 h2 h3 => ⟨(kSub_spec h1 h2 h3).1, by
      rw [(kSub_spec h1 h2 h3).2.2.1]; split <;> omega⟩)
    hinv' hr2 hn2 hh2 hfr (Nat.le_refl _) hl hsa hsb (by run_ops []) (by run_ops []) (by run_ops [])
    (by run_ops []) (by run_ops []) (by run_ops []) ?_
  intro m3 regs3 ws hws hr3 hn3 hh3 hwl hw3 hcz hreg
  have q1 : regs3 "rp" = some (argPtr rp) := (hreg "rp" (by simp)).trans (by run_ops [])
  have q2 : regs3 "an" = some (argWord as.length) := (hreg "an" (by simp)).trans (by run_ops [])
  have hsub := subLong_spec hva.limbs hvb.limbs hl
  dsimp only at hsub
  rw [scan_decr] at hcz hws
  rw [← hws] at hsub
  have hbo : (decr (as.drop bs.length) (kSub (as.take bs.length) bs).2).2 < 2 ^ 64 := by
    have : ∀ (xs : List Nat) (c : Nat), c ≤ 1 → (decr xs c).2 ≤ 1 := by
      intro xs
      induction xs with
      | nil => exact fun c h => h
      | cons x xs ih => exact fun c _ => ih _ (by split <;> omega)
    have h1 : (kSub (as.take bs.length) bs).2 ≤ 1 := by simp only [kSub]; split <;> omega
    have := this (as.drop bs.length) _ h1
    omega
  generalize (decr (as.drop bs.length) (kSub (as.take bs.length) bs).2).2 = bo at hcz hsub hbo
  simp only [subPost]
  run_ops [hcz, word_eq hbo (show 0 < 2 ^ 64 by decide)]
  refine .ok ⟨bo = 0, inferInstance, by run_ops [argBit], fun h => ?_, fun h => ?_⟩
  · simp only [Enters, b2]
    run_ops [bindInto, subFin]
    refine Safe.step ?_
    refine okOrFail_call [argPtr rp, argWord ws.length] (by rw [hwl]; run_ops [q1, q2])
      (hC.nat m3 rp ws hr3.heap hn3 ⟨by rw [hwl]; exact hh3, hw3.2⟩ hrp) ?_
    rintro m5 rs ⟨hr5, p5, hp5, rfl, hN5⟩
    refine ⟨_, rfl, ?_⟩
    rw [execOps_nil]
    rw [hsub.1 h] at hN5
    exact .ok ⟨argPtr p5, by run_ops [], ret_num hnla hr3 hr5 hp5 hN5
      (by rw [hwl]; exact hh3) (by rw [hwl]; exact hfr)⟩
  · exact hzero _ _ hr3 (hsub.2 h)

end PureVeir.Proof.RcBig.MpnG
