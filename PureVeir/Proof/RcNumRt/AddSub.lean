module

public import PureVeir.Proof.RcNumRt.Nat
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Addition and subtraction with counts

The proofs of `RcBig/MpnG/AddSub.lean` over `Own`. The array of the function is its only live object; it goes to
`pg_limbs_nat`, or it is freed when the difference is negative.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Cnt

open PureVeir.Proof.RcBig (Grow)
open PureVeir.Proof.RcMain.Free (CntObj cntRep)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- What the functions on numbers use of the functions below them. -/
structure CallsC (call : CallOracle) : Prop where
  alloc : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m
  free : ∀ a m, call (sym "pg_free") a m = pgFreeModel a m
  add : LinRun kAdd (call (sym addName))
  sub : LinRun kSub (call (sym subName))
  len : LenSpecC (call (sym "pg_nat_len"))
  limbs : LimbsSpecC (call (sym "pg_nat_limbs"))
  nat : NatSpecC (call (sym "pg_limbs_nat"))
  incr : ScanSpec incrStep (· ≤ 1) (call (sym "pg_limbs_incr"))
  decr : ScanSpec decrStep (· ≤ 1) (call (sym "pg_limbs_decr"))

/-- A function of two numbers whose result is a new number, under `P`. -/
def FnC2 (f : Ext) (P : Nat → Nat → Prop) (op : Nat → Nat → Nat) : Prop :=
  ∀ (m : MemoryState) (x y a b : Nat), HeapInv m → NLA m → x < 2 ^ 64 → y < 2 ^ 64 →
    NatObj cntRep m x a → NatObj cntRep m y b → P a b →
    OkOrFail (f #[argPtr x, argPtr y] m) (RetN m (op a b))

abbrev Big2 (a b : Nat) : Prop := 2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b

theorem fnC2_of_views {f : Ext} {op : Nat → Nat → Nat}
    (h : ∀ (m : MemoryState) (x y : Nat) (as bs : List Nat), HeapInv m → NLA m → x < 2 ^ 64 →
      y < 2 ^ 64 → ViewC m x as → ViewC m y bs → (x % 2 = 0 ∨ y % 2 = 0) →
      OkOrFail (f #[argPtr x, argPtr y] m) (RetN m (op (lval as) (lval bs)))) : FnC2 f Big2 op := by
  intro m x y a b hinv hnla hx hy ha hb hab
  have ex := natObj_parity ha
  have ey := natObj_parity hb
  obtain ⟨as, va, rfl⟩ := natObj_viewC ha
  obtain ⟨bs, vb, rfl⟩ := natObj_viewC hb
  exact h m _ _ as bs hinv hnla hx hy va vb (by omega)

/-- The block `zero`. -/
theorem zero_entersC {bs : List MBlock} (hb : blockOf bs "zero" = some natZero) {m m1 : MemoryState}
    (hnla : NLA m) (hr : Own (enter m) m1 []) {n : Nat} (h0 : n = 0) {regs : Regs} :
    Enters T call bs (fun r => RetN m n (r.2.popFrame m.depth, #[r.1])) regs m1 "zero" [] := by
  simp only [Enters, hb, natZero]
  run_ops [bindInto]
  refine Safe.step ?_
  run_ops []
  exact .ok ⟨argPtr (boxWord 0), by run_ops [boxWord],
    (retN_box (m₀ := enter m) (m := m1) hr (by decide) h0).ret hnla⟩

theorem lin_ruleC {K : List Nat → List Nat → List Nat × Nat} {g : Nat → Nat → Nat × Nat}
    {P : Nat → Prop} {kn ln : String} (hK : LinRun K (call (sym kn)))
    (hL : ScanSpec g P (call (sym ln)))
    (hKs : ∀ as bs, Limbs as → Limbs bs → as.length = bs.length →
      (K as bs).1.length = as.length ∧ P (K as bs).2)
    {m₀ m : MemoryState} {L : List Nat} (hinv : HeapInv m₀) (hr : Own m₀ m L) (hn : NLA m)
    {rp N ap bp : Nat} {as bs : List Nat} (hh : HeapHolds m rp N) (hfr : Fresh m₀ rp N)
    (hN : 8 * as.length ≤ N) (hl : bs.length ≤ as.length) (hsa : Source m rp N ap as)
    (hsb : Source m rp N bp bs) {os : List MOp} {regs : Regs} {R : Regs × MemoryState → Prop}
    (r1 : regs "rp" = some (argPtr rp)) (r2 : regs "ap" = some (argPtr ap))
    (r3 : regs "bp" = some (argPtr bp)) (r4 : regs "an" = some (argWord as.length))
    (r5 : regs "bn" = some (argWord bs.length)) (r6 : regs "c8" = some (argWord 8))
    (h : ∀ m' regs' ws, ws = (K (as.take bs.length) bs).1 ++
        (scan g (as.drop bs.length) (K (as.take bs.length) bs).2).1 →
      Own m₀ m' L → NLA m' → m'.objects = m.objects → ws.length = as.length → WordsAt m' rp ws →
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
  refine h m2 _ _ rfl (hr1.writes w2' (hfr.sub (by omega) (by omega)) hinv) (w2'.nla hn1)
    (w2'.objects.trans w1.objects) hlen
    ⟨LiveHolds.of_heapHolds (hh2.sub (Nat.le_refl _) (by omega)), b2, b1⟩ (by run_ops []) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ht
  simp only [regs_set_apply, t1, t2, t3, t4, t5, t6, ite_false]

/-- The block `go`, for operands of which the first is not shorter. -/
theorem addGo_safeC (hC : CallsC call) {m : MemoryState} (hinv : HeapInv m) (hnla : NLA m)
    {a b : Nat} {as bs : List Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hva : ViewC m a as)
    (hvb : ViewC m b bs) (hab : a % 2 = 0 ∨ b % 2 = 0) (hl : bs.length ≤ as.length) {regs : Regs}
    (r1 : regs "a" = some (argPtr a)) (r2 : regs "b" = some (argPtr b))
    (r3 : regs "an" = some (argWord as.length)) (r4 : regs "bn" = some (argWord bs.length)) :
    Safe T call Mpn.addFn.blocks (fun r => RetN m (lval as + lval bs) (r.2.popFrame m.depth, #[r.1]))
      addGo.ops.toList addGo.term regs (enter m) := by
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hsz := hva.size
  refine Safe.step ?_
  simp only [addGo, addPre, List.cons_append, List.nil_append]
  run_ops [r3]
  refine okOrFail_call [argWord (8 * (as.length + 1))] (by run_ops []) (by
    rw [hC.alloc]
    exact alloc_ruleC (Own.refl hinv') hnla.depth_succ (n := 8 * (as.length + 1)) (by omega)) ?_
  rintro m1 rs ⟨hr1, hn1, -, rp, rfl, -, hrp, hrlt, ho1, -, hfr⟩
  refine ⟨_, rfl, ?_⟩
  refine operands_ruleC hC.limbs hinv' hr1 hn1 (by omega) (objAt_holds ho1) hfr ha hb
    (hva.mono (extends_depth m _)) (hvb.mono (extends_depth m _)) hab (by run_ops [r1])
    (by run_ops [r2]) (by run_ops []) (by decide) (by decide) ?_
  intro m2 p q hr2 hn2 hh2 e2 hsa hsb
  refine lin_ruleC (K := kAdd) hC.add hC.incr
    (fun as bs h1 h2 h3 => ⟨(kAdd_spec h1 h2 h3).1, (kAdd_spec h1 h2 h3).2.2.1⟩)
    hinv' hr2 hn2 hh2 hfr (by omega) hl hsa hsb (by run_ops []) (by run_ops []) (by run_ops [])
    (by run_ops [r3]) (by run_ops [r4]) (by run_ops []) ?_
  intro m3 regs3 ws hws hr3 hn3 e3 hwl hw3 hcz hreg
  have ho3 := objAt_congr ho1 (e3.trans e2)
  have hh3 := objAt_holds ho3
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
  refine nat_retC hC.nat hinv hnla hr4 (hw4.nla hn3) (j := m.objects.size) (Nat.le_refl _)
    (objAt_congr ho3 hw4.objects) (by omega) (Nat.le_refl _) hF4.limbs hF4.bytes hlen4 hrp ?_ (by simp)
    (fun _ h => h) (by run_ops [q1]) (by run_ops [q3])
  rw [← (addLong_spec hva.limbs hvb.limbs hl).2]
  simp only [addLong]
  rw [lval_norm, hhi, hws, List.append_assoc]

/-- **`lean_nat_big_add`**: the sum, as a box or a new number of count 1. -/
theorem addFn_specC (hC : CallsC call) (F : Nat) :
    FnC2 (runFuncCFG T call F Mpn.addFn) Big2 (· + ·) := by
  refine fnC2_of_views fun m x y as bs hinv hnla hx hy hva hvb hxy => ?_
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hbs := hvb.size
  have has := hva.size
  refine Safe.func (b := addEntry) (rest := [hopBlock "swap" "go" swapArgs,
    hopBlock "keep" "go" keepArgs, addGo]) rfl rfl (P := RetN m (lval as + lval bs)) ?_ F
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
    exact addGo_safeC hC hinv hnla hy hx hvb hva hxy.symm (by omega) (by run_ops [])
      (by run_ops []) (by run_ops []) (by run_ops [])
  · refine Enters.hop (t := "go") (args := keepArgs) rfl ?_
    simp only [Enters, b1, keepArgs]
    run_ops [addGo, bindInto, Option.map_some]
    exact addGo_safeC hC hinv hnla hx hy hva hvb hxy (by omega) (by run_ops [])
      (by run_ops []) (by run_ops []) (by run_ops [])

/-- **`lean_nat_big_sub`**: the difference, as a box or a new number of count 1. -/
theorem subFnC_spec (hC : CallsC call) (F : Nat) :
    FnC2 (runFuncCFG T call F subFnC) Big2 (· - ·) := by
  refine fnC2_of_views fun m a b as bs hinv hnla ha hb hva hvb hab => ?_
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hbs := hvb.size
  have has := hva.size
  have hap := hva.length_pos
  refine Safe.func (b := subEntry) (rest := [subGoC, subFin, subLost, natZero]) rfl rfl
    (P := RetN m (lval as - lval bs)) ?_ F
  have b1 : blockOf subFnC.blocks "go" = some subGoC := rfl
  have b2 : blockOf subFnC.blocks "fin" = some subFin := rfl
  have b3 : blockOf subFnC.blocks "zero" = some natZero := rfl
  have b4 : blockOf subFnC.blocks "lost" = some subLost := rfl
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
  · refine zero_entersC b3 hnla (Own.refl hinv') ?_
    rcases hvb with ⟨n, -, -, rfl⟩ | ⟨d, -, hN, -⟩
    · have h : as.length < 1 := h
      omega
    · have := lval_lt_of_length_lt hva.limbs hN h; omega
  have hl : bs.length ≤ as.length := by omega
  simp only [Enters, b1]
  run_ops [bindInto, subGoC, subGo]
  refine Safe.step ?_
  simp only [subPre, List.cons_append, List.nil_append]
  run_ops []
  refine okOrFail_call [argWord (8 * as.length)] (by run_ops []) (by
    rw [hC.alloc]
    exact alloc_ruleC (Own.refl hinv') hnla.depth_succ (n := 8 * as.length) (by omega)) ?_
  rintro m1 rs ⟨hr1, hn1, -, rp, rfl, -, hrp, hrlt, ho1, -, hfr⟩
  refine ⟨_, rfl, ?_⟩
  refine operands_ruleC hC.limbs hinv' hr1 hn1 (by omega) (objAt_holds ho1) hfr ha hb
    (hva.mono (extends_depth m _)) (hvb.mono (extends_depth m _)) hab (by run_ops [])
    (by run_ops []) (by run_ops []) (by decide) (by decide) ?_
  intro m2 p q hr2 hn2 hh2 e2 hsa hsb
  refine lin_ruleC (K := kSub) hC.sub hC.decr
    (fun as bs h1 h2 h3 => ⟨(kSub_spec h1 h2 h3).1, by
      rw [(kSub_spec h1 h2 h3).2.2.1]; split <;> omega⟩)
    hinv' hr2 hn2 hh2 hfr (Nat.le_refl _) hl hsa hsb (by run_ops []) (by run_ops []) (by run_ops [])
    (by run_ops []) (by run_ops []) (by run_ops []) ?_
  intro m3 regs3 ws hws hr3 hn3 e3 hwl hw3 hcz hreg
  have ho3 := objAt_congr ho1 (e3.trans e2)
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
    exact nat_retC hC.nat hinv hnla hr3 hn3 (j := m.objects.size) (Nat.le_refl _) ho3 (by omega)
      (Nat.le_refl _) hw3.2.1 hw3.2.2 hwl hrp (hsub.1 h) (by simp) (fun _ h => h) (by run_ops [q1])
      (by run_ops [q2])
  · simp only [Enters, b4, subLost]
    run_ops [bindInto]
    refine Safe.step ?_
    refine okOrFail_call [argPtr rp] (by run_ops [q1]) (by
      rw [hC.free]
      exact free_rule (L' := []) hr3 hn3 ho3 (Nat.le_refl _) (by omega) (by simp)) ?_
    rintro m4 rs ⟨he, hr4, -⟩
    cases he
    refine ⟨_, rfl, ?_⟩
    rw [execOps_nil]
    exact .ok (zero_entersC b3 hnla hr4 (hsub.2 h))

end PureVeir.Proof.Mpn.Cnt
