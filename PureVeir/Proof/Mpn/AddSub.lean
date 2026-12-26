module

public import PureVeir.Proof.Mpn.Operand
public import PureVeir.Proof.Mpn.Scan
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# `lean_nat_big_add` and `lean_nat_big_sub` as VeIR functions

The algorithms are `addLong` and `subGlue` of `Glue.lean`: the kernel on the common length, the
carry or borrow through the rest (`pg_limbs_incr`, `pg_limbs_decr`), normalisation
(`pg_limbs_nat`).

**The limb of a box operand** is stored in the first word of the new result array, and the kernel
is called with that source equal to the result (`BelowOrPast` allows it). So no frame object is
needed. At most one operand is a box, so the word is used once (`operands_rule`).

**Subtraction** does not compare first: when the lengths allow it, it subtracts, and a last borrow
of 1 gives the result 0. The array of that case is not used by the result.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## The two operands -/

/-- The words `ls` at `p` are a source for a result array of `N` bytes at `rp`: the same address,
    or disjoint. -/
structure Source (m : MemoryState) (rp N p : Nat) (ls : List Nat) : Prop where
  words : WordsAt m p ls
  place : (p = rp ∧ ls.length = 1) ∨ Apart rp N p (8 * ls.length)

theorem Source.below {m : MemoryState} {rp N p : Nat} {ls : List Nat} (h : Source m rp N p ls)
    {n : Nat} (hn : n ≤ ls.length) : BelowOrPast rp p n := by
  rcases h.place with ⟨rfl, -⟩ | h | h
  · exact .inl (Nat.le_refl _)
  · exact .inl (by omega)
  · exact .inr (by omega)

/-- The words from `k` on are not touched by a write of `8k` bytes at `rp`. -/
theorem Source.rest {m m' : MemoryState} {rp N p : Nat} {ls : List Nat} (h : Source m rp N p ls)
    {k : Nat} (hk : k ≤ ls.length) (hN : 8 * k ≤ N) (hw : Writes m m' rp (8 * k)) :
    WordsAt m' (p + 8 * k) (ls.drop k) := by
  refine hw.wordsAt (h.words.drop hk) ?_
  rw [List.length_drop]
  rcases h.place with ⟨rfl, -⟩ | h | h <;> omega

/-- One operand: `pg_nat_limbs(a, rp)` with a new array of `N` bytes at `rp`. -/
theorem limbs_rule {f : Ext} (hf : LimbsSpec f) {m₀ m : MemoryState} (hinv : HeapInv m₀)
    (hr : RtAlloc m₀ m) (hn : NLA m) {rp N a : Nat} {as : List Nat} (hN : 8 ≤ N)
    (hh : HeapHolds m rp N) (hfr : FreshIn m₀ rp N) (ha : a < 2 ^ 64) (hv : View m₀ a as) :
    OkOrFail (f #[argPtr a, argPtr rp] m) fun r => ∃ p, r.2 = #[argPtr p] ∧ RtAlloc m₀ r.1 ∧
      NLA r.1 ∧ HeapHolds r.1 rp N ∧ Writes m r.1 rp 8 ∧ Source r.1 rp N p as ∧
      ((a % 2 = 0 ∧ r.1 = m ∧ Apart rp N p (8 * as.length)) ∨ a % 2 = 1) := by
  have hb := LiveHolds.of_heapHolds (hh.sub (Nat.le_refl _) (by omega : rp + 8 ≤ rp + N))
  refine (hf m a rp as hr.heap hn ha (hv.mono hr.ext) hb).mono fun r hR => ?_
  rcases hR with ⟨h1, d, h2, h3⟩ | ⟨h2, h3, h4, n, h5, h6, h7⟩
  · obtain ⟨m', rs⟩ := r
    obtain rfl : m' = m := h1
    have hap : Apart rp N d (8 * as.length) := by
      rcases hv with ⟨n, -, h6, -⟩ | ⟨d', ho, -, -⟩
      · have := h3.even; simp only [h6, boxWord] at this; omega
      · obtain ⟨rfl, -⟩ := h3.unique (ho.mono hr.ext)
        obtain ⟨o, ho1, hlo, -, g1, g2, -⟩ := ho.limbs.1
        have := hfr o ho1 hlo; unfold Apart; omega
    exact ⟨d, h2, hr, hn, hh, Writes.refl _ _ _, ⟨h3.limbs.words, .inr hap⟩,
      .inl ⟨h3.even, rfl, hap⟩⟩
  · exact ⟨rp, h2, hr.writes h3 (hfr.sub (Nat.le_refl _) (by omega)) hinv, h3.nla hn,
      h3.heapHolds hh, h3, ⟨h4, .inl ⟨rfl, by rw [h7]; rfl⟩⟩, .inr (by rw [h6]; simp only [boxWord]; omega)⟩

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

/-! ## The list facts -/

/-- Subtraction with the borrow as the test: the last borrow is 1 exactly when `a < b`. -/
theorem subLong_spec {a b : List Nat} (ha : Limbs a) (hb : Limbs b) (hl : b.length ≤ a.length) :
    let lo := kSub (a.take b.length) b
    let hi := decr (a.drop b.length) lo.2
    (hi.2 = 0 → lval (lo.1 ++ hi.1) = lval a - lval b) ∧ (hi.2 ≠ 0 → lval a - lval b = 0) := by
  dsimp only
  have hlt : (a.take b.length).length = b.length := by rw [List.length_take]; omega
  obtain ⟨h1, h2, h3, h4⟩ := kSub_spec (ha.take b.length) hb hlt
  obtain ⟨h5, h7, h8⟩ := decr_spec (b := (kSub (a.take b.length) b).2) (ha.drop b.length)
    (by rw [h3]; split <;> omega)
  rw [hlt] at h1 h4
  have htd := lval_take_drop b.length hl
  have hlow := lval_lt h2
  have hH := lval_lt h5
  rw [h1] at hlow
  rw [h7] at hH
  rw [lval_append, h1]
  generalize (kSub (a.take b.length) b).2 = bw at *
  generalize lval (kSub (a.take b.length) b).1 = L at *
  generalize (decr (a.drop b.length) bw).2 = bo at *
  generalize lval (decr (a.drop b.length) bw).1 = H at *
  have e : L + 2 ^ (64 * b.length) * H + lval b =
      lval a + 2 ^ (64 * b.length) * (2 ^ (64 * (a.drop b.length).length) * bo) := by
    have := congrArg (2 ^ (64 * b.length) * ·) h8
    simp only [Nat.mul_add] at this
    omega
  constructor
  · rintro rfl
    rw [Nat.mul_zero, Nat.mul_zero] at e
    omega
  · intro h
    have h9 : 2 ^ (64 * b.length) * H + 2 ^ (64 * b.length) ≤
        2 ^ (64 * b.length) * (2 ^ (64 * (a.drop b.length).length) * bo) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (Nat.le_trans hH (Nat.le_mul_of_pos_right _ (by omega)))
    omega

/-! ## The kernel on the common length, and the carry through the rest -/

/-- The words of the result after the kernel and the loop. -/
theorem lo_hi {m₁ m₂ : MemoryState} {rp k n : Nat} {lo hi : List Nat} (hlo : WordsAt m₁ rp lo)
    (hk : lo.length = k) (hhi : WordsAt m₂ (rp + 8 * k) hi)
    (hw : Writes m₁ m₂ (rp + 8 * k) n) : WordBytes m₂ rp (lo ++ hi) ∧ Limbs (lo ++ hi) := by
  subst hk
  exact ⟨(hw.wordsAt hlo (by omega)).2.2.append hhi.2.2, limbs_append.mpr ⟨hlo.2.1, hhi.2.1⟩⟩

/-- **Kernel and loop**: the operations that call the linear kernel `kn` on the `bn` common words
    and the loop `ln` on the other words of the longer source. `K` is the kernel on lists. -/
def linOps (kn ln : String) : List MOp :=
  [.call "cy" (.i 64) kn [("rp", .ptr), ("ap", .ptr), ("bp", .ptr), ("bn", .i 64)],
    .binop "o" "mul" (.i 64) "c8" "bn", .gepDyn "r1" "rp" "o", .gepDyn "a1" "ap" "o",
    .binop "hn" "sub" (.i 64) "an" "bn",
    .call "cz" (.i 64) ln [("r1", .ptr), ("a1", .ptr), ("hn", .i 64), ("cy", .i 64)]]

/-- The specification of a linear kernel on lists: `AddModel.lin`, `SubModel.lin`. The run may fail:
    the linked code needs stack below the arrays, and `LinearPre` does not say that a memory leaves
    room for it. -/
def LinRun (K : List Nat → List Nat → List Nat × Nat) (f : Ext) : Prop :=
  ∀ m rp ap bp as bs n, LinearPre m rp ap bp as bs n →
    OkOrFail (f (args3 rp ap bp n) m) fun r => r.2 = #[argWord (K as bs).2] ∧
      Writes m r.1 rp (8 * n) ∧ WordsAt r.1 rp (K as bs).1

theorem AddModel.lin {f : Ext} (h : AddModel f) : LinRun kAdd f := fun _ _ _ _ _ _ _ hp =>
  have ⟨_, h1, h2, h3⟩ := h.run hp
  .inr ⟨_, h1, rfl, h2, h3⟩

theorem SubModel.lin {f : Ext} (h : SubModel f) : LinRun kSub f := fun _ _ _ _ _ _ _ hp =>
  have ⟨_, h1, h2, h3⟩ := h.run hp
  .inr ⟨_, h1, rfl, h2, h3⟩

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

/-! ## Addition -/

def addEntry : MBlock :=
  { label := "entry", args := [("x", .ptr), ("y", .ptr)],
    ops := #[.call "xn" (.i 64) "pg_nat_len" [("x", .ptr)],
      .call "yn" (.i 64) "pg_nat_len" [("y", .ptr)], .icmp "c" 6 (.i 64) "xn" "yn"],
    term := .condBr "c" "swap" [] "keep" [] }

def swapArgs : List MArg := [("y", .ptr), ("x", .ptr), ("yn", .i 64), ("xn", .i 64)]
def keepArgs : List MArg := [("x", .ptr), ("y", .ptr), ("xn", .i 64), ("yn", .i 64)]

/-- The array of `an + 1` words, and the limbs of the operands. -/
def addPre : List MOp :=
  [.const "c1" (.i 64) 1, .binop "k" "add" (.i 64) "an" "c1", .const "c8" (.i 64) 8,
    .binop "sz" "mul" (.i 64) "c8" "k", .call "rp" .ptr "pg_alloc" [("sz", .i 64)],
    .call "ap" .ptr "pg_nat_limbs" [("a", .ptr), ("rp", .ptr)],
    .call "bp" .ptr "pg_nat_limbs" [("b", .ptr), ("rp", .ptr)]]

/-- The last carry as the top word, and the result. -/
def addPost : List MOp :=
  [.binop "o2" "mul" (.i 64) "c8" "an", .gepDyn "r2" "rp" "o2", .store "cz" (.i 64) "r2",
    .call "res" .ptr "pg_limbs_nat" [("rp", .ptr), ("k", .i 64)]]

def addGo : MBlock :=
  { label := "go", args := [("a", .ptr), ("b", .ptr), ("an", .i 64), ("bn", .i 64)],
    ops := (addPre ++ (linOps addName "pg_limbs_incr" ++ addPost)).toArray,
    term := .ret ("res", .ptr) }

/-- `lean_nat_big_add(x, y)`. -/
def addFn : MFunc :=
  { name := "lean_nat_big_add", params := [.ptr, .ptr], ret := .ptr,
    blocks := [addEntry, hopBlock "swap" "go" swapArgs, hopBlock "keep" "go" keepArgs, addGo] }

/-- The functions of the lower level that addition and subtraction call. -/
structure LimbCalls (call : CallOracle) : Prop where
  alloc : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m
  add : LinRun kAdd (call (sym addName))
  sub : LinRun kSub (call (sym subName))
  len : LenSpec (call (sym "pg_nat_len"))
  limbs : LimbsSpec (call (sym "pg_nat_limbs"))
  nat : NatSpec (call (sym "pg_limbs_nat"))
  incr : ScanSpec incrStep (· ≤ 1) (call (sym "pg_limbs_incr"))
  decr : ScanSpec decrStep (· ≤ 1) (call (sym "pg_limbs_decr"))

/-- What a function returns: the number `n`, by the frame condition of `RtModels`. -/
def RetNum (m : MemoryState) (n : Nat) (r : MemoryState × Array RuntimeValue) : Prop :=
  RtAlloc m r.1 ∧ ∃ p, p < 2 ^ 64 ∧ r.2 = #[argPtr p] ∧ NatObj limbRep r.1 p n

/-- `NatFn2N` from a specification on views. -/
theorem natFn2_of_views {f : Ext} {op : Nat → Nat → Nat}
    (h : ∀ (m : MemoryState) (x y : Nat) (as bs : List Nat), HeapInv m → NLA m → x < 2 ^ 64 →
      y < 2 ^ 64 → View m x as → View m y bs → (x % 2 = 0 ∨ y % 2 = 0) →
      OkOrFail (f #[argPtr x, argPtr y] m) (RetNum m (op (lval as) (lval bs)))) :
    NatFn2N limbRep f op := by
  intro m p q a b hinv hnla ha hb hab
  have ex := natObj_box_iff ha
  have ey := natObj_box_iff hb
  obtain ⟨as, va, rfl⟩ := ha.view
  obtain ⟨bs, vb, rfl⟩ := hb.view
  have := h m _ _ as bs hinv hnla (UInt64.toNat_lt p.address) (UInt64.toNat_lt q.address) va vb
    (by omega)
  simp only [argPtr, ptrAt_self] at this
  refine this.mono fun r ⟨h1, p', h2, h3, h4⟩ => ⟨h1, ptrAt p', h3, ?_⟩
  rw [ptrAt_address h2]; exact h4

/-- The return of the number that `pg_limbs_nat` gives. -/
theorem ret_num {m m1 m2 : MemoryState} (hnla : NLA m) (h1 : RtAlloc (enter m) m1)
    (h2 : RtAlloc m1 m2) {p n : Nat} (hp : p < 2 ^ 64) (h : NatObj limbRep m2 p n) :
    RetNum m n (m2.popFrame m.depth, #[argPtr p]) :=
  ⟨rtAlloc_return hnla (h1.trans h2), p, hp, rfl, h.mono (extends_popFrame _ _)⟩

/-- The block `go`, for operands of which the first is not shorter. -/
theorem addGo_safe (hC : LimbCalls call) {m : MemoryState} (hinv : HeapInv m) (hnla : NLA m)
    {a b : Nat} {as bs : List Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hva : View m a as)
    (hvb : View m b bs) (hab : a % 2 = 0 ∨ b % 2 = 0) (hl : bs.length ≤ as.length) {regs : Regs}
    (r1 : regs "a" = some (argPtr a)) (r2 : regs "b" = some (argPtr b))
    (r3 : regs "an" = some (argWord as.length)) (r4 : regs "bn" = some (argWord bs.length)) :
    Safe T call addFn.blocks (fun r => RetNum m (lval as + lval bs) (r.2.popFrame m.depth, #[r.1]))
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
  exact .ok ⟨argPtr p5, by run_ops [], ret_num hnla hr4 hr5 hp5 hN5⟩

/-- **`lean_nat_big_add`** meets its field on the memories with `NLA`, for `limbRep`. -/
theorem addFn_spec (hC : LimbCalls call) (F : Nat) :
    NatFn2N limbRep (runFuncCFG T call F addFn) (· + ·) := by
  refine natFn2_of_views fun m x y as bs hinv hnla hx hy hva hvb hxy => ?_
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hbs := hvb.size
  have has := hva.size
  refine Safe.func (b := addEntry) (rest := [hopBlock "swap" "go" swapArgs,
    hopBlock "keep" "go" keepArgs, addGo]) rfl rfl (P := RetNum m (lval as + lval bs)) ?_ F
  have b1 : blockOf addFn.blocks "go" = some addGo := rfl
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

/-! ## Subtraction -/

def subEntry : MBlock :=
  { label := "entry", args := [("a", .ptr), ("b", .ptr)],
    ops := #[.call "an" (.i 64) "pg_nat_len" [("a", .ptr)],
      .call "bn" (.i 64) "pg_nat_len" [("b", .ptr)], .icmp "c" 6 (.i 64) "an" "bn"],
    term := .condBr "c" "zero" [] "go" [] }

/-- The array of `an` words, and the limbs of the operands. -/
def subPre : List MOp :=
  [.const "c8" (.i 64) 8, .binop "sz" "mul" (.i 64) "c8" "an",
    .call "rp" .ptr "pg_alloc" [("sz", .i 64)],
    .call "ap" .ptr "pg_nat_limbs" [("a", .ptr), ("rp", .ptr)],
    .call "bp" .ptr "pg_nat_limbs" [("b", .ptr), ("rp", .ptr)]]

def subPost : List MOp := [.const "z" (.i 64) 0, .icmp "e" 0 (.i 64) "cz" "z"]

def subGo : MBlock :=
  { label := "go", args := [], ops := (subPre ++ (linOps subName "pg_limbs_decr" ++ subPost)).toArray,
    term := .condBr "e" "fin" [] "zero" [] }
def subFin : MBlock :=
  { label := "fin", args := [],
    ops := #[.call "res" .ptr "pg_limbs_nat" [("rp", .ptr), ("an", .i 64)]],
    term := .ret ("res", .ptr) }

/-- `lean_nat_big_sub(a, b)`: truncated subtraction. -/
def subFn : MFunc :=
  { name := "lean_nat_big_sub", params := [.ptr, .ptr], ret := .ptr,
    blocks := [subEntry, subGo, subFin, natZero] }

/-- **`lean_nat_big_sub`** meets its field on the memories with `NLA`, for `limbRep`. -/
theorem subFn_spec (hC : LimbCalls call) (F : Nat) :
    NatFn2N limbRep (runFuncCFG T call F subFn) (· - ·) := by
  refine natFn2_of_views fun m a b as bs hinv hnla ha hb hva hvb hab => ?_
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hbs := hvb.size
  have has := hva.size
  have hap := hva.length_pos
  refine Safe.func (b := subEntry) (rest := [subGo, subFin, natZero]) rfl rfl
    (P := RetNum m (lval as - lval bs)) ?_ F
  have b1 : blockOf subFn.blocks "go" = some subGo := rfl
  have b2 : blockOf subFn.blocks "fin" = some subFin := rfl
  have b3 : blockOf subFn.blocks "zero" = some natZero := rfl
  -- the result 0
  have hzero : ∀ regs m', RtAlloc (enter m) m' → lval as - lval bs = 0 →
      Enters T call subFn.blocks (fun r => RetNum m (lval as - lval bs)
        (r.2.popFrame m.depth, #[r.1])) regs m' "zero" [] := fun regs m' hr h => by
    simp only [Enters, b3, natZero]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops []
    refine .ok ⟨argPtr (boxWord 0), by run_ops [boxWord], ?_⟩
    exact ret_num hnla hr (RtAlloc.refl hr.heap) (by decide) (.inl ⟨by omega, by rw [h]⟩)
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
    exact .ok ⟨argPtr p5, by run_ops [], ret_num hnla hr3 hr5 hp5 hN5⟩
  · exact hzero _ _ hr3 (hsub.2 h)

end PureVeir.Proof.Mpn
