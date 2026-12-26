module

public import PureVeir.Proof.Mpn.DivWord
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The digit loop of the division

* `digitFn`, `pg_div_digit(up, vp, n, tp)`: one digit, `divStep` of `Div.lean`, on the window
  `up[0..n+1]` in place. `tp` is a scratch array of `n + 3` words: the estimate, then the product of
  the divisor by the estimate, set to zero before the kernel. The estimate is `2^64 - 1` when the top
  limb of the window is not below that of the divisor, so the call of `pg_div2` never overflows. The
  divisor has a zero limb above its `n` limbs, for the add-back on `n + 1` words.
* `divLoopFn`, `pg_div_loop(up, k, vp, n, qp, tp)`: `divLoop`: the window moves down one limb for each
  of the `k` digits. The remainder is left in `up[0..n]`.

Both compute the list functions of `Div.lean` for every divisor with a nonzero top limb. That the
number of add-backs is at most two is `qhat_le`; the functions do not depend on it.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Two writes in a row -/

/-- A write into `[a, a + la)`, then one into `[b, b + lb)`. -/
def Writes2 (m m' : MemoryState) (a la b lb : Nat) : Prop :=
  ∃ m1, Writes m m1 a la ∧ Writes m1 m' b lb

theorem Writes2.objects {m m' : MemoryState} {a la b lb : Nat} (h : Writes2 m m' a la b lb) :
    m'.objects = m.objects := by
  obtain ⟨m1, h1, h2⟩ := h; exact h2.objects.trans h1.objects

theorem Writes2.live {m m' : MemoryState} {a la b lb c n : Nat} (h : Writes2 m m' a la b lb)
    (hl : LiveHolds m c n) : LiveHolds m' c n := hl.congr h.objects

theorem Writes2.heapInv {m m' : MemoryState} {a la b lb : Nat} (h : Writes2 m m' a la b lb)
    (hi : HeapInv m) : HeapInv m' := by
  obtain ⟨m1, h1, h2⟩ := h; exact h2.heapInv (h1.heapInv hi)

theorem Writes2.nla {m m' : MemoryState} {a la b lb : Nat} (h : Writes2 m m' a la b lb)
    (hn : NLA m) : NLA m' := by
  obtain ⟨m1, h1, h2⟩ := h; exact h2.nla (h1.nla hn)

/-- Words outside both ranges. -/
theorem Writes2.wordsAt {m m' : MemoryState} {a la b lb c : Nat} {ls : List Nat}
    (h : Writes2 m m' a la b lb) (hw : WordsAt m c ls)
    (h1 : c + 8 * ls.length ≤ a ∨ a + la ≤ c) (h2 : c + 8 * ls.length ≤ b ∨ b + lb ≤ c) :
    WordsAt m' c ls := by
  obtain ⟨m1, w1, w2⟩ := h; exact w2.wordsAt (w1.wordsAt hw h1) h2

/-- One range that contains both. -/
theorem Writes2.cover {m m' : MemoryState} {a la b lb c n : Nat} (h : Writes2 m m' a la b lb)
    (h1 : c ≤ a ∧ a + la ≤ c + n) (h2 : c ≤ b ∧ b + lb ≤ c + n) : Writes m m' c n := by
  obtain ⟨m1, w1, w2⟩ := h
  exact (w1.widen h1.1 h1.2).trans (w2.widen h2.1 h2.2)

theorem Writes2.snoc {m m1 m2 : MemoryState} {a la b lb : Nat} (h : Writes2 m m1 a la b lb)
    (h2 : Writes m1 m2 b lb) : Writes2 m m2 a la b lb := by
  obtain ⟨m0, w1, w2⟩ := h; exact ⟨m0, w1, w2.trans h2⟩

/-- The return from a function that writes two ranges. -/
theorem Writes2.return {m m' : MemoryState} {a la b lb : Nat} (hn : NLA m)
    (h : Writes2 (enter m) m' a la b lb) :
    Writes2 m (m'.popFrame m.depth) a la b lb ∧
      ∀ {c : Nat} {ls : List Nat}, WordsAt m' c ls → WordsAt (m'.popFrame m.depth) c ls := by
  obtain ⟨m1, w1, w2⟩ := h
  have hr := writes_return hn w1
  have ho : (m'.popFrame m.depth).objects = (m1.popFrame m.depth).objects := by
    simp only [MemoryState.popFrame, w2.objects]
  refine ⟨⟨_, hr, ho, w2.globals, w2.heapLimit, rfl, fun b hb hd => w2.bytes b hb hd⟩, ?_⟩
  intro c ls h
  have h2 : m'.objects = m.objects := w2.objects.trans w1.objects
  exact ⟨h.1.congr ((ho.trans hr.objects).trans h2.symm), h.2.1, h.2.2⟩

/-! ## The list facts -/

/-- The estimate, as the function computes it. -/
theorem qhat_eq {u v : List Nat} (hu : Limbs u) (hl : u.length = v.length + 1) (hn : 0 < v.length)
    (htop : 0 < lval (v.drop (v.length - 1))) :
    0 < v[v.length - 1] ∧ qhat u v =
      if u[v.length] < v[v.length - 1] then
        (u[v.length - 1] + 2 ^ 64 * u[v.length]) / v[v.length - 1]
      else 2 ^ 64 - 1 := by
  have h1 : v.drop (v.length - 1) = [v[v.length - 1]] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
  have h2 : u.drop (v.length - 1) = [u[v.length - 1], u[v.length]] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      List.drop_eq_nil_of_le (by omega)]
    simp only [Nat.sub_add_cancel hn]
  have hx := hu _ (List.getElem_mem (show v.length - 1 < u.length by omega))
  have hy := hu _ (List.getElem_mem (show v.length < u.length by omega))
  rw [h1, lval_singleton] at htop
  refine ⟨htop, ?_⟩
  unfold qhat
  rw [h1, h2, lval_singleton, lval_cons, lval_singleton]
  generalize v[v.length - 1] = t at *
  generalize u[v.length - 1] = x at *
  generalize u[v.length] = y at *
  split
  · rename_i h
    have : (x + 2 ^ 64 * y) / t < 2 ^ 64 := by
      refine Nat.div_lt_of_lt_mul ?_
      have : 2 ^ 64 * (y + 1) ≤ 2 ^ 64 * t := Nat.mul_le_mul_left _ h
      rw [Nat.mul_comm t]; omega
    exact Nat.min_eq_left (by omega)
  · rename_i h
    refine Nat.min_eq_right ?_
    rw [Nat.le_div_iff_mul_le htop]
    have : (2 ^ 64 - 1) * t ≤ (2 ^ 64 - 1) * y := Nat.mul_le_mul_left _ (by omega)
    omega

theorem qhat_lt (u v : List Nat) : qhat u v < 2 ^ 64 := by
  have : qhat u v ≤ 2 ^ 64 - 1 := Nat.min_le_right _ _
  omega

theorem addBack_facts (v : List Nat) : ∀ (q : Nat) (d : List Nat),
    (addBack v q d).2 ≤ q ∧ (addBack v q d).1.length = d.length
  | 0, d => ⟨Nat.le_refl _, rfl⟩
  | q + 1, d => by
    obtain ⟨h1, h2⟩ := addBack_facts v q (kAdd d v).1
    have h3 : (kAdd d v).1.length = d.length := by simp only [kAdd, toWords_length]
    rw [addBack]
    split
    · exact ⟨Nat.le_succ _, h3⟩
    · exact ⟨by omega, h2.trans h3⟩

theorem divStep_facts (v u : List Nat) :
    (divStep v u).2 < 2 ^ 64 ∧ (divStep v u).1.length = u.length := by
  have hq := qhat_lt u v
  have h1 : (kSub u ((kMul v [qhat u v]).take u.length)).1.length = u.length := by
    simp only [kSub, toWords_length]
  unfold divStep
  dsimp only
  split
  · exact ⟨hq, h1⟩
  · obtain ⟨h2, h3⟩ := addBack_facts (v ++ [0]) (qhat u v)
      (kSub u ((kMul v [qhat u v]).take u.length)).1
    exact ⟨by omega, h3.trans h1⟩

theorem divLoop_length {v r : List Nat} (hr : r.length = v.length) : ∀ xs : List Nat,
    (divLoop v r xs).1.length = v.length ∧ (divLoop v r xs).2.length = xs.length
  | [] => ⟨hr, rfl⟩
  | x :: xs => by
    obtain ⟨h1, h2⟩ := divLoop_length hr xs
    simp only [divLoop, List.length_take, List.length_cons, h2, (divStep_facts _ _).2, h1]
    exact ⟨by omega, trivial⟩

/-! ## `pg_div_digit` -/

def dgEntry : MBlock :=
  { label := "entry", args := [("up", .ptr), ("vp", .ptr), ("n", .i 64), ("tp", .ptr)],
    ops := #[.const "c8" (.i 64) 8, .const "o1" (.i 64) 1, .binop "n0" "sub" (.i 64) "n" "o1",
      .binop "f1" "mul" (.i 64) "c8" "n", .binop "f0" "mul" (.i 64) "c8" "n0",
      .gepDyn "a1" "up" "f1", .load "uh" (.i 64) "a1", .gepDyn "a0" "up" "f0",
      .load "ul" (.i 64) "a0", .gepDyn "a2" "vp" "f0", .load "vt" (.i 64) "a2",
      .icmp "c" 6 (.i 64) "uh" "vt"],
    term := .condBr "c" "est" [] "max" [] }
def dgEst : MBlock :=
  { label := "est", args := [],
    ops := #[.call "q1" (.i 64) "pg_div2" [("uh", .i 64), ("ul", .i 64), ("vt", .i 64)]],
    term := .br "go" [("q1", .i 64)] }
def dgMax : MBlock :=
  { label := "max", args := [], ops := #[.const "qm" (.i 64) ((2 ^ 64 - 1 : Nat) : Int)],
    term := .br "go" [("qm", .i 64)] }
def dgGo : MBlock :=
  { label := "go", args := [("q", .i 64)],
    ops := #[.store "q" (.i 64) "tp", .gepDyn "pp" "tp" "c8", .binop "n1" "add" (.i 64) "n" "o1",
      .binop "n2" "add" (.i 64) "n1" "o1",
      .call "zz" (.i 64) "pg_limbs_zero" [("pp", .ptr), ("n2", .i 64)],
      .call "kv" (.i 64) mulName
        [("pp", .ptr), ("vp", .ptr), ("tp", .ptr), ("n", .i 64), ("o1", .i 64)],
      .call "bw" (.i 64) subName [("up", .ptr), ("up", .ptr), ("pp", .ptr), ("n1", .i 64)],
      .const "z" (.i 64) 0, .icmp "e" 0 (.i 64) "bw" "z"],
    term := .condBr "e" "fin" [] "fix" [] }
def dgFin : MBlock := { label := "fin", args := [], ops := #[], term := .ret ("q", .i 64) }
def dgBack : MBlock :=
  { label := "back", args := [("k", .i 64)], ops := #[.icmp "e1" 0 (.i 64) "k" "z"],
    term := .condBr "e1" "none" [] "add" [] }
def dgNone : MBlock := { label := "none", args := [], ops := #[], term := .ret ("k", .i 64) }
def dgAdd : MBlock :=
  { label := "add", args := [],
    ops := #[.binop "k1" "sub" (.i 64) "k" "o1",
      .call "cy" (.i 64) addName [("up", .ptr), ("up", .ptr), ("vp", .ptr), ("n1", .i 64)],
      .icmp "e2" 0 (.i 64) "cy" "o1"],
    term := .condBr "e2" "some" [] "again" [] }
def dgSome : MBlock := { label := "some", args := [], ops := #[], term := .ret ("k1", .i 64) }

/-- `pg_div_digit(up, vp, n, tp)`: the window `up[0..n+1]` less the digit times the divisor; the
    digit is returned. -/
def digitFn : MFunc :=
  { name := "pg_div_digit", params := [.ptr, .ptr, .i 64, .ptr], ret := .i 64,
    blocks := [dgEntry, dgEst, dgMax, dgGo, dgFin, hopBlock "fix" "back" [("q", .i 64)], dgBack,
      dgNone, dgAdd, dgSome, hopBlock "again" "back" [("k1", .i 64)]] }

/-- The arrays of `pg_div_digit`. -/
structure DigitPre (m : MemoryState) (up vp tp : Nat) (u v : List Nat) : Prop where
  inv : HeapInv m
  nla : NLA m
  au : WordsAt m up u
  av : WordsAt m vp (v ++ [0])
  room : LiveHolds m tp (8 * (v.length + 3))
  len : u.length = v.length + 1
  ne : 0 < v.length
  top : 0 < lval (v.drop (v.length - 1))
  tu : Apart tp (8 * (v.length + 3)) up (8 * (v.length + 1))
  tv : Apart tp (8 * (v.length + 3)) vp (8 * (v.length + 1))
  uv : Apart up (8 * (v.length + 1)) vp (8 * (v.length + 1))

def DigitSpec (f : Ext) : Prop :=
  ∀ (m : MemoryState) (up vp tp : Nat) (u v : List Nat), DigitPre m up vp tp u v →
    OkOrFail (f #[argPtr up, argPtr vp, argWord v.length, argPtr tp] m) fun r =>
      r.2 = #[argWord (divStep v u).2] ∧
        Writes2 m r.1 tp (8 * (v.length + 3)) up (8 * (v.length + 1)) ∧
        WordsAt r.1 up (divStep v u).1

/-- What `pg_div_digit` calls. -/
structure DigitCalls (call : CallOracle) : Prop where
  mul : MulCalls call
  div2 : Div2Spec (call (sym "pg_div2"))

/-- The invariant of the add-back loop: `k` is the digit so far, `d` the window. -/
structure BackInv (m₀ : MemoryState) (up vp tp : Nat) (u v : List Nat) (k : Nat) (regs : Regs)
    (m : MemoryState) : Prop where
  ru : regs "up" = some (argPtr up)
  rv : regs "vp" = some (argPtr vp)
  rn : regs "n1" = some (argWord (v.length + 1))
  ro : regs "o1" = some (argWord 1)
  rz : regs "z" = some (argWord 0)
  rk : regs "k" = some (argWord k)
  lt : k < 2 ^ 64
  writes : Writes2 m₀ m tp (8 * (v.length + 3)) up (8 * (v.length + 1))
  win : ∃ d, WordsAt m up d ∧ d.length = v.length + 1 ∧ addBack (v ++ [0]) k d = divStep v u

/-- **One digit, for every number of limbs.** -/
theorem digitFn_spec {sg : IntegerType.Signedness}
    (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (hC : DigitCalls call) (F : Nat) :
    DigitSpec (runFuncCFG T call F digitFn) := by
  intro m up vp tp u v hp
  have hn0 := hp.ne
  have hlen := hp.len
  have hnla := hp.nla
  have hinv' : HeapInv (enter m) := heapInv_depth hp.inv _
  have hu : WordsAt (enter m) up u := hp.au
  have hv : WordsAt (enter m) vp (v ++ [0]) := hp.av
  have ht : LiveHolds (enter m) tp (8 * (v.length + 3)) := hp.room
  have hvl : (v ++ [0]).length = v.length + 1 := by simp
  have hn : v.length < 2 ^ 61 := by have := ht.lt; omega
  have htu := hp.tu
  have htv := hp.tv
  have huv := hp.uv
  unfold Apart at htu htv huv
  obtain ⟨ht0, hqe⟩ := qhat_eq hu.2.1 hlen hn0 hp.top
  refine Safe.func (b := dgEntry) (rest := digitFn.blocks.tail) rfl rfl
    (P := fun r => r.2 = #[argWord (divStep v u).2] ∧
        Writes2 m r.1 tp (8 * (v.length + 3)) up (8 * (v.length + 1)) ∧
        WordsAt r.1 up (divStep v u).1) ?_ F
  have b1 : blockOf digitFn.blocks "est" = some dgEst := rfl
  have b2 : blockOf digitFn.blocks "max" = some dgMax := rfl
  have b3 : blockOf digitFn.blocks "go" = some dgGo := rfl
  have b4 : blockOf digitFn.blocks "fin" = some dgFin := rfl
  have b5 : blockOf digitFn.blocks "back" = some dgBack := rfl
  have b6 : blockOf digitFn.blocks "none" = some dgNone := rfl
  have b7 : blockOf digitFn.blocks "add" = some dgAdd := rfl
  have b8 : blockOf digitFn.blocks "some" = some dgSome := rfl
  -- the return
  have hret : ∀ {m' : MemoryState} {d : List Nat} {q : Nat},
      Writes2 (enter m) m' tp (8 * (v.length + 3)) up (8 * (v.length + 1)) → WordsAt m' up d →
      (d, q) = divStep v u →
      #[argWord q] = #[argWord (divStep v u).2] ∧
        Writes2 m (m'.popFrame m.depth) tp (8 * (v.length + 3)) up (8 * (v.length + 1)) ∧
        WordsAt (m'.popFrame m.depth) up (divStep v u).1 := by
    intro m' d q hw hd he
    obtain ⟨h1, h2⟩ := hw.return hnla
    rw [← he]
    exact ⟨rfl, h1, h2 hd⟩
  -- the add-back loop
  have hloop := Safe.loop (T := T) (call := call) (bs := digitFn.blocks)
    (Q := fun r => #[r.1] = #[argWord (divStep v u).2] ∧
        Writes2 m (r.2.popFrame m.depth) tp (8 * (v.length + 3)) up (8 * (v.length + 1)) ∧
        WordsAt (r.2.popFrame m.depth) up (divStep v u).1)
    (ops := dgBack.ops.toList) (term := dgBack.term) (I := BackInv (enter m) up vp tp u v) ?_ ?_
  rotate_left
  · intro regs m' h
    obtain ⟨d, hd, -, he⟩ := h.win
    refine Safe.step ?_
    simp only [dgBack]
    run_ops [h.rk, h.rz, word_eq (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨True, inferInstance, by run_ops [argBit], fun _ => ?_, fun h => absurd trivial h⟩
    simp only [Enters, b6, dgNone]
    run_ops [bindInto]
    exact Safe.step (.ok ⟨argWord 0, by run_ops [h.rk], hret h.writes hd he⟩)
  · intro k ih regs m' h
    obtain ⟨d, hd, hdl, he⟩ := h.win
    have hk := h.lt
    refine Safe.step ?_
    simp only [dgBack]
    run_ops [h.rk, h.rz, word_eq hk (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨k + 1 = 0, inferInstance, by run_ops [argBit], fun h => absurd h (by omega),
      fun _ => ?_⟩
    simp only [Enters, b7, dgAdd]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [h.rk, h.ro, word_sub (show 1 ≤ k + 1 by omega), Nat.add_sub_cancel]
    have hv' : WordsAt m' vp (v ++ [0]) := h.writes.wordsAt hv (by rw [hvl]; omega)
      (by rw [hvl]; omega)
    refine okOrFail_call [argPtr up, argPtr up, argPtr vp, argWord (v.length + 1)]
      (by run_ops [h.ru, h.rv, h.rn]) (hC.mul.limb.add m' up up vp d (v ++ [0]) (v.length + 1)
        ⟨h.writes.heapInv hinv', hdl, hvl, hd, hv', by rw [← hdl]; exact hd.1,
          .inl (Nat.le_refl _), by unfold BelowOrPast; omega⟩) ?_
    rintro m2 rs ⟨e2, w2, d2⟩
    refine ⟨_, e2, ?_⟩
    have hc := (kAdd_spec hd.2.1 hv.2.1 (hdl.trans hvl.symm)).2.2.1
    have hw2 := h.writes.snoc w2
    run_ops [h.ro, word_eq (show (kAdd d (v ++ [0])).2 < 2 ^ 64 by omega)
      (show 1 < 2 ^ 64 by decide)]
    rw [addBack] at he
    refine .ok ⟨(kAdd d (v ++ [0])).2 = 1, inferInstance, by run_ops [argBit], fun h1 => ?_,
      fun h1 => ?_⟩
    · rw [ite_eq_left h1] at he
      simp only [Enters, b8, dgSome]
      run_ops [bindInto]
      exact Safe.step (.ok ⟨argWord k, by run_ops [], hret hw2 d2 he⟩)
    · rw [ite_eq_right h1] at he
      refine Enters.hop (t := "back") (args := [("k1", .i 64)]) rfl ?_
      simp only [Enters, b5, dgBack]
      run_ops [bindInto, Option.map_some]
      refine ih _ _ ⟨by run_ops [h.ru], by run_ops [h.rv], by run_ops [h.rn], by run_ops [h.ro],
        by run_ops [h.rz], by run_ops [], by omega, hw2, _, d2, ?_, he⟩
      simp only [kAdd, toWords_length, hdl]
  -- the block `go`: multiply and subtract
  have hgo : ∀ R : Regs, R "up" = some (argPtr up) → R "vp" = some (argPtr vp) →
      R "n" = some (argWord v.length) → R "tp" = some (argPtr tp) → R "c8" = some (argWord 8) →
      R "o1" = some (argWord 1) → R "q" = some (argWord (qhat u v)) →
      Safe T call digitFn.blocks (fun r => #[r.1] = #[argWord (divStep v u).2] ∧
        Writes2 m (r.2.popFrame m.depth) tp (8 * (v.length + 3)) up (8 * (v.length + 1)) ∧
        WordsAt (r.2.popFrame m.depth) up (divStep v u).1) dgGo.ops.toList dgGo.term R (enter m) := by
    intro R r1 r2 r3 r4 r5 r6 r7
    have hq := qhat_lt u v
    have hstep : divStep v u =
        if (kSub u ((kMul v [qhat u v]).take u.length)).2 = 0 then
          ((kSub u ((kMul v [qhat u v]).take u.length)).1, qhat u v)
        else addBack (v ++ [0]) (qhat u v) (kSub u ((kMul v [qhat u v]).take u.length)).1 := rfl
    rw [hlen] at hstep
    generalize qhat u v = q at *
    refine Safe.step ?_
    simp only [dgGo]
    obtain ⟨m1, st, w1, d1⟩ := store_limb hinv' (ht.sub (Nat.le_refl _) (by omega)) hq
    simp only [argWord] at st
    run_ops [r1, r2, r3, r4, r5, r6, r7, st]
    -- the zero words
    refine okOrFail_call [argPtr (tp + 8), argWord (v.length + 1 + 1)] (by run_ops [])
      (hC.mul.zero m1 (tp + 8) _ (w1.heapInv hinv') (w1.nla hnla.depth_succ)
        (w1.live (ht.sub (by omega) (by omega)))) ?_
    rintro m2 rs ⟨h2, w2, d2⟩
    refine ⟨_, h2, ?_⟩
    have hw2 : Writes (enter m) m2 tp (8 * (v.length + 3)) :=
      (w1.widen (Nat.le_refl _) (by omega)).trans (w2.widen (by omega) (by omega))
    -- the product
    refine okOrFail_call [argPtr (tp + 8), argPtr vp, argPtr tp, argWord v.length, argWord [q].length]
      (by run_ops [r2, r3, r4, r6, List.length_singleton])
      (hC.mul.mul m2 (tp + 8) vp tp v [q] ⟨hw2.heapInv hinv',
        (wordsAt_append (hw2.wordsAt hv (by rw [hvl]; omega))).1,
        w2.wordsAt d1 (by rw [List.length_singleton]; omega), d2,
        by unfold Apart; rw [List.length_singleton]; omega,
        by unfold Apart; rw [List.length_singleton]; omega⟩) ?_
    rintro m3 rs ⟨rv, h3, w3, d3⟩
    refine ⟨_, h3, ?_⟩
    have hw3 : Writes (enter m) m3 tp (8 * (v.length + 3)) :=
      hw2.trans (w3.widen (by omega) (by rw [List.length_singleton]; omega))
    -- the difference
    refine okOrFail_call [argPtr up, argPtr up, argPtr (tp + 8), argWord (v.length + 1)]
      (by run_ops [r1]) (hC.mul.limb.sub m3 up up (tp + 8) u ((kMul v [q]).take (v.length + 1))
        (v.length + 1) ⟨hw3.heapInv hinv', hlen, by
          rw [List.length_take]; simp only [kMul, toWords_length, List.length_singleton]; omega,
          hw3.wordsAt hu (by omega), d3.take _, by rw [← hlen]; exact hw3.live hu.1,
          .inl (Nat.le_refl _), by unfold BelowOrPast; omega⟩) ?_
    rintro m4 rs ⟨e4, w4, d4⟩
    refine ⟨_, e4, ?_⟩
    have hw4 : Writes2 (enter m) m4 tp (8 * (v.length + 3)) up (8 * (v.length + 1)) :=
      ⟨m3, hw3, w4⟩
    have hdl : (kSub u ((kMul v [q]).take (v.length + 1))).1.length = v.length + 1 := by
      simp only [kSub, toWords_length, hlen]
    have hb : (kSub u ((kMul v [q]).take (v.length + 1))).2 ≤ 1 := by
      simp only [kSub]; split <;> omega
    generalize kSub u ((kMul v [q]).take (v.length + 1)) = d at *
    run_ops [word_eq (show d.2 < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨d.2 = 0, inferInstance, by run_ops [argBit], fun h0 => ?_, fun h0 => ?_⟩
    · rw [ite_eq_left h0] at hstep
      simp only [Enters, b4, dgFin]
      run_ops [bindInto]
      exact Safe.step (.ok ⟨argWord q, by run_ops [r7], hret hw4 d4 hstep.symm⟩)
    · rw [ite_eq_right h0] at hstep
      refine Enters.hop (t := "back") (args := [("q", .i 64)]) rfl ?_
      simp only [Enters, b5, dgBack]
      run_ops [bindInto, r7, Option.map_some]
      exact hloop q _ _ ⟨by run_ops [r1], by run_ops [r2], by run_ops [], by run_ops [r6],
        by run_ops [], by run_ops [], hq, hw4, _, d4, hdl, hstep.symm⟩
  -- the estimate
  refine Safe.step ?_
  simp only [dgEntry]
  have l1 := load_limb hT hinv' hu (k := v.length) (by omega)
  have l2 := load_limb hT hinv' hu (k := v.length - 1) (by omega)
  have l3 := load_limb hT hinv' hv (k := v.length - 1) (by omega)
  rw [List.getElem_append_left (by omega)] at l3
  have g1 := hu.2.1 _ (List.getElem_mem (show v.length < u.length by omega))
  have g2 := hu.2.1 _ (List.getElem_mem (show v.length - 1 < u.length by omega))
  have g3 := (limbs_append.mp hv.2.1).1 _ (List.getElem_mem (show v.length - 1 < v.length by omega))
  simp only [argWord] at l1 l2 l3
  run_ops [word_sub (show 1 ≤ v.length by omega), l1, l2, l3, word_ult g1 g3]
  refine .ok ⟨u[v.length] < v[v.length - 1], inferInstance, by run_ops [argBit], fun h => ?_,
    fun h => ?_⟩
  · rw [ite_eq_left h] at hqe
    simp only [Enters, b1, dgEst]
    run_ops [bindInto]
    refine Safe.step ?_
    refine okOrFail_call [argWord u[v.length], argWord u[v.length - 1], argWord v[v.length - 1]]
      (by run_ops []) (hC.div2 _ _ _ _ hnla.depth_succ h g2 g3) ?_
    intro m' rs hE; cases hE
    refine ⟨_, rfl, ?_⟩
    rw [execOps_nil]
    refine .ok ?_
    simp only [Exits, Enters, b3]
    run_ops [bindInto, Option.map_some]
    exact hgo _ (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops [])
      (by run_ops []) (by rw [hqe]; run_ops [])
  · rw [ite_eq_right h] at hqe
    simp only [Enters, b2, dgMax]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops []
    refine .ok ?_
    simp only [Exits, Enters, b3]
    run_ops [bindInto, Option.map_some]
    exact hgo _ (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops [])
      (by run_ops []) (by rw [hqe]; run_ops [])

/-! ## `pg_div_loop` -/

def dlEntry : MBlock :=
  { label := "entry",
    args := [("up", .ptr), ("k", .i 64), ("vp", .ptr), ("n", .i 64), ("qp", .ptr), ("tp", .ptr)],
    ops := #[], term := .br "head" [("k", .i 64)] }
def dlHead : MBlock :=
  { label := "head", args := [("j", .i 64)],
    ops := #[.const "z" (.i 64) 0, .icmp "e" 0 (.i 64) "j" "z"],
    term := .condBr "e" "done" [] "body" [] }
def dlBody : MBlock :=
  { label := "body", args := [],
    ops := #[.const "o1" (.i 64) 1, .binop "i" "sub" (.i 64) "j" "o1", .const "c8" (.i 64) 8,
      .binop "o" "mul" (.i 64) "c8" "i", .gepDyn "w" "up" "o",
      .call "q" (.i 64) "pg_div_digit" [("w", .ptr), ("vp", .ptr), ("n", .i 64), ("tp", .ptr)],
      .gepDyn "t" "qp" "o", .store "q" (.i 64) "t"],
    term := .br "head" [("i", .i 64)] }
def dlDone : MBlock := { label := "done", args := [], ops := #[], term := .ret ("j", .i 64) }

/-- `pg_div_loop(up, k, vp, n, qp, tp)`: `k` quotient digits to `qp`, the remainder to `up[0..n]`. It
    returns 0. -/
def divLoopFn : MFunc :=
  { name := "pg_div_loop", params := [.ptr, .i 64, .ptr, .i 64, .ptr, .ptr], ret := .i 64,
    blocks := [dlEntry, dlHead, dlBody, dlDone] }

/-- The arrays of `pg_div_loop`, in the order divisor, scratch, dividend, quotient. -/
structure LoopPre (m : MemoryState) (up vp qp tp : Nat) (v r xs : List Nat) : Prop where
  inv : HeapInv m
  nla : NLA m
  au : WordsAt m up (xs ++ r)
  av : WordsAt m vp (v ++ [0])
  room : LiveHolds m tp (8 * (v.length + 3))
  aq : LiveHolds m qp (8 * xs.length)
  len : r.length = v.length
  ne : 0 < v.length
  top : 0 < lval (v.drop (v.length - 1))
  vt : vp + 8 * (v.length + 1) ≤ tp
  tu : tp + 8 * (v.length + 3) ≤ up
  uq : up + 8 * (xs.length + v.length) ≤ qp

def DivLoopSpec (f : Ext) : Prop :=
  ∀ (m : MemoryState) (up vp qp tp : Nat) (v r xs : List Nat), LoopPre m up vp qp tp v r xs →
    OkOrFail (f #[argPtr up, argWord xs.length, argPtr vp, argWord v.length, argPtr qp, argPtr tp] m)
      fun s => s.2 = #[argWord 0] ∧ Writes m s.1 tp (qp + 8 * xs.length - tp) ∧
        WordsAt s.1 up (divLoop v r xs).1 ∧ WordsAt s.1 qp (divLoop v r xs).2

/-- The invariant at the head: `j` digits are left. -/
structure LoopInv (m₀ : MemoryState) (up vp qp tp : Nat) (v r xs : List Nat) (j : Nat) (regs : Regs)
    (m : MemoryState) : Prop where
  ru : regs "up" = some (argPtr up)
  rv : regs "vp" = some (argPtr vp)
  rn : regs "n" = some (argWord v.length)
  rq : regs "qp" = some (argPtr qp)
  rt : regs "tp" = some (argPtr tp)
  rj : regs "j" = some (argWord j)
  le : j ≤ xs.length
  writes : Writes m₀ m tp (qp + 8 * xs.length - tp)
  low : WordsAt m up (xs.take j)
  rem : WordsAt m (up + 8 * j) (divLoop v r (xs.drop j)).1
  quo : WordsAt m (qp + 8 * j) (divLoop v r (xs.drop j)).2

/-- **The digit loop, for every number of limbs of the divisor and of digits.** -/
theorem divLoopFn_spec (hD : DigitSpec (call (sym "pg_div_digit"))) (F : Nat) :
    DivLoopSpec (runFuncCFG T call F divLoopFn) := by
  intro m up vp qp tp v r xs hp
  have hnla := hp.nla
  have hinv' : HeapInv (enter m) := heapInv_depth hp.inv _
  have hu : WordsAt (enter m) up (xs ++ r) := hp.au
  have hv : WordsAt (enter m) vp (v ++ [0]) := hp.av
  have ht : LiveHolds (enter m) tp (8 * (v.length + 3)) := hp.room
  have hq : LiveHolds (enter m) qp (8 * xs.length) := hp.aq
  have hvl : (v ++ [0]).length = v.length + 1 := by simp
  have hrl := hp.len
  have hvt := hp.vt
  have htu := hp.tu
  have huq := hp.uq
  have hn : xs.length < 2 ^ 61 := by have := hq.lt; omega
  have hlens := fun j => divLoop_length hrl (xs.drop j)
  have hroom : LiveHolds (enter m) up (8 * (xs.length + v.length)) := by
    have := hu.1; rwa [List.length_append, hrl] at this
  refine Safe.func (b := dlEntry) (rest := [dlHead, dlBody, dlDone]) rfl rfl
    (P := fun s => s.2 = #[argWord 0] ∧ Writes m s.1 tp (qp + 8 * xs.length - tp) ∧
        WordsAt s.1 up (divLoop v r xs).1 ∧ WordsAt s.1 qp (divLoop v r xs).2) ?_ F
  have b1 : blockOf divLoopFn.blocks "head" = some dlHead := rfl
  have b2 : blockOf divLoopFn.blocks "body" = some dlBody := rfl
  have b3 : blockOf divLoopFn.blocks "done" = some dlDone := rfl
  have hloop := Safe.loop (T := T) (call := call) (bs := divLoopFn.blocks)
    (Q := fun s => #[s.1] = #[argWord 0] ∧
        Writes m (s.2.popFrame m.depth) tp (qp + 8 * xs.length - tp) ∧
        WordsAt (s.2.popFrame m.depth) up (divLoop v r xs).1 ∧
        WordsAt (s.2.popFrame m.depth) qp (divLoop v r xs).2)
    (ops := dlHead.ops.toList) (term := dlHead.term)
    (I := LoopInv (enter m) up vp qp tp v r xs) ?_ ?_
  · refine Safe.step ?_
    simp only [dlEntry]
    run_ops []
    refine .ok ?_
    simp only [Exits, Enters, b1, dlHead]
    run_ops [Option.map_some]
    obtain ⟨u1, u2⟩ := wordsAt_append hu
    refine hloop xs.length _ _ ⟨by run_ops [], by run_ops [], by run_ops [], by run_ops [],
      by run_ops [], by run_ops [], Nat.le_refl _, Writes.refl _ _ _, ?_, ?_, ?_⟩
    · rw [List.take_length]; exact u1
    · rw [List.drop_length]; exact u2
    · rw [List.drop_length]
      exact ⟨hq.sub (by omega) (by simp [divLoop]), Limbs.nil,
        fun k hk => absurd hk (by simp [divLoop])⟩
  · intro regs m' h
    have h1 := h.rem
    have h2 := h.quo
    simp only [List.drop_zero, Nat.mul_zero, Nat.add_zero] at h1 h2
    refine Safe.step ?_
    simp only [dlHead]
    run_ops [h.rj, word_eq (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨True, inferInstance, by run_ops [argBit], fun _ => ?_, fun h => absurd trivial h⟩
    simp only [Enters, b3, dlDone]
    run_ops [bindInto]
    exact Safe.step (.ok ⟨argWord 0, by run_ops [h.rj], rfl, writes_return hnla h.writes,
      h1.popFrame hnla h.writes, h2.popFrame hnla h.writes⟩)
  · intro j ih regs m' h
    have hj : j < xs.length := h.le
    have hd : xs.drop j = xs[j] :: xs.drop (j + 1) := List.drop_eq_getElem_cons hj
    obtain ⟨l1, l2⟩ := hlens (j + 1)
    rw [List.length_drop] at l2
    have hm : HeapInv m' := h.writes.heapInv hinv'
    refine Safe.step ?_
    simp only [dlHead]
    run_ops [h.rj, word_eq (show j + 1 < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨j + 1 = 0, inferInstance, by run_ops [argBit], fun h => absurd h (by omega),
      fun _ => ?_⟩
    simp only [Enters, b2, dlBody]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [h.rj, h.ru, word_sub (show 1 ≤ j + 1 by omega), Nat.add_sub_cancel]
    -- the window
    have hstep : divLoop v r (xs.drop j) =
        ((divStep v (xs[j] :: (divLoop v r (xs.drop (j + 1))).1)).1.take v.length,
          (divStep v (xs[j] :: (divLoop v r (xs.drop (j + 1))).1)).2 ::
            (divLoop v r (xs.drop (j + 1))).2) := by rw [hd, divLoop]
    have hrem := h.rem
    have hquo := h.quo
    have hlow := h.low
    generalize divLoop v r (xs.drop (j + 1)) = p at *
    rw [List.take_succ_eq_append_getElem hj] at hlow
    obtain ⟨hlow, hx⟩ := wordsAt_append hlow
    have htl : (xs.take j).length = j := by rw [List.length_take]; omega
    rw [htl] at hx
    have hwin : WordsAt m' (up + 8 * j) (xs[j] :: p.1) :=
      wordsAt_join (xs := [xs[j]]) (by
        rw [List.length_singleton, l1]
        exact h.writes.live (hroom.sub (by omega) (by omega))) hx (by
        rw [List.length_singleton, show up + 8 * j + 8 * 1 = up + 8 * (j + 1) by omega]; exact hrem)
    have hv' : WordsAt m' vp (v ++ [0]) := h.writes.wordsAt hv (by rw [hvl]; omega)
    refine okOrFail_call [argPtr (up + 8 * j), argPtr vp, argWord v.length, argPtr tp]
      (by run_ops [h.rv, h.rn, h.rt])
      (hD m' (up + 8 * j) vp tp (xs[j] :: p.1) v ⟨hm, h.writes.nla hnla.depth_succ, hwin, hv',
        h.writes.live ht, by rw [List.length_cons, l1], hp.ne, hp.top, by unfold Apart; omega,
        by unfold Apart; omega, by unfold Apart; omega⟩) ?_
    rintro m1 rs ⟨h1, w1, d1⟩
    refine ⟨_, h1, ?_⟩
    obtain ⟨f1, f2⟩ := divStep_facts v (xs[j] :: p.1)
    generalize divStep v (xs[j] :: p.1) = s at *
    rw [List.length_cons, l1] at f2
    have hqr : LiveHolds m1 (qp + 8 * j) (8 * (xs.length - j)) :=
      w1.live (h.writes.live (hq.sub (by omega) (by omega)))
    obtain ⟨m2, st, w2, d2⟩ := store_limb (w1.heapInv hm) (hqr.sub (Nat.le_refl _) (by omega)) f1
    simp only [argWord] at st
    run_ops [h.rq, st]
    refine .ok ?_
    simp only [Exits, Enters, b1, dlHead]
    run_ops [Option.map_some]
    refine ih _ _ ⟨by run_ops [h.ru], by run_ops [h.rv], by run_ops [h.rn], by run_ops [h.rq],
      by run_ops [h.rt], by run_ops [], by omega, ?_, ?_, ?_, ?_⟩
    · exact (h.writes.trans (w1.cover ⟨Nat.le_refl _, by omega⟩ ⟨by omega, by omega⟩)).trans
        (w2.widen (by omega) (by omega))
    · exact w2.wordsAt (w1.wordsAt hlow (by rw [htl]; omega) (by rw [htl]; omega))
        (by rw [htl]; omega)
    · rw [hstep]
      exact w2.wordsAt (d1.take v.length) (by rw [List.length_take]; omega)
    · rw [hstep]
      refine wordsAt_join (xs := [s.2]) ?_ d2 ?_
      · rw [List.length_singleton, l2]
        exact w2.live (hqr.sub (Nat.le_refl _) (by omega))
      · rw [List.length_singleton, show qp + 8 * j + 8 * 1 = qp + 8 * (j + 1) by omega]
        exact w2.wordsAt (w1.wordsAt hquo (by omega) (by omega)) (by omega)

end PureVeir.Proof.Mpn
