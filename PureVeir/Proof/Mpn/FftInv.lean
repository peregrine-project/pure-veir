module

public import PureVeir.Proof.Mpn.FftLayerInv
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The loops of the backward layers

`invFn_spec : InvSpec`, `inv2Fn_spec : Inv2Spec`.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle} {tot : Bool}

/-- The contract of `pg_fft_top`. -/
def TopSpec (tot : Bool) (g : Ext) : Prop := ∀ i, i < 2 ^ 32 → Gives tot g #[argWord i] (2 ^ i.log2)

/-- To take the list `K` from the first fact. -/
theorem keep_of {K : List (String × RuntimeValue)} {regs regs' : Regs} (h : Keep K regs) (h' : Keep K regs → Keep K regs') :
    Keep K regs' := h' h

/-- The power of the next node, and the next index. -/
def ivNext : List MOp :=
  [.binop "s2" "add" (.i 64) "s" "s", .icmp "ce" 0 (.i 64) "i1" "s2", .cast "e" "zext" (.i 1) (.i 64) "ce",
    .binop "t" "mul" (.i 64) "e" "s", .binop "s1" "add" (.i 64) "s" "t", .binop "j1" "add" (.i 64) "j" "c1"]

theorem iv_next {K : List (String × RuntimeValue)} {regs : Regs} {m : MemoryState} {i j : Nat} {D : List RuntimeValue → MemoryState → Prop}
    (hi : i < 2 ^ 32) (hK : Keep K regs)
    (hk : (K.all fun x => !["s2", "ce", "e", "t", "s1", "j1"].contains x.1) = true)
    (rs : regs "s" = some (argWord (2 ^ i.log2))) (ri : regs "i1" = some (argWord (i + 1))) (rj : regs "j" = some (argWord j))
    (r1 : regs "c1" = some (argWord 1)) (hD : D [argWord (2 ^ (i + 1).log2)] m) :
    Runs tot (execOps T call ivNext (regs, m)) fun s => Keep K s.1 ∧ s.1 "j1" = some (argWord (j + 1)) ∧
      ∃ vs', vs'.length = ["s"].length ∧ Keep (["s1"].zip vs') s.1 ∧ D vs' s.2 := by
  have h2 : 2 ^ i.log2 ≤ 2 ^ 32 := top_le hi
  have hstep : 2 ^ (i + 1).log2 = 2 ^ i.log2 + (if i + 1 = 2 ^ i.log2 + 2 ^ i.log2 then 1 else 0) * 2 ^ i.log2 := by
    rw [top_step]; split <;> omega
  generalize 2 ^ i.log2 = s at rs h2 hstep
  unfold ivNext
  refine op_add (x := s) (y := s) (by look [rs]) (by look [rs]) ?_
  refine op_eq (x := i + 1) (y := s + s) (by look [ri]) (by look []) (by omega) (by omega) ?_
  refine op_mul (x := if i + 1 = s + s then 1 else 0) (y := s) (by look []) (by look [rs]) (op_add (x := s) (by look [rs]) (by look []) ?_)
  refine op_add (x := j) (y := 1) (by look [rj]) (by look [r1]) (op_nil ⟨?_, by look [],
    [argWord (s + (if i + 1 = s + s then 1 else 0) * s)], rfl, ⟨by look [], trivial⟩, by rw [← hstep]; exact hD⟩)
  (repeat refine Keep.set ?_ (all_ne hk rfl)) <;> exact hK

/-! ## Two layers backward -/

def ivEntry : MBlock :=
  { label := "entry", args := [("ap", .ptr), ("tp", .ptr), ("p", .i 64), ("q", .i 64), ("n", .i 64), ("i0", .i 64)],
    ops := #[.const "e32" (.i 64) 32, .binop "sz" "mul" (.i 64) "e32" "q", .const "j0" (.i 64) 0,
      .call "s0" (.i 64) topName [("i0", .i 64)]], term := .br "head" [("j0", .i 64), ("s0", .i 64)] }
def ivBody : MBlock :=
  { label := "body", args := [],
    ops := (.binop "o" "mul" (.i 64) "sz" "j" :: .gepDyn "a" "ap" "o" :: .binop "i" "add" (.i 64) "i0" "j" :: (ivIdx ++
      (.binop "ka" "add" (.i 64) "k" "k" :: .binop "k2" "add" (.i 64) "ka" "z" :: .binop "nz" "sub" (.i 64) "c1" "z" ::
        .binop "k3" "add" (.i 64) "ka" "nz" :: (ivTw nm1 "w1" "q1" "k" "z" ++ (ivTw nm2 "w2" "q2" "k2" "z" ++ (ivTw nm3 "w3" "q3" "k3" "c1" ++
      (.call "r" (.i 64) bi4Name [("a", .ptr), ("q", .i 64), ("p", .i 64), ("w1", .i 64), ("q1", .i 64), ("w2", .i 64), ("q2", .i 64),
        ("w3", .i 64), ("q3", .i 64)] :: ivNext)))))) : List MOp).toArray,
    term := .br "head" [("j1", .i 64), ("s1", .i 64)] }
def nDone : MBlock := { label := "done", args := [], ops := #[], term := .ret ("n", .i 64) }

def invName : String := "pg_fft_inv"
/-- `pg_fft_inv(ap, tp, p, q, n, first)`. -/
def invFn : MFunc :=
  { name := invName, params := [.ptr, .ptr, .i 64, .i 64, .i 64, .i 64], ret := .i 64, blocks := [ivEntry, headX ["s"], ivBody, nDone] }

theorem done_enters {bs : List MBlock} {Q : RuntimeValue × MemoryState → Prop} {regs : Regs} {m : MemoryState} {n : Nat}
    (b : blockOf bs "done" = some nDone) (rn : regs "n" = some (argWord n)) (h : Q (argWord n, m)) :
    Enters tot T call bs Q regs m "done" [] := by
  simp only [Enters, b, nDone, List.mapM_nil, bindInto, Option.pure_def]
  exact Safe.step (.ok ⟨_, rn, h⟩)

theorem negTw_lt {z p : Nat} {x : Tw} (h : x.q < 2 ^ 64) : (negTw z p x).q < 2 ^ 64 := negIf_lt h

theorem invFn_spec {f : Prime} (hf : PrimeOk f) {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (hB : QuadSpec tot bi4 (call (sym bi4Name))) (hP : TopSpec tot (call (sym topName))) (G : Nat) :
    InvSpec tot f (runFn tot T call G invFn) := by
  refine ⟨invW f, ?_⟩
  intro m ap tp L e n first as ts hinv hnla hL _ hn la _ ht wa wt hap
  have hlt := hf.lt
  have hpost := And.intro (show _ = invW f as ts e n first by unfold invW; rw [ht.log]) (inv_post hf (q := 2 ^ e) (as := as) hn)
  obtain rfl := ht.eq hf
  have hL' : 2 ^ L ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hL
  have he : 0 < 2 ^ e := Nat.pow_pos (by decide)
  generalize 2 ^ e = q at la hpost he ⊢
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have wa : WordsAt (enter m) ap as := wa
  have wt : WordsAt (enter m) tp (tabWords (table f L)) := wt
  have h64 := wa.1.lt
  have ho : ∀ i a, (inv4 f.p (table f L) q i a).length = 4 * q := fun i a => quad_length _ _ _
  unfold Apart at hap
  refine fills_func (b := ivEntry) (rest := [headX ["s"], ivBody, nDone]) rfl rfl ?_ G
  refine Safe.step ?_
  simp only [ivEntry]
  refine op_const (v := 32) (op_mul (x := 32) (y := q) (by look []) (by look []) (op_const (v := 0) ?_))
  refine call_gives [argWord first] (by run_ops []) hnla.depth_succ (hP first (by omega)) (op_nil ?_)
  simp only [Exits]
  refine forX_enters (bd := ivBody) (xs := ["s"]) (ys := ["s1"]) (n := n) (K := [("ap", argPtr ap), ("tp", argPtr tp),
      ("p", argWord f.p), ("q", argWord q), ("n", argWord n), ("i0", argWord first), ("sz", argWord (32 * q))])
    (D := fun j vs m' => vs = [argWord (2 ^ (first + j).log2)] ∧ Blk m' ap (4 * q) (inv4 f.p (table f L) q) first as j ∧
      Writes (enter m) m' ap (8 * as.length))
    rfl rfl rfl rfl (by decide) (by decide) rfl rfl (by omega) (by simp) ?_ ?_ (zs := ["s0"]) (vs := [argWord (2 ^ first.log2)])
    (by look []) rfl rfl ⟨by look [], trivial⟩ ⟨by look [], by look [], by look [], by look [], by look [], by look [], by look [], trivial⟩
    ⟨rfl, .zero wa, .refl _ _ _⟩
  · rintro j vs regs m' hj - rj hK hX ⟨rfl, D, H⟩
    obtain ⟨rap, rtp, rp, rq, rn, ri, rs, -⟩ := id hK
    obtain ⟨rx, -⟩ := hX
    dsimp only at rap rtp rp rq rn ri rs rx
    have hi := H.heapInv hinv'
    have hN := H.nla hnla.depth_succ
    have wt' := H.wordsAt wt (by omega)
    obtain ⟨wb, lb⟩ := D.next ho la hj
    have hle := blk_le hj (4 * q)
    have e1 : 32 * q * j = 8 * (j * (4 * q)) := by
      rw [show 32 * q = 8 * (4 * q) by omega, Nat.mul_assoc, Nat.mul_comm (4 * q)]
    have D' := fun m1 => D.step (m' := m1) ho la hj
    unfold inv4 at D'
    obtain ⟨g2, g3⟩ := invAt_two f.p (table f L) (first + j)
    rw [invAt_one, g2, g3] at D'
    have b1 := mir_lt (i := first + j) (L := L) (by omega)
    have b2 := mir_two_lt (i := first + j) (L := L) (by omega)
    have hz := sgn_or (first + j)
    have h32 : first + j < 2 ^ 32 := by omega
    simp only [ivBody, List.toList_toArray]
    refine op_mul (x := 32 * q) (y := j) (by look [rs]) (by look [rj]) (op_gep (p := ap) (x := 32 * q * j) (by look [rap]) (by look []) ?_)
    rw [e1]
    refine op_add (x := first) (y := j) (by look [ri]) (by look [rj]) ?_
    refine iv_idx (i := first + j) h32 (by look []) (by look [rx]) fun regs1 k1 hW => ?_
    have hK1 := k1 ([("ap", argPtr ap), ("tp", argPtr tp), ("p", argWord f.p), ("q", argWord q), ("n", argWord n),
      ("i0", argWord first), ("sz", argWord (32 * q))] ++ [("a", argPtr (ap + 8 * (j * (4 * q)))), ("j", argWord j),
      ("s", argWord (2 ^ (first + j).log2))]) rfl (Keep.append (by keep hK) ⟨by look [], by look [rj], by look [rx], trivial⟩)
    have hA := hK1.append hW
    clear k1 hK1 hW hK rx rj rap rtp rp rq rn ri rs
    simp only [List.cons_append, List.nil_append] at hA
    generalize mir (first + j) = k at hA b1 b2 D'
    generalize sgn (first + j) = z at hA hz D'
    obtain ⟨-, rtp, rp, -, -, -, -, -, -, -, r1, r8, r16, rm, rz, -, rk, -⟩ := id hA
    dsimp only at rtp rp r1 r8 r16 rm rz rk
    refine op_add (x := k) (y := k) (by look [rk]) (by look [rk]) (op_add (x := k + k) (y := z) (by look []) (by look [rz]) ?_)
    refine op_sub (x := 1) (y := z) (by look [r1]) (by look [rz]) (by omega) (by decide) ?_
    refine op_add (x := k + k) (y := 1 - z) (by look []) (by look []) ?_
    refine iv_tw hT hi wt' (k := k) (z := z) b1 hz (.inl rfl) rfl rfl (by look [rk]) (by look [rz]) (by look [rtp]) (by look [rp])
      (by look [r8]) (by look [r16]) (by look [rm]) fun regs2 k2 hW1 => ?_
    have hA2 := k2 _ (by rfl) (Keep.append (keep_of hA fun h => by keep h) (K' := [("k2", argWord (k + k + z)), ("k3", argWord (k + k + (1 - z)))])
      ⟨by look [], by look [], trivial⟩)
    have hA2 := hA2.append hW1
    clear k2 hW1 hA rtp rp r1 r8 r16 rm rz rk
    simp only [List.cons_append, List.nil_append] at hA2
    obtain ⟨-, rtp, rp, -, -, -, -, -, -, -, r1, r8, r16, rm, rz, -, -, rk2, -⟩ := id hA2
    dsimp only at rtp rp r1 r8 r16 rm rz rk2
    refine iv_tw hT hi wt' (k := k + k + z) (z := z) (by omega) hz (.inr (.inl rfl)) rfl rfl rk2 rz rtp rp r8 r16 rm fun regs3 k3 hW2 => ?_
    have hA3 := (k3 _ rfl hA2).append hW2
    clear k3 hW2 hA2 rtp rp r1 r8 r16 rm rz rk2
    simp only [List.cons_append, List.nil_append] at hA3
    obtain ⟨-, rtp, rp, -, -, -, -, -, -, -, r1, r8, r16, rm, -, -, -, -, rk3, -⟩ := id hA3
    dsimp only at rtp rp r1 r8 r16 rm rk3
    refine iv_tw hT hi wt' (k := k + k + (1 - z)) (z := 1) (by omega) (.inr rfl) (.inr (.inr rfl)) rfl rfl rk3 r1 rtp rp r8 r16 rm fun regs4 k4 hW3 => ?_
    have hA4 := (k4 _ rfl hA3).append hW3
    clear k4 hW3 hA3 rtp rp r1 r8 r16 rm rk3
    simp only [List.cons_append, List.nil_append] at hA4
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, ra, rj, rx, r1, -, -, -, -, ri1, -, -, -, x1, x2, x3, x4, x5, x6, -⟩ := hA4
    dsimp only at a1 a2 a3 a4 a5 a6 a7 ra rj rx r1 ri1 x1 x2 x3 x4 x5 x6
    have t1 := negTw_lt (z := z) (p := f.p) (tw_words (T := T) wt' b1).1
    have t2 := negTw_lt (z := z) (p := f.p) (tw_words (T := T) wt' (i := k + k + z) (by omega)).1
    have t3 := negTw_lt (z := 1) (p := f.p) (tw_words (T := T) wt' (i := k + k + (1 - z)) (by omega)).1
    generalize negTw z f.p (twAt (table f L) k) = W1 at x1 x2 t1 D'
    generalize negTw z f.p (twAt (table f L) (k + k + z)) = W2 at x3 x4 t2 D'
    generalize negTw 1 f.p (twAt (table f L) (k + k + (1 - z))) = W3 at x5 x6 t3 D'
    refine call_fills [argPtr (ap + 8 * (j * (4 * q))), argWord q, argWord f.p, argWord W1.w, argWord W1.q, argWord W2.w, argWord W2.q,
        argWord W3.w, argWord W3.q]
      (by simp only [List.mapM_cons, List.mapM_nil, x1, x2, x3, x4, x5, x6, ra, a3, a4, Option.bind_eq_bind, Option.bind_some, Option.pure_def])
      (hB m' _ q f.p W1 W2 W3 _ hi hN (by omega) t1 t2 t3 lb wb) fun m1 v zs W _ w1 hz => ?_
    subst hz
    refine iv_next (i := first + j) h32 (K := [("ap", argPtr ap), ("tp", argPtr tp), ("p", argWord f.p), ("q", argWord q), ("n", argWord n),
      ("i0", argWord first), ("sz", argWord (32 * q))]) ⟨by look [a1], by look [a2], by look [a3], by look [a4], by look [a5], by look [a6],
      by look [a7], trivial⟩ rfl (by look [rx]) (by look [ri1]) (by look [rj]) (by look [r1])
      (D := fun vs m' => vs = [argWord (2 ^ (first + (j + 1)).log2)] ∧ Blk m' ap (4 * q) _ first as (j + 1) ∧
        Writes (enter m) m' ap (8 * as.length)) ⟨rfl, D' m1 W w1, H.trans (W.widen (by omega) (by omega))⟩
  · rintro vs regs m' - - hK - ⟨-, D, H⟩
    exact done_enters rfl hK.2.2.2.2.1 (fills_ret hnla H (D.last la) (by rw [blocks_length ho, la]) hpost)

/-! ## One layer of pairs backward -/

def i2Entry : MBlock :=
  { label := "entry", args := [("ap", .ptr), ("tp", .ptr), ("p", .i 64), ("n", .i 64), ("i0", .i 64)],
    ops := #[.binop "p2" "add" (.i 64) "p" "p", .const "j0" (.i 64) 0, .call "s0" (.i 64) topName [("i0", .i 64)]],
    term := .br "head" [("j0", .i 64), ("s0", .i 64)] }
def i2Body : MBlock :=
  { label := "body", args := [],
    ops := (.binop "i" "add" (.i 64) "i0" "j" :: (ivIdx ++ (.binop "o" "mul" (.i 64) "c16" "j" :: .gepDyn "a" "ap" "o" ::
      .gepDyn "b" "a" "c8" :: .load "x" (.i 64) "a" :: .load "y" (.i 64) "b" :: (ivTw nm1 "w1" "q1" "k" "z" ++
      (.binop "v0" "add" (.i 64) "x" "y" :: redOp "r0" "v0" :: (diffOps "d0" "t0" "x" "y" ++ (mulOp "r1" "d0" "w1" "q1" ::
        .store "r0" (.i 64) "a" :: .store "r1" (.i 64) "b" :: ivNext)))))) : List MOp).toArray,
    term := .br "head" [("j1", .i 64), ("s1", .i 64)] }

def inv2Name : String := "pg_fft_inv2"
/-- `pg_fft_inv2(ap, tp, p, n, first)`. -/
def inv2Fn : MFunc :=
  { name := inv2Name, params := [.ptr, .ptr, .i 64, .i 64, .i 64], ret := .i 64, blocks := [i2Entry, headX ["s"], i2Body, nDone] }

theorem inv2Fn_spec {f : Prime} (hf : PrimeOk f) {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (hS : Scal tot call) (hP : TopSpec tot (call (sym topName))) (G : Nat) : Inv2Spec tot f (runFn tot T call G inv2Fn) := by
  refine ⟨inv2W f, ?_⟩
  intro m ap tp L n first as ts hinv hnla hL _ hn la _ ht wa wt hap
  have hlt := hf.lt
  have hpost := And.intro (show _ = inv2W f as ts n first by unfold inv2W; rw [ht.log]) (inv2_post hf (as := as) hn)
  obtain rfl := ht.eq hf
  have hL' : 2 ^ L ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hL
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have wa : WordsAt (enter m) ap as := wa
  have wt : WordsAt (enter m) tp (tabWords (table f L)) := wt
  have h64 := wa.1.lt
  have ho : ∀ i a, (inv2 f.p (table f L) i a).length = 2 := fun i a => rfl
  unfold Apart at hap
  refine fills_func (b := i2Entry) (rest := [headX ["s"], i2Body, nDone]) rfl rfl ?_ G
  refine Safe.step ?_
  simp only [i2Entry]
  refine op_add (x := f.p) (y := f.p) (by look []) (by look []) ?_
  rw [← Nat.two_mul]
  refine op_const (v := 0) ?_
  refine call_gives [argWord first] (by run_ops []) hnla.depth_succ (hP first (by omega)) (op_nil ?_)
  simp only [Exits]
  refine forX_enters (bd := i2Body) (xs := ["s"]) (ys := ["s1"]) (n := n) (K := [("ap", argPtr ap), ("tp", argPtr tp),
      ("p", argWord f.p), ("n", argWord n), ("i0", argWord first), ("p2", argWord (2 * f.p))])
    (D := fun j vs m' => vs = [argWord (2 ^ (first + j).log2)] ∧ Blk m' ap 2 (inv2 f.p (table f L)) first as j ∧
      Writes (enter m) m' ap (8 * as.length))
    rfl rfl rfl rfl (by decide) (by decide) rfl rfl (by omega) (by simp) ?_ ?_ (zs := ["s0"]) (vs := [argWord (2 ^ first.log2)])
    (by look []) rfl rfl ⟨by look [], trivial⟩ ⟨by look [], by look [], by look [], by look [], by look [], by look [], trivial⟩
    ⟨rfl, .zero wa, .refl _ _ _⟩
  · rintro j vs regs m' hj - rj hK hX ⟨rfl, D, H⟩
    obtain ⟨rap, rtp, rp, rn, ri, rp2, -⟩ := id hK
    obtain ⟨rx, -⟩ := hX
    dsimp only at rap rtp rp rn ri rp2 rx
    have hi := H.heapInv hinv'
    have hN := H.nla hnla.depth_succ
    have wt' := H.wordsAt wt (by omega)
    obtain ⟨wb, lb⟩ := D.next ho la hj
    obtain ⟨hx, hy, lx, ly⟩ := load_pair hT hi wb lb
    have D' := fun m1 => D.step (m' := m1) ho la hj
    unfold inv2 bi2 at D'
    dsimp only at D'
    rw [invAt_one] at D'
    have b1 := mir_lt (i := first + j) (L := L) (by omega)
    have hz := sgn_or (first + j)
    have h32 : first + j < 2 ^ 32 := by omega
    generalize (as.drop (j * 2)).take 2 = zs at hx hy lx ly D' wb lb
    generalize zs.getD 0 0 = x at hx lx D'
    generalize zs.getD 1 0 = y at hy ly D'
    have hl : LiveHolds m' (ap + 8 * (j * 2)) 16 := by have := wb.1; rwa [lb] at this
    simp only [i2Body, List.toList_toArray]
    refine op_add (x := first) (y := j) (by look [ri]) (by look [rj]) ?_
    refine iv_idx (i := first + j) h32 (by look []) (by look [rx]) fun regs1 k1 hW => ?_
    have hK1 := k1 ([("ap", argPtr ap), ("tp", argPtr tp), ("p", argWord f.p), ("n", argWord n), ("i0", argWord first),
      ("p2", argWord (2 * f.p))] ++ [("j", argWord j), ("s", argWord (2 ^ (first + j).log2))]) rfl
      (Keep.append (by keep hK) ⟨by look [rj], by look [rx], trivial⟩)
    have hA := hK1.append hW
    clear k1 hK1 hW hK rx rj rap rtp rp rn ri rp2
    simp only [List.cons_append, List.nil_append] at hA
    generalize mir (first + j) = k at hA b1 D'
    generalize sgn (first + j) = z at hA hz D'
    obtain ⟨rap, rtp, rp, -, -, -, rj, -, -, r8, r16, rm, rz, -, rk, -⟩ := id hA
    dsimp only at rap rtp rp rj r8 r16 rm rz rk
    refine op_mul (x := 16) (y := j) (by look [r16]) (by look [rj]) (op_gep (p := ap) (x := 16 * j) (by look [rap]) (by look []) ?_)
    rw [show 16 * j = 8 * (j * 2) by omega]
    refine op_gep (p := ap + 8 * (j * 2)) (x := 8) (by look []) (by look [r8]) ?_
    refine op_load (by look []) lx (op_load (by look []) ly ?_)
    refine iv_tw hT hi wt' (k := k) (z := z) b1 hz (.inl rfl) rfl rfl (by look [rk]) (by look [rz]) (by look [rtp]) (by look [rp])
      (by look [r8]) (by look [r16]) (by look [rm]) fun regs2 k2 hW1 => ?_
    have hA2 := k2 _ (by rfl) (Keep.append (keep_of hA fun h => by keep h) (K' := [("a", argPtr (ap + 8 * (j * 2))), ("b", argPtr (ap + 8 * (j * 2) + 8)),
      ("x", argWord x), ("y", argWord y)]) ⟨by look [], by look [], by look [], by look [], trivial⟩)
    have hA2 := hA2.append hW1
    clear k2 hW1 hA rap rtp rp rj r8 r16 rm rz rk
    simp only [List.cons_append, List.nil_append] at hA2
    obtain ⟨a1, a2, a3, a4, a5, a6, rj, rs, r1, -, -, -, -, ri1, -, ra, rb, rx, ry, x1, x2, -⟩ := hA2
    dsimp only at a1 a2 a3 a4 a5 a6 rj rs r1 ri1 ra rb rx ry x1 x2
    have t1 := negTw_lt (z := z) (p := f.p) (tw_words (T := T) wt' b1).1
    generalize negTw z f.p (twAt (table f L) k) = W1 at x1 x2 t1 D'
    obtain ⟨m1, m2, s1, s2, W, w2⟩ := store_pair (u := red (wAdd x y) (2 * f.p))
      (v := mulLazy (wAdd (wSub x y) (2 * f.p)) W1 f.p) hi hl (red_lt64 (wAdd_lt _ _)) (mulLazy_lt64 _ _ _)
    simp only [redOp, mulOp, diffOps, List.cons_append, List.nil_append]
    refine op_wAdd (x := x) (y := y) (by look [rx]) (by look [ry]) ?_
    refine call_red (x := wAdd x y) (y := 2 * f.p) hS hN (by look []) (by look [a6]) (wAdd_lt _ _) (by omega) ?_
    refine op_diff (x := x) (y := y) (z := 2 * f.p) (by look [rx]) (by look [a6]) (by look [ry]) rfl hy ?_
    refine call_mul (x := wAdd (wSub x y) (2 * f.p)) (t := W1) (p := f.p) hS hN (by look []) (by look [x1]) (by look [x2]) (by look [a3])
      (wAdd_lt _ _) t1 ?_
    refine op_store (by look [ra]) (by look []) s1 (op_store (by look [rb]) (by look []) s2 ?_)
    refine iv_next (i := first + j) h32 (K := [("ap", argPtr ap), ("tp", argPtr tp), ("p", argWord f.p), ("n", argWord n),
      ("i0", argWord first), ("p2", argWord (2 * f.p))]) ⟨by look [a1], by look [a2], by look [a3], by look [a4], by look [a5],
      by look [a6], trivial⟩ rfl (by look [rs]) (by look [ri1]) (by look [rj]) (by look [r1])
      (D := fun vs m' => vs = [argWord (2 ^ (first + (j + 1)).log2)] ∧ Blk m' ap 2 _ first as (j + 1) ∧
        Writes (enter m) m' ap (8 * as.length)) ⟨rfl, D' m2 W w2, H.trans (W.widen (by omega) (by omega))⟩
  · rintro vs regs m' - - hK - ⟨-, D, H⟩
    exact done_enters rfl hK.2.2.2.1 (fills_ret hnla H (D.last la) (by rw [blocks_length ho, la]) hpost)

end PureVeir.Proof.Mpn.Fft
