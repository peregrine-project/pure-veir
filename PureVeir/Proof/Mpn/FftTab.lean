module

public import PureVeir.Proof.Mpn.FftLayer
public import PureVeir.Proof.Mpn.FftPoint
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The table of factors

* `pg_fft_roots(cp, g, p, d)` writes the 31 roots of the orders `2^2` to `2^32` by squarings (`RootsSpec`), so the module holds only the
  four constants of a modulus.
* `pg_fft_dbl(tp, n, p, d, w, q)` writes the second half of a table of `2n` factors (`DblSpec`).
* `pg_fft_table(tp, L, p, d, cp)` meets `TableSpec`.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle} {tot : Bool}

def shoupOp (r w : String) : MOp := .call r (.i 64) shoupName [(w, .i 64), ("p", .i 64), ("d", .i 64)]

/-! ## The roots -/

def rsEntry : MBlock :=
  { label := "entry", args := [("cp", .ptr), ("g", .i 64), ("p", .i 64), ("d", .i 64)],
    ops := #[.const "n" (.i 64) 31, .const "z" (.i 64) 0], term := .br "head" [("z", .i 64), ("g", .i 64)] }
def rsBody : MBlock :=
  { label := "body", args := [],
    ops := #[.const "c30" (.i 64) 30, .binop "i" "sub" (.i 64) "c30" "j", .const "c8" (.i 64) 8, .binop "o" "mul" (.i 64) "c8" "i",
      .gepDyn "a" "cp" "o", .store "s" (.i 64) "a", shoupOp "q" "s", mulOp "y" "s" "s" "q",
      .call "s1" (.i 64) redName [("y", .i 64), ("p", .i 64)], .const "c1" (.i 64) 1, .binop "j1" "add" (.i 64) "j" "c1"],
    term := .br "head" [("j1", .i 64), ("s1", .i 64)] }
def rsDone : MBlock := { label := "done", args := [], ops := #[], term := .ret ("n", .i 64) }

def rootsName : String := "pg_fft_roots"
/-- `pg_fft_roots(cp, g, p, d)`. -/
def rootsFn : MFunc :=
  { name := rootsName, params := [.ptr, .i 64, .i 64, .i 64], ret := .i 64, blocks := [rsEntry, headX ["s"], rsBody, rsDone] }

/-- `(cp, g, p, d)`: the roots, from the one of the order `2^32`. -/
def RootsSpec (tot : Bool) (f : Prime) (g : Ext) : Prop :=
  ∀ (m : MemoryState) (cp : Nat), HeapInv m → NLA m → LiveHolds m cp (8 * 31) →
    Fills tot (g #[argPtr cp, argWord f.g, argWord f.p, argWord f.d] m) m cp 31 (· = rootWords f)

theorem root_lt {f : Prime} (hf : PrimeOk f) (j : Nat) : f.root j < f.p := sqIter_lt hf.g _

theorem root_next {f : Prime} {j : Nat} (hj : j < 31) : f.root (32 - j) * f.root (32 - j) % f.p = f.root (32 - (j + 1)) := by
  unfold Prime.root
  rw [show 32 - (32 - (j + 1)) = 32 - (32 - j) + 1 by omega]; rfl

theorem rootsFn_spec {f : Prime} (hf : PrimeOk f) (hS : Scal tot call) (G : Nat) : RootsSpec tot f (runFn tot T call G rootsFn) := by
  intro m cp hinv hnla hl
  have hlt := hf.lt
  have hd := hf.dlt
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hl : LiveHolds (enter m) cp (8 * 31) := hl
  refine fills_func (b := rsEntry) (rest := [headX ["s"], rsBody, rsDone]) rfl rfl ?_ G
  refine Safe.step ?_
  simp only [rsEntry]
  refine op_const (v := 31) (op_const (v := 0) (op_nil ?_))
  simp only [Exits]
  refine forX_enters (bd := rsBody) (xs := ["s"]) (ys := ["s1"]) (n := 31) (K := [("cp", argPtr cp), ("p", argWord f.p),
      ("d", argWord f.d), ("n", argWord 31)])
    (D := fun j vs m' => vs = [argWord (f.root (32 - j))] ∧ Writes (enter m) m' cp (8 * 31) ∧
      WordsAt m' (cp + 8 * (31 - j)) (arr j fun i => f.root (33 - j + i)))
    rfl rfl rfl rfl (by decide) (by decide) rfl rfl (by decide) (by simp) ?_ ?_ (zs := ["g"]) (vs := [argWord f.g])
    (by look []) rfl rfl ⟨by look [], trivial⟩ ⟨by look [], by look [], by look [], by look [], trivial⟩
    ⟨rfl, .refl _ _ _, (Filled.start (n := 0) (hl.sub (by omega) (by omega))).words⟩
  · rintro j vs regs m' hj - rj hK hX ⟨rfl, H, D⟩
    obtain ⟨rcp, rp, rd, rn, -⟩ := id hK
    obtain ⟨rs, -⟩ := hX
    dsimp only at rcp rp rd rn rs
    have hr := root_lt hf (32 - j)
    have hi := H.heapInv hinv'
    have hl' := H.live hl
    obtain ⟨m1, s1, W, w1⟩ := store_limb hi (hl'.sub (a' := cp + 8 * (30 - j)) (n' := 8) (by omega) (by omega)) (w := f.root (32 - j)) (by omega)
    have H1 := H.trans (W.widen (by omega) (by omega))
    have hN := H1.nla hnla.depth_succ
    have hv : red (mulLazy (f.root (32 - j)) ⟨f.root (32 - j), (shoup f (f.root (32 - j))).q⟩ f.p) f.p = f.root (32 - (j + 1)) := by
      rw [shoup_eq hf hr, scale_word hf (by omega) hr, root_next hj]
    have hq := shoup_lt64 f (f.root (32 - j))
    have hD : WordsAt m1 (cp + 8 * (31 - (j + 1))) (arr (j + 1) fun i => f.root (33 - (j + 1) + i)) := by
      rw [Nat.add_comm j 1, arr_add, show arr 1 (fun i => f.root (33 - (1 + j) + i)) = [f.root (32 - j)] by
        simp [arr]; congr 1; omega, show 31 - (1 + j) = 30 - j by omega,
        arr_congr (h := fun i => f.root (33 - j + i)) fun i hi => by congr 1; omega]
      refine wordsAt_join (hl'.congr W.objects |>.sub (by omega) (by simp; omega)) w1 ?_
      have := W.wordsAt D (.inr (by omega))
      rwa [show cp + 8 * (30 - j) + 8 * [f.root (32 - j)].length = cp + 8 * (31 - j) by simp; omega]
    generalize f.root (32 - j) = w at rs hr s1 hv hq
    generalize f.root (32 - (j + 1)) = w' at hv ⊢
    simp only [rsBody, shoupOp, mulOp]
    refine op_const (v := 30) (op_sub (x := 30) (y := j) (by look []) (by look [rj]) (by omega) (by decide) (op_const (v := 8) ?_))
    refine op_mul (x := 8) (y := 30 - j) (by look []) (by look []) (op_gep (p := cp) (x := 8 * (30 - j)) (by look [rcp]) (by look []) ?_)
    refine op_store (by look []) (by look [rs]) s1 ?_
    refine call_shoup (f := f) (w := w) hS hN (by look [rs]) (by look [rp]) (by look [rd]) (by omega) hd ?_
    refine call_mul (x := w) (t := ⟨w, (shoup f w).q⟩) (p := f.p) hS hN (by look [rs]) (by look [rs]) (by look []) (by look [rp])
      (by omega) hq ?_
    refine call_red (y := f.p) hS hN (by look []) (by look [rp]) (mulLazy_lt64 _ _ _) (by omega) ?_
    rw [hv]
    exact op_const (v := 1) (op_add (x := j) (y := 1) (by look [rj]) (by look []) (op_nil ⟨by keep hK, by look [],
      [argWord w'], rfl, ⟨by look [], trivial⟩, rfl, H1, hD⟩))
  · rintro vs regs m' - - hK - ⟨-, H, D⟩
    simp only [Enters, show blockOf rootsFn.blocks "done" = some rsDone from rfl, rsDone, List.mapM_nil, bindInto, Option.pure_def]
    refine Safe.step (.ok ⟨_, hK.2.2.2.1, fills_ret hnla H D (by simp) ?_⟩)
    exact arr_congr fun i _ => by rw [Nat.add_comm]

/-! ## The second half of a table -/

/-- The factor times the root `w`, with its quotient. -/
def dblTw (f : Prime) (w q : Nat) (x : Tw) : Tw := shoup f (red (mulLazy x.w ⟨w, q⟩ f.p) f.p)

def dbEntry : MBlock :=
  { label := "entry", args := [("tp", .ptr), ("n", .i 64), ("p", .i 64), ("d", .i 64), ("w", .i 64), ("q", .i 64)],
    ops := #[.const "e16" (.i 64) 16, .binop "sz" "mul" (.i 64) "e16" "n", .gepDyn "th" "tp" "sz", .const "z" (.i 64) 0],
    term := .br "head" [("z", .i 64)] }
def dbBody : MBlock :=
  { label := "body", args := [],
    ops := #[.const "c16" (.i 64) 16, .binop "o" "mul" (.i 64) "c16" "j", .gepDyn "a" "tp" "o", .load "x" (.i 64) "a",
      mulOp "y" "x" "w" "q", .call "r" (.i 64) redName [("y", .i 64), ("p", .i 64)], shoupOp "u" "r", .gepDyn "b" "th" "o",
      .const "c8" (.i 64) 8, .gepDyn "b1" "b" "c8", .store "r" (.i 64) "b", .store "u" (.i 64) "b1", .const "c1" (.i 64) 1,
      .binop "j1" "add" (.i 64) "j" "c1"],
    term := .br "head" [("j1", .i 64)] }

def dblName : String := "pg_fft_dbl"
/-- `pg_fft_dbl(tp, n, p, d, w, q)`. -/
def dblFn : MFunc :=
  { name := dblName, params := [.ptr, .i 64, .i 64, .i 64, .i 64, .i 64], ret := .i 64, blocks := [dbEntry, forHead, dbBody, forDone] }

/-- `(tp, n, p, d, w, q)`: behind the `n` factors `t` the factors `t w`. -/
def DblSpec (tot : Bool) (f : Prime) (g : Ext) : Prop :=
  ∀ (m : MemoryState) (tp n w q : Nat) (t : List Tw), HeapInv m → NLA m → t.length = n → q < 2 ^ 64 → WordsAt m tp (tabWords t) →
    LiveHolds m tp (8 * (4 * n)) →
    Fills tot (g #[argPtr tp, argWord n, argWord f.p, argWord f.d, argWord w, argWord q] m) m (tp + 16 * n) (2 * n)
      (· = tabWords (t.map (dblTw f w q)))

theorem tabWords_append (s t : List Tw) : tabWords (s ++ t) = tabWords s ++ tabWords t := List.flatMap_append

theorem map_twAt (g : Tw → Tw) (t : List Tw) : t.map g = (List.range t.length).map fun i => g (twAt t i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.length_map] at h1
  simp [twAt, List.getD_eq_getElem?_getD, h1]

theorem dblFn_spec {f : Prime} (hf : PrimeOk f) {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (hS : Scal tot call) (G : Nat) : DblSpec tot f (runFn tot T call G dblFn) := by
  intro m tp n w q t hinv hnla lt hq wt hl
  have hlt := hf.lt
  have hd := hf.dlt
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have wt : WordsAt (enter m) tp (tabWords t) := wt
  have hl : LiveHolds (enter m) tp (8 * (4 * n)) := hl
  have h64 := hl.lt
  have lw : (tabWords t).length = 2 * n := by rw [tabWords_length, lt]
  refine fills_func (b := dbEntry) (rest := [forHead, dbBody, forDone]) rfl rfl ?_ G
  refine Safe.step ?_
  simp only [dbEntry]
  run_ops []
  refine .ok ?_
  simp only [Exits]
  refine for_enters (bd := dbBody) (n := n) (K := [("tp", argPtr tp), ("n", argWord n), ("p", argWord f.p), ("d", argWord f.d),
      ("w", argWord w), ("q", argWord q), ("th", argPtr (tp + 16 * n))])
    (D := fun j m' => Filled (enter m) m' (tp + 16 * n) (2 * n) (tabWords ((List.range j).map fun i => dblTw f w q (twAt t i))))
    rfl rfl rfl rfl rfl rfl (by omega) (by simp) ?_ ?_ (by run_ops []) ?_ (Filled.start (hl.sub (by omega) (by omega)))
  · intro j regs m' hj rj hK D
    obtain ⟨rtp, rn, rp, rd, rw', rq, rth, -⟩ := id hK
    dsimp only at rtp rn rp rd rw' rq rth
    have lD : (tabWords ((List.range j).map fun i => dblTw f w q (twAt t i))).length = 2 * j := by rw [tabWords_length]; simp
    have H := D.writes
    rw [lD] at H
    have hi := H.heapInv hinv'
    have hN := H.nla hnla.depth_succ
    have wt' := H.wordsAt wt (.inl (by omega))
    obtain ⟨e1, -⟩ := tabWords_getD t j
    rw [arr_eq lw] at wt'
    have lx := load_arr hT hi wt' (k := 2 * j) (by omega)
    have hx := arr_word wt' (k := 2 * j) (by omega)
    rw [e1, show tp + 8 * (2 * j) = tp + 16 * j by omega] at lx
    rw [e1] at hx
    have g2 : (dblTw f w q (twAt t j)).q = (shoup f (red (mulLazy (twAt t j).w ⟨w, q⟩ f.p) f.p)).q := rfl
    have hr : red (mulLazy (twAt t j).w ⟨w, q⟩ f.p) f.p < 2 ^ 64 := red_lt64 (mulLazy_lt64 _ _ _)
    have hu := shoup_lt64 f (red (mulLazy (twAt t j).w ⟨w, q⟩ f.p) f.p)
    have eD : tabWords ((List.range (j + 1)).map fun i => dblTw f w q (twAt t i)) =
        tabWords ((List.range j).map fun i => dblTw f w q (twAt t i)) ++ [(dblTw f w q (twAt t j)).w] ++ [(dblTw f w q (twAt t j)).q] := by
      rw [List.range_succ, List.map_append, tabWords_append, List.append_assoc]; rfl
    rw [show (dblTw f w q (twAt t j)).w = red (mulLazy (twAt t j).w ⟨w, q⟩ f.p) f.p from shoup_w _ _, g2] at eD
    obtain ⟨m1, s1, D1⟩ := D.snoc hinv' (by omega) hr
    obtain ⟨m2, s2, D2⟩ := D1.snoc hinv' (by rw [List.length_append, lD]; simp; omega) hu
    rw [← eD] at D2
    rw [lD, show tp + 16 * n + 8 * (2 * j) = tp + 16 * n + 16 * j by omega] at s1
    rw [List.length_append, lD, show tp + 16 * n + 8 * (2 * j + [red (mulLazy (twAt t j).w ⟨w, q⟩ f.p) f.p].length) =
      tp + 16 * n + 16 * j + 8 by rw [List.length_singleton]; omega] at s2
    have hN2 := hN
    generalize (twAt t j).w = x at lx hx hr hu s1 s2
    simp only [dbBody, shoupOp, mulOp]
    refine op_const (v := 16) (op_mul (x := 16) (y := j) (by look []) (by look [rj]) ?_)
    refine op_gep (p := tp) (x := 16 * j) (by look [rtp]) (by look []) (op_load (by look []) lx ?_)
    refine call_mul (x := x) (t := ⟨w, q⟩) (p := f.p) hS hN (by look []) (by look [rw']) (by look [rq]) (by look [rp]) hx hq ?_
    refine call_red (y := f.p) hS hN (by look []) (by look [rp]) (mulLazy_lt64 _ _ _) (by omega) ?_
    generalize red (mulLazy x ⟨w, q⟩ f.p) f.p = r at hr hu s1 s2 ⊢
    refine call_shoup (f := f) (w := r) hS hN (by look []) (by look [rp]) (by look [rd]) (by omega) hd ?_
    refine op_gep (p := tp + 16 * n) (x := 16 * j) (by look [rth]) (by look []) (op_const (v := 8) ?_)
    refine op_gep (p := tp + 16 * n + 16 * j) (x := 8) (by look []) (by look []) ?_
    refine op_store (by look []) (by look []) s1 (op_store (by look []) (by look []) s2 ?_)
    exact op_const (v := 1) (op_add (x := j) (y := 1) (by look [rj]) (by look []) (op_nil ⟨by keep hK, by look [], D2⟩))
  · intro m' D
    have H := D.writes
    have lD : (tabWords ((List.range n).map fun i => dblTw f w q (twAt t i))).length = 2 * n := by rw [tabWords_length]; simp
    rw [lD] at H
    exact fills_ret hnla H D.words lD (by rw [map_twAt, lt])
  · run_ops [Keep]

/-! ## The table -/

def tbEntry : MBlock :=
  { label := "entry", args := [("tp", .ptr), ("n", .i 64), ("p", .i 64), ("d", .i 64), ("cp", .ptr)],
    ops := #[.const "one" (.i 64) 1, shoupOp "u" "one", .const "e8" (.i 64) 8, .gepDyn "t1" "tp" "e8", .store "one" (.i 64) "tp",
      .store "u" (.i 64) "t1", .const "z" (.i 64) 0], term := .br "head" [("z", .i 64), ("one", .i 64)] }
def tbBody : MBlock :=
  { label := "body", args := [],
    ops := #[.const "c8" (.i 64) 8, .binop "o" "mul" (.i 64) "c8" "j", .gepDyn "a" "cp" "o", .load "w" (.i 64) "a", shoupOp "q" "w",
      .call "r" (.i 64) dblName [("tp", .ptr), ("s", .i 64), ("p", .i 64), ("d", .i 64), ("w", .i 64), ("q", .i 64)],
      .binop "s1" "add" (.i 64) "s" "s", .const "c1" (.i 64) 1, .binop "j1" "add" (.i 64) "j" "c1"],
    term := .br "head" [("j1", .i 64), ("s1", .i 64)] }

def tableName : String := "pg_fft_table"
/-- `pg_fft_table(tp, L, p, d, cp)`. -/
def tableFn : MFunc :=
  { name := tableName, params := [.ptr, .i 64, .i 64, .i 64, .ptr], ret := .i 64, blocks := [tbEntry, headX ["s"], tbBody, rsDone] }

theorem tableFn_spec {f : Prime} (hf : PrimeOk f) {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (hS : Scal tot call) (hB : DblSpec tot f (call (sym dblName))) (G : Nat) : TableSpec tot f (runFn tot T call G tableFn) := by
  intro m tp cp L hinv hnla hL hl wc hap
  have hlt := hf.lt
  have h6 := hf.six
  have hd := hf.dlt
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hl : LiveHolds (enter m) tp (8 * (2 * 2 ^ L)) := hl
  have wc : WordsAt (enter m) cp ((rootWords f).take L) := wc
  rw [show (rootWords f).take L = arr L fun j => f.root (j + 2) by
    unfold rootWords arr; rw [← List.map_take, List.take_range, Nat.min_eq_left hL]] at wc
  have h64 := hl.lt
  have hp0 : 0 < 2 ^ L := Nat.pow_pos (by decide)
  have lt : ∀ k, (tabWords (table f k)).length = 2 * 2 ^ k := fun k => by rw [tabWords_length, table_length]
  unfold Apart at hap
  refine fills_func (b := tbEntry) (rest := [headX ["s"], tbBody, rsDone]) rfl rfl ?_ G
  refine Safe.step ?_
  simp only [tbEntry, shoupOp]
  obtain ⟨m1, m2, s1, s2, W, w2⟩ := store_pair (u := 1) (v := (shoup f 1).q) hinv' (hl.sub (Nat.le_refl _) (by omega)) (by decide)
    (shoup_lt64 _ _)
  refine op_const (v := 1) (call_shoup (f := f) (w := 1) hS hnla.depth_succ (by look []) (by look []) (by look []) (by omega) hd ?_)
  refine op_const (v := 8) (op_gep (p := tp) (x := 8) (by look []) (by look []) ?_)
  refine op_store (p := tp) (w := 1) (by look []) (by look []) s1 (op_store (by look []) (by look []) s2 (op_const (v := 0) (op_nil ?_)))
  simp only [Exits]
  refine forX_enters (bd := tbBody) (xs := ["s"]) (ys := ["s1"]) (n := L) (K := [("tp", argPtr tp), ("n", argWord L), ("p", argWord f.p),
      ("d", argWord f.d), ("cp", argPtr cp)])
    (D := fun j vs m' => vs = [argWord (2 ^ j)] ∧ Writes (enter m) m' tp (8 * (2 * 2 ^ L)) ∧ WordsAt m' tp (tabWords (table f j)))
    rfl rfl rfl rfl (by decide) (by decide) rfl rfl (by omega) (by simp) ?_ ?_ (zs := ["one"]) (vs := [argWord 1])
    (by look []) rfl rfl ⟨by look [], trivial⟩
    ⟨by look [], by look [], by look [], by look [], by look [], trivial⟩
    ⟨rfl, W.widen (by omega) (by omega), by
      have : tabWords (table f 0) = [1, (shoup f 1).q] := by
        simp only [table, tabWords, List.flatMap_cons, List.flatMap_nil, List.append_nil, shoup_w]
      rw [this]; exact w2⟩
  · rintro j vs regs m' hj - rj hK hX ⟨rfl, H, D⟩
    obtain ⟨rtp, rn, rp, rd, rcp, -⟩ := id hK
    obtain ⟨rs, -⟩ := hX
    dsimp only at rtp rn rp rd rcp rs
    have hi := H.heapInv hinv'
    have hN := H.nla hnla.depth_succ
    have hr := root_lt hf (j + 2)
    have h2 : 2 ^ (j + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hj
    rw [Nat.pow_succ] at h2
    have wc' : WordsAt m' cp (arr L fun j => f.root (j + 2)) := H.wordsAt wc (by simp only [arr_length]; omega)
    have lw := load_arr hT hi wc' (k := j) hj
    have hq := shoup_lt64 f (f.root (j + 2))
    have hl' := H.live hl
    have call1 := hB m' tp (2 ^ j) (f.root (j + 2)) (shoup f (f.root (j + 2))).q (table f j) hi hN (table_length f j) hq D
      (hl'.sub (Nat.le_refl _) (by omega))
    have et : tabWords (table f (j + 1)) = tabWords (table f j) ++
        tabWords ((table f j).map (dblTw f (f.root (j + 2)) (shoup f (f.root (j + 2))).q)) := by
      rw [table, tabWords_append]
      congr 2
      refine List.map_congr_left fun x _ => ?_
      unfold dblTw Prime.rootTw
      rw [shoup_eq hf hr]
    have lt1 := lt j
    have lt2 := lt (j + 1)
    rw [Nat.pow_succ] at lt2
    have hs1 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
    rw [hs1]
    generalize 2 ^ j = s at rs h2 call1 lt1 lt2
    simp only [tbBody, shoupOp]
    refine op_const (v := 8) (op_mul (x := 8) (y := j) (by look []) (by look [rj]) ?_)
    refine op_gep (p := cp) (x := 8 * j) (by look [rcp]) (by look []) (op_load (by look []) lw ?_)
    generalize f.root (j + 2) = w at hr hq call1 et ⊢
    refine call_shoup (f := f) (w := w) hS hN (by look []) (by look [rp]) (by look [rd]) (by omega) hd ?_
    refine call_fills [argPtr tp, argWord s, argWord f.p, argWord f.d, argWord w, argWord (shoup f w).q]
      (by run_ops [rtp, rs, rp, rd]) call1 fun m1 v zs W1 lz w1 hz => ?_
    subst hz
    refine op_add (x := s) (y := s) (by look [rs]) (by look [rs]) (op_const (v := 1) (op_add (x := j) (y := 1) (by look [rj]) (by look [])
      (op_nil ⟨by keep hK, by look [], [argWord (s + s)], rfl, ⟨by look [], trivial⟩, rfl, H.trans (W1.widen (by omega) (by omega)), ?_⟩)))
    rw [et]
    refine wordsAt_join (W1.live hl' |>.sub (Nat.le_refl _) (by omega)) (W1.wordsAt D (.inl (by omega))) ?_
    rwa [lt1, show 8 * (2 * s) = 16 * s by omega]
  · rintro vs regs m' - - hK - ⟨-, H, D⟩
    simp only [Enters, show blockOf tableFn.blocks "done" = some rsDone from rfl, rsDone, List.mapM_nil, bindInto, Option.pure_def]
    exact Safe.step (.ok ⟨_, hK.2.1, fills_ret hnla H D (lt L) (table_tabIs hf L)⟩)

end PureVeir.Proof.Mpn.Fft
