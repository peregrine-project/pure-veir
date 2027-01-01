module

public import PureVeir.Proof.Mpn.KaraNum
public import PureVeir.Proof.Mpn.Fill
public import PureVeir.Proof.Mpn.DivLoop
public import PureVeir.Proof.Mpn.Mul
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# Karatsuba: arrays with a value, and the VeIR functions

`WordsAt m a (toWords k v)`: the array of `k` words at `a` has the value `v`. `wv_split`, `wv_join`, `wv_low`, `wv_high`
split such an array and overwrite a part of it.

* `foldFn`, `pg_limbs_fold(sp, up, h, l)`: `sp[0..h+1] = up[0..h] + up[h..h+l]`, for `l ≤ h`.
* `karaFn cut`, `pg_kara(rp, up, vp, n, tp)`: the product of two arrays of `n` words in the `2n + 3` zero words at `rp`,
  with `7n` words of scratch at `tp`. It allocates nothing and calls itself.
* `mulLongFn cut`, `pg_mul_long(rp, up, un, vp, vn, tp)`: the product for `cut ≤ vn`, by pieces of `vn` words of `up`.
* The choice between the products, `limbsMulFnK`, is in `MulPick.lean`.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

/-! ## Arrays with a value -/

section
variable {m m' : MemoryState} {a j k v w : Nat}

theorem wv_live (h : WordsAt m a (toWords k v)) : LiveHolds m a (8 * k) := by
  have := h.1; rwa [toWords_length] at this

theorem wv_split (h : WordsAt m a (toWords (j + k) v)) :
    WordsAt m a (toWords j v) ∧ WordsAt m (a + 8 * j) (toWords k (v / 2 ^ (64 * j))) := by
  rw [toWords_add] at h
  have := wordsAt_append h
  rwa [toWords_length] at this

theorem wv_join (hl : LiveHolds m a (8 * (j + k))) (h1 : WordsAt m a (toWords j v))
    (h2 : WordsAt m (a + 8 * j) (toWords k (v / 2 ^ (64 * j)))) : WordsAt m a (toWords (j + k) v) := by
  rw [toWords_add]
  exact wordsAt_join (by simpa using hl) h1 (by rw [toWords_length]; exact h2)

/-- The low `j` words were overwritten with `w`. -/
theorem wv_low (h : WordsAt m a (toWords (j + k) v)) (hw : Writes m m' a (8 * j))
    (h1 : WordsAt m' a (toWords j w)) (hj : w < 2 ^ (64 * j)) :
    WordsAt m' a (toWords (j + k) (w + 2 ^ (64 * j) * (v / 2 ^ (64 * j)))) := by
  have h2 := hw.wordsAt (wv_split h).2 (.inr (Nat.le_refl _))
  rw [toWords_join hj]
  exact wordsAt_join (by simpa using hw.live (wv_live h)) h1 (by rw [toWords_length]; exact h2)

/-- The high `k` words were overwritten with `w`. -/
theorem wv_high (h : WordsAt m a (toWords (j + k) v)) (hw : Writes m m' (a + 8 * j) (8 * k))
    (h1 : WordsAt m' (a + 8 * j) (toWords k w)) :
    WordsAt m' a (toWords (j + k) (v % 2 ^ (64 * j) + 2 ^ (64 * j) * w)) := by
  have h2 := hw.wordsAt (wv_split h).1 (.inl (by rw [toWords_length]; exact Nat.le_refl _))
  rw [toWords_join (Nat.mod_lt _ (pow64_pos _)), toWords_mod]
  exact wordsAt_join (by simpa using hw.live (wv_live h)) h2 (by rw [toWords_length]; exact h1)

end

/-! ## Writes to two arrays, in any order

`Writes2` is one write to the first range and then one to the second. `pg_kara` writes to the result and to the scratch
in turn, so its relation says only which bytes stay. -/

/-- `m'` is `m` but for the bytes of `[a, a + la)` and `[b, b + lb)`. -/
structure WritesD (m m' : MemoryState) (a la b lb : Nat) : Prop where
  objects : m'.objects = m.objects
  globals : m'.globals = m.globals
  heapLimit : m'.heapLimit = m.heapLimit
  depth : m'.depth = m.depth
  bytes : ∀ x, x < 2 ^ 64 → (x < a ∨ a + la ≤ x) → (x < b ∨ b + lb ≤ x) →
    m'.byte (UInt64.ofNat x) = m.byte (UInt64.ofNat x)

section
variable {m m' m'' : MemoryState} {a la b lb c n : Nat} {ls : List Nat}

/-- A write inside the first range. -/
theorem WritesD.fst (h : Writes m m' c n) (h1 : a ≤ c) (h2 : c + n ≤ a + la) : WritesD m m' a la b lb :=
  ⟨h.objects, h.globals, h.heapLimit, h.depth, fun x hx ha _ => h.bytes x hx (by omega)⟩

/-- A write inside the second range. -/
theorem WritesD.snd (h : Writes m m' c n) (h1 : b ≤ c) (h2 : c + n ≤ b + lb) : WritesD m m' a la b lb :=
  ⟨h.objects, h.globals, h.heapLimit, h.depth, fun x hx _ hb => h.bytes x hx (by omega)⟩

theorem WritesD.trans (h : WritesD m m' a la b lb) (h' : WritesD m' m'' a la b lb) : WritesD m m'' a la b lb :=
  ⟨h'.objects.trans h.objects, h'.globals.trans h.globals, h'.heapLimit.trans h.heapLimit, h'.depth.trans h.depth,
    fun x hx ha hb => (h'.bytes x hx ha hb).trans (h.bytes x hx ha hb)⟩

/-- Both ranges inside two larger ones, each in one of them. -/
theorem WritesD.widen {a' la' b' lb' : Nat} (h : WritesD m m' a la b lb)
    (h1 : (a' ≤ a ∧ a + la ≤ a' + la') ∨ (b' ≤ a ∧ a + la ≤ b' + lb'))
    (h2 : (a' ≤ b ∧ b + lb ≤ a' + la') ∨ (b' ≤ b ∧ b + lb ≤ b' + lb')) : WritesD m m' a' la' b' lb' :=
  ⟨h.objects, h.globals, h.heapLimit, h.depth, fun x hx ha hb => h.bytes x hx (by omega) (by omega)⟩

theorem WritesD.wordsAt (h : WritesD m m' a la b lb) (hw : WordsAt m c ls) (h1 : Apart a la c (8 * ls.length))
    (h2 : Apart b lb c (8 * ls.length)) : WordsAt m' c ls :=
  hw.congr_bytes h.objects fun x hx => by
    have := hw.1.lt
    unfold InRange at hx
    unfold Apart at h1 h2
    exact h.bytes x (by omega) (by omega) (by omega)

theorem WritesD.live (h : WritesD m m' a la b lb) (hl : LiveHolds m c n) : LiveHolds m' c n := hl.congr h.objects

theorem WritesD.heapInv (h : WritesD m m' a la b lb) (hi : HeapInv m) : HeapInv m' := by
  unfold HeapInv GlobalsInRange; rw [h.objects, h.globals]; exact hi

theorem WritesD.nla (h : WritesD m m' a la b lb) (hn : NLA m) : NLA m' := hn.of_objects h.objects h.depth

end

/-! ## `pg_limbs_fold` -/

def foldName : String := "pg_limbs_fold"
def karaName : String := "pg_kara"
def mulLongName : String := "pg_mul_long"

/-- `pg_limbs_fold(sp, up, h, l)`. It returns the last carry, which it also stores in `sp[h]`. -/
def foldFn : MFunc :=
  { name := foldName, params := [.ptr, .ptr, .i 64, .i 64], ret := .i 64,
    blocks := [
      { label := "entry", args := [("sp", .ptr), ("up", .ptr), ("h", .i 64), ("l", .i 64)],
        ops := #[.const "c8" (.i 64) 8, .binop "oh" "mul" (.i 64) "c8" "h", .binop "ol" "mul" (.i 64) "c8" "l",
          .gepDyn "u1" "up" "oh", .gepDyn "ul" "up" "ol", .gepDyn "sl" "sp" "ol", .gepDyn "sh" "sp" "oh",
          .binop "d" "sub" (.i 64) "h" "l",
          .call "cy" (.i 64) addName [("sp", .ptr), ("up", .ptr), ("u1", .ptr), ("l", .i 64)],
          .call "cz" (.i 64) "pg_limbs_incr" [("sl", .ptr), ("ul", .ptr), ("d", .i 64), ("cy", .i 64)],
          .store "cz" (.i 64) "sh"],
        term := .ret ("cz", .i 64) }] }

/-! ## `pg_kara` -/

def kaEntry (cut : Nat) : MBlock :=
  { label := "entry", args := [("rp", .ptr), ("up", .ptr), ("vp", .ptr), ("n", .i 64), ("tp", .ptr)],
    ops := #[.const "cut" (.i 64) (cut : Int), .icmp "c" 6 (.i 64) "n" "cut"],
    term := .condBr "c" "base" [] "rec" [] }
def kaBase : MBlock :=
  { label := "base", args := [],
    ops := #[.call "kv" (.i 64) mulName
      [("rp", .ptr), ("up", .ptr), ("vp", .ptr), ("n", .i 64), ("n", .i 64)]],
    term := .ret ("n", .i 64) }
/-- `h1 = h + 1`, `w = 2h + 1`, `zn = h + 2l + 3`. -/
def kaRec : MBlock :=
  { label := "rec", args := [],
    ops := #[.const "c1" (.i 64) 1, .const "c8" (.i 64) 8,
      .binop "n1" "add" (.i 64) "n" "c1", .binop "h" "lshr" (.i 64) "n1" "c1", .binop "l" "sub" (.i 64) "n" "h",
      .binop "h1" "add" (.i 64) "h" "c1", .binop "w" "add" (.i 64) "h" "h1", .binop "l2" "add" (.i 64) "l" "l",
      .binop "hl" "add" (.i 64) "h" "l2", .const "c3" (.i 64) 3, .binop "zn" "add" (.i 64) "hl" "c3",
      .binop "oh" "mul" (.i 64) "c8" "h", .binop "os" "mul" (.i 64) "c8" "h1", .binop "oz" "mul" (.i 64) "c8" "zn",
      .gepDyn "u1" "up" "oh", .gepDyn "v1" "vp" "oh", .gepDyn "r1" "rp" "oh", .gepDyn "r2" "r1" "oh",
      .gepDyn "sb" "tp" "os", .gepDyn "z" "sb" "os", .gepDyn "t" "z" "oz",
      .call "f1" (.i 64) foldName [("tp", .ptr), ("up", .ptr), ("h", .i 64), ("l", .i 64)],
      .call "f2" (.i 64) foldName [("sb", .ptr), ("vp", .ptr), ("h", .i 64), ("l", .i 64)],
      .call "zz" (.i 64) "pg_limbs_zero" [("z", .ptr), ("zn", .i 64)],
      .call "k1" (.i 64) karaName [("z", .ptr), ("tp", .ptr), ("sb", .ptr), ("h1", .i 64), ("t", .ptr)],
      .call "k2" (.i 64) karaName [("rp", .ptr), ("up", .ptr), ("vp", .ptr), ("h", .i 64), ("t", .ptr)],
      .call "b1" (.i 64) subName [("z", .ptr), ("z", .ptr), ("rp", .ptr), ("w", .i 64)],
      .call "k3" (.i 64) karaName [("r2", .ptr), ("u1", .ptr), ("v1", .ptr), ("l", .i 64), ("t", .ptr)],
      .call "b2" (.i 64) subName [("z", .ptr), ("z", .ptr), ("r2", .ptr), ("w", .i 64)],
      .call "cy" (.i 64) addName [("r1", .ptr), ("r1", .ptr), ("z", .ptr), ("zn", .i 64)]],
    term := .ret ("n", .i 64) }

/-- `pg_kara(rp, up, vp, n, tp)`. It returns `n`. -/
def karaFn (cut : Nat) : MFunc :=
  { name := karaName, params := [.ptr, .ptr, .ptr, .i 64, .ptr], ret := .i 64,
    blocks := [kaEntry cut, kaBase, kaRec] }

/-! ## `pg_mul_long` -/

/-- The work array has `wn = 2 vn + 3` words, the scratch of `pg_kara` `7 vn`, the padded piece `vn`. -/
def mgEntry : MBlock :=
  { label := "entry",
    args := [("rp", .ptr), ("up", .ptr), ("un", .i 64), ("vp", .ptr), ("vn", .i 64), ("tp", .ptr)],
    ops := #[.const "c8" (.i 64) 8, .const "c3" (.i 64) 3, .const "c7" (.i 64) 7, .const "z" (.i 64) 0,
      .const "c1" (.i 64) 1, .binop "v2" "add" (.i 64) "vn" "vn", .binop "wn" "add" (.i 64) "v2" "c3",
      .binop "ov" "mul" (.i 64) "c8" "vn", .binop "ow" "mul" (.i 64) "c8" "wn", .binop "ok" "mul" (.i 64) "c7" "ov",
      .gepDyn "t" "tp" "ow", .gepDyn "pp" "t" "ok"],
    term := .br "head" [("rp", .ptr), ("up", .ptr), ("un", .i 64)] }
/-- `k` words of the longer operand are left, from `x`; their product goes to `r`. -/
def mgHead : MBlock :=
  { label := "head", args := [("r", .ptr), ("x", .ptr), ("k", .i 64)],
    ops := #[.icmp "c" 6 (.i 64) "k" "vn"], term := .condBr "c" "last" [] "piece" [] }
def mgPiece : MBlock :=
  { label := "piece", args := [],
    ops := #[.call "zz" (.i 64) "pg_limbs_zero" [("tp", .ptr), ("wn", .i 64)],
      .call "m1" (.i 64) karaName [("tp", .ptr), ("x", .ptr), ("vp", .ptr), ("vn", .i 64), ("t", .ptr)],
      .call "cy" (.i 64) addName [("r", .ptr), ("r", .ptr), ("tp", .ptr), ("v2", .i 64)],
      .gepDyn "r1" "r" "ov", .gepDyn "x1" "x" "ov", .binop "k1" "sub" (.i 64) "k" "vn"],
    term := .br "head" [("r1", .ptr), ("x1", .ptr), ("k1", .i 64)] }
def mgLast (cut : Nat) : MBlock :=
  { label := "last", args := [],
    ops := #[.binop "s" "add" (.i 64) "k" "vn", .const "cut" (.i 64) (cut : Int),
      .icmp "e" 6 (.i 64) "k" "cut"],
    term := .condBr "e" "small" [] "pad" [] }
/-- The kernel; also for `k = 0`. -/
def mgSmall : MBlock :=
  { label := "small", args := [],
    ops := #[.binop "s1" "add" (.i 64) "s" "c1",
      .call "z1" (.i 64) "pg_limbs_zero" [("tp", .ptr), ("s1", .i 64)],
      .call "kv" (.i 64) mulName [("tp", .ptr), ("x", .ptr), ("vp", .ptr), ("k", .i 64), ("vn", .i 64)]],
    term := .br "fin" [] }
def mgPad : MBlock :=
  { label := "pad", args := [],
    ops := #[.binop "ox" "mul" (.i 64) "c8" "k", .gepDyn "p1" "pp" "ox", .binop "d" "sub" (.i 64) "vn" "k",
      .call "cp" (.i 64) "pg_limbs_incr" [("pp", .ptr), ("x", .ptr), ("k", .i 64), ("z", .i 64)],
      .call "z2" (.i 64) "pg_limbs_zero" [("p1", .ptr), ("d", .i 64)],
      .call "z3" (.i 64) "pg_limbs_zero" [("tp", .ptr), ("wn", .i 64)],
      .call "m2" (.i 64) karaName [("tp", .ptr), ("pp", .ptr), ("vp", .ptr), ("vn", .i 64), ("t", .ptr)]],
    term := .br "fin" [] }
def mgFin : MBlock :=
  { label := "fin", args := [],
    ops := #[.call "ca" (.i 64) addName [("r", .ptr), ("r", .ptr), ("tp", .ptr), ("s", .i 64)]],
    term := .ret ("un", .i 64) }

/-- `pg_mul_long(rp, up, un, vp, vn, tp)`. It returns `un`. -/
def mulLongFn (cut : Nat) : MFunc :=
  { name := mulLongName, params := [.ptr, .ptr, .i 64, .ptr, .i 64, .ptr], ret := .i 64,
    blocks := [mgEntry, mgHead, mgPiece, mgLast cut, mgSmall, mgPad, mgFin] }

/-! ## The contracts -/

/-- `pg_limbs_fold` writes the sum of the halves of an operand, and nothing else. -/
def FoldSpec (f : Ext) : Prop :=
  ∀ (m : MemoryState) (sp up h l u : Nat), HeapInv m → NLA m → l ≤ h → u < 2 ^ (64 * (h + l)) →
    WordsAt m up (toWords (h + l) u) → LiveHolds m sp (8 * (h + 1)) → Apart sp (8 * (h + 1)) up (8 * (h + l)) →
    OkOrFail (f #[argPtr sp, argPtr up, argWord h, argWord l] m) fun r => (∃ c, r.2 = #[argWord c]) ∧
      Writes m r.1 sp (8 * (h + 1)) ∧
      WordsAt r.1 sp (toWords (h + 1) (u % 2 ^ (64 * h) + u / 2 ^ (64 * h)))

/-- **The contract of `pg_kara` at the size `n`**: it writes the product to `rp` and anything to the scratch. -/
def KaraAt (n : Nat) (f : Ext) : Prop :=
  ∀ (m : MemoryState) (rp up vp tp u v : Nat), HeapInv m → NLA m → u < 2 ^ (64 * n) → v < 2 ^ (64 * n) →
    WordsAt m up (toWords n u) → WordsAt m vp (toWords n v) → WordsAt m rp (toWords (2 * n + 3) 0) →
    LiveHolds m tp (8 * (7 * n)) → Apart rp (8 * (2 * n + 3)) up (8 * n) → Apart rp (8 * (2 * n + 3)) vp (8 * n) →
    Apart tp (8 * (7 * n)) up (8 * n) → Apart tp (8 * (7 * n)) vp (8 * n) →
    Apart rp (8 * (2 * n + 3)) tp (8 * (7 * n)) →
    OkOrFail (f #[argPtr rp, argPtr up, argPtr vp, argWord n, argPtr tp] m) fun r => r.2 = #[argWord n] ∧
      WritesD m r.1 rp (8 * (2 * n + 3)) tp (8 * (7 * n)) ∧ WordsAt r.1 rp (toWords (2 * n + 3) (u * v))

def KaraSpec (f : Ext) : Prop := ∀ n, KaraAt n f

/-- **The contract of `pg_mul_long`.** -/
def MulLongSpec (cut : Nat) (f : Ext) : Prop :=
  ∀ (m : MemoryState) (rp up vp tp un vn u v : Nat), HeapInv m → NLA m → cut ≤ vn → vn ≤ un →
    u < 2 ^ (64 * un) → v < 2 ^ (64 * vn) → WordsAt m up (toWords un u) → WordsAt m vp (toWords vn v) →
    WordsAt m rp (toWords (un + vn + 1) 0) → LiveHolds m tp (8 * (10 * vn + 3)) →
    Apart rp (8 * (un + vn + 1)) up (8 * un) → Apart rp (8 * (un + vn + 1)) vp (8 * vn) →
    Apart tp (8 * (10 * vn + 3)) up (8 * un) → Apart tp (8 * (10 * vn + 3)) vp (8 * vn) →
    Apart rp (8 * (un + vn + 1)) tp (8 * (10 * vn + 3)) →
    OkOrFail (f #[argPtr rp, argPtr up, argWord un, argPtr vp, argWord vn, argPtr tp] m) fun r =>
      r.2 = #[argWord un] ∧ WritesD m r.1 rp (8 * (un + vn + 1)) tp (8 * (10 * vn + 3)) ∧
      WordsAt r.1 rp (toWords (un + vn + 1) (u * v))

end PureVeir.Proof.Mpn
