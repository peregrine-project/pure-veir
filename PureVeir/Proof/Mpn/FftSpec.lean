module

public import PureVeir.Proof.Mpn.FftMul
public import PureVeir.Proof.Mpn.KaraVal
public import PureVeir.Proof.Mpn.FftRun

/-!
# The contracts of the loops of the transforms

One contract for each loop, for a function of the runtime and for a linked kernel: `TableSpec`, `FwdSpec`, `Fwd2Spec` (a last layer when
their number is odd), `InvSpec`, `Inv2Spec`, `PointSpec`. A contract says which arrays are read, which one is written, the bounds of
the words, and the values modulo `p`. It does not say which word below the bound stands for a value, so a kernel may reduce in
its own way; but one function `W` of the words read, the same for all calls of `g`, gives the words written. So two runs of an unknown
kernel on the same words write the same bytes, which the replacement of kernels in `Loop/CntRt.lean` (`kernel_resp`) needs. As in
`MulRun`, the word returned is open. The number of blocks is not 0, so a loop may test at its end. The parameter `tot` is the mode of `Runs`: at `false` the run fails or returns (`OkOrFail`),
at `true` it returns, which the theorem "runs return" needs. Both are weaker than the equation `= .ok` of the kernel models,
so a kernel with such a model meets them (`Runs.of_eq`).

The conditions on the lists of words are `TabIs`, `FwdPost`, `Fwd2Post`, `InvPost`, `Inv2Post`, `PointPost`: for every ring in which `p`
is 0, what the words before stand for determines what the words after stand for.
* They can be met: `table_tabIs`, `fwd_post`, `fwd2_post`, `inv_post`, `inv2_post`, `point_post`, for the functions of `FftWord.lean`.
* They fit the value theorem: `fwd_join`, `inv_join` put two layers before or after `k` others; from `point_rep` and `coef_of_rep`
  (`FftMul.lean`) follows the coefficient. The chain for a whole product is not written out here.

No loop is proved here to meet a contract.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

open Lean.Grind
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

attribute [local instance] Semiring.natCast

/-! ## Conditions on the words -/

/-- The words `2i` and `2i + 1` are the factor of the node `i < 2^L` and its quotient. -/
def TabIs (f : Prime) (L : Nat) (ts : List Nat) : Prop :=
  ts.length = 2 * 2 ^ L ∧ ∀ i, i < 2 ^ L → ts.getD (2 * i) 0 < f.p ∧
    ts.getD (2 * i + 1) 0 = ts.getD (2 * i) 0 * 2 ^ 64 / f.p ∧
    ∀ (R : Type) [CommRing R], (f.p : R) = 0 → ((ts.getD (2 * i) 0 : Nat) : R) = tabR (rootR R f) L i

/-- Two layers forward on `n` blocks of `4q` words, for the nodes from `first` on: each quarter of the new block `b` is the old
    block modulo one of the four grandchildren of its node. -/
def FwdPost (f : Prime) (L q n first : Nat) (as zs : List Nat) : Prop :=
  ∀ (R : Type) [CommRing R], (f.p : R) = 0 → ∀ F : Nat → Nat → R, RepB f.p 4 (4 * q) n F as →
    RepB f.p 4 q (4 * n) (fun b => sub4 (tabR (rootR R f) L) q (first + b / 4) (F (b / 4)) (b % 4)) zs

/-- One layer forward on `n` pairs. -/
def Fwd2Post (f : Prime) (L n first : Nat) (as zs : List Nat) : Prop :=
  ∀ (R : Type) [CommRing R], (f.p : R) = 0 → ∀ F : Nat → Nat → R, RepB f.p 4 2 n F as →
    RepB f.p 4 2 n (fun b => fwdS (tabR (rootR R f) L) 1 (first + b) (F b)) zs

/-- Two layers backward: the four quarters of a block become the block, times 4. -/
def InvPost (f : Prime) (L q n first : Nat) (as zs : List Nat) : Prop :=
  ∀ (R : Type) [CommRing R], (f.p : R) = 0 → ∀ F : Nat → Nat → R, RepB f.p 2 q (4 * n) F as →
    RepB f.p 2 (4 * q) n (fun b j =>
      join4 (invR (rootR R f) L) (first + b) (fun c => F (4 * b + c)) (j / q) (j % q)) zs

/-- One layer backward on `n` pairs. -/
def Inv2Post (f : Prime) (L n first : Nat) (as zs : List Nat) : Prop :=
  ∀ (R : Type) [CommRing R], (f.p : R) = 0 → ∀ F : Nat → Nat → R, RepB f.p 2 2 n F as →
    RepB f.p 2 2 n (fun b => invS (invR (rootR R f) L) 1 (first + b) (F b)) zs

/-- The products of `n` words, divided by `2^64`. -/
def PointPost (f : Prime) (n : Nat) (as bs zs : List Nat) : Prop :=
  zs.length = n ∧ ∀ j, j < n → zs.getD j 0 < 2 * f.p ∧
    zs.getD j 0 * 2 ^ 64 % f.p = as.getD j 0 * bs.getD j 0 % f.p

/-! ## The contracts -/

/-- The roots of the orders `2^2` to `2^32`. -/
def rootWords (f : Prime) : List Nat := (List.range 31).map fun j => f.root (j + 2)

/-- What a loop does that writes the `n` words at `rp` and nothing else, and returns any one word. -/
def Fills (tot : Bool) (x : Interp (MemoryState × Array RuntimeValue)) (m : MemoryState) (rp n : Nat) (Q : List Nat → Prop) : Prop :=
  Runs tot x fun r => (∃ v, r.2 = #[argWord v]) ∧ Writes m r.1 rp (8 * n) ∧ ∃ zs, zs.length = n ∧ WordsAt r.1 rp zs ∧ Q zs

/-- `(tp, L, p, d, cp)`: the table of `2^L` factors, from the `L` roots that it needs. -/
def TableSpec (tot : Bool) (f : Prime) (g : Ext) : Prop :=
  ∀ (m : MemoryState) (tp cp L : Nat), HeapInv m → NLA m → L ≤ 31 → LiveHolds m tp (8 * (2 * 2 ^ L)) →
    WordsAt m cp ((rootWords f).take L) → Apart tp (8 * (2 * 2 ^ L)) cp (8 * L) →
    Fills tot (g #[argPtr tp, argWord L, argWord f.p, argWord f.d, argPtr cp] m) m tp (2 * 2 ^ L) (TabIs f L)

/-- `(ap, tp, p, q, n, first)`: two layers forward in place. -/
def FwdSpec (tot : Bool) (f : Prime) (g : Ext) : Prop :=
  ∃ W : List Nat → List Nat → Nat → Nat → Nat → List Nat,
  ∀ (m : MemoryState) (ap tp L e n first : Nat) (as ts : List Nat), HeapInv m → NLA m → L ≤ 31 → 0 < n →
    2 * (first + n) ≤ 2 ^ L → as.length = n * (4 * 2 ^ e) → (∀ x ∈ as, x < 4 * f.p) → TabIs f L ts →
    WordsAt m ap as → WordsAt m tp ts → Apart ap (8 * as.length) tp (8 * ts.length) →
    Fills tot (g #[argPtr ap, argPtr tp, argWord f.p, argWord (2 ^ e), argWord n, argWord first] m) m ap as.length
      fun zs => zs = W as ts e n first ∧ FwdPost f L (2 ^ e) n first as zs

/-- `(ap, tp, p, n, first)`: one layer of pairs forward in place. -/
def Fwd2Spec (tot : Bool) (f : Prime) (g : Ext) : Prop :=
  ∃ W : List Nat → List Nat → Nat → Nat → List Nat,
  ∀ (m : MemoryState) (ap tp L n first : Nat) (as ts : List Nat), HeapInv m → NLA m → L ≤ 31 → 0 < n →
    first + n ≤ 2 ^ L → as.length = n * 2 → (∀ x ∈ as, x < 4 * f.p) → TabIs f L ts →
    WordsAt m ap as → WordsAt m tp ts → Apart ap (8 * as.length) tp (8 * ts.length) →
    Fills tot (g #[argPtr ap, argPtr tp, argWord f.p, argWord n, argWord first] m) m ap as.length
      fun zs => zs = W as ts n first ∧ Fwd2Post f L n first as zs

/-- `(ap, tp, p, q, n, first)`: two layers backward in place. -/
def InvSpec (tot : Bool) (f : Prime) (g : Ext) : Prop :=
  ∃ W : List Nat → List Nat → Nat → Nat → Nat → List Nat,
  ∀ (m : MemoryState) (ap tp L e n first : Nat) (as ts : List Nat), HeapInv m → NLA m → L ≤ 31 → 0 < n →
    2 * (first + n) ≤ 2 ^ L → as.length = n * (4 * 2 ^ e) → (∀ x ∈ as, x < 2 * f.p) → TabIs f L ts →
    WordsAt m ap as → WordsAt m tp ts → Apart ap (8 * as.length) tp (8 * ts.length) →
    Fills tot (g #[argPtr ap, argPtr tp, argWord f.p, argWord (2 ^ e), argWord n, argWord first] m) m ap as.length
      fun zs => zs = W as ts e n first ∧ InvPost f L (2 ^ e) n first as zs

/-- `(ap, tp, p, n, first)`: one layer of pairs backward in place. -/
def Inv2Spec (tot : Bool) (f : Prime) (g : Ext) : Prop :=
  ∃ W : List Nat → List Nat → Nat → Nat → List Nat,
  ∀ (m : MemoryState) (ap tp L n first : Nat) (as ts : List Nat), HeapInv m → NLA m → L ≤ 31 → 0 < n →
    first + n ≤ 2 ^ L → as.length = n * 2 → (∀ x ∈ as, x < 2 * f.p) → TabIs f L ts →
    WordsAt m ap as → WordsAt m tp ts → Apart ap (8 * as.length) tp (8 * ts.length) →
    Fills tot (g #[argPtr ap, argPtr tp, argWord f.p, argWord n, argWord first] m) m ap as.length
      fun zs => zs = W as ts n first ∧ Inv2Post f L n first as zs

/-- `(ap, bp, n, p, pinv)`: the pointwise product into `ap`, from words as the forward transform leaves them. For a square `bp = ap`. -/
def PointSpec (tot : Bool) (f : Prime) (g : Ext) : Prop :=
  ∃ W : List Nat → List Nat → List Nat,
  ∀ (m : MemoryState) (ap bp n : Nat) (as bs : List Nat), HeapInv m → NLA m → 0 < n → as.length = n → bs.length = n →
    (∀ x ∈ as, x < 4 * f.p) → (∀ x ∈ bs, x < 4 * f.p) → WordsAt m ap as → WordsAt m bp bs →
    bp = ap ∨ Apart ap (8 * n) bp (8 * n) →
    Fills tot (g #[argPtr ap, argPtr bp, argWord n, argWord f.p, argWord f.pinv] m) m ap n
      fun zs => zs = W as bs ∧ PointPost f n as bs zs

/-! ## The words of the functions -/

/-- `L` for a table of `2^L` factors. -/
def tabLog (ts : List Nat) : Nat := (ts.length / 2).log2

theorem TabIs.log {f : Prime} {L : Nat} {ts : List Nat} (h : TabIs f L ts) : tabLog ts = L := by
  unfold tabLog
  rw [h.1, Nat.mul_div_cancel_left _ (by decide), Nat.log2_two_pow]

/-- The words that `pg_fft_fwd` writes. -/
def fwdW (f : Prime) (as ts : List Nat) (e n first : Nat) : List Nat :=
  blocks (4 * 2 ^ e) (fwd4 f.p (table f (tabLog ts)) (2 ^ e)) n first as
/-- The words that `pg_fft_fwd2` writes. -/
def fwd2W (f : Prime) (as ts : List Nat) (n first : Nat) : List Nat := blocks 2 (fwd2 f.p (table f (tabLog ts))) n first as
/-- The words that `pg_fft_inv` writes. -/
def invW (f : Prime) (as ts : List Nat) (e n first : Nat) : List Nat :=
  blocks (4 * 2 ^ e) (inv4 f.p (table f (tabLog ts)) (2 ^ e)) n first as
/-- The words that `pg_fft_inv2` writes. -/
def inv2W (f : Prime) (as ts : List Nat) (n first : Nat) : List Nat := blocks 2 (inv2 f.p (table f (tabLog ts))) n first as
/-- The words that `pg_fft_point` writes. -/
def pointW (f : Prime) (as bs : List Nat) : List Nat :=
  (List.range as.length).map fun j => mont f (red (as.getD j 0) (2 * f.p)) (red (bs.getD j 0) (2 * f.p))

/-! ## The conditions can be met -/

/-- The words of a table. -/
def tabWords (t : List Tw) : List Nat := t.flatMap fun x => [x.w, x.q]

theorem tabWords_length : ∀ t : List Tw, (tabWords t).length = 2 * t.length
  | [] => rfl
  | x :: t => by
    have := tabWords_length t
    simp only [tabWords, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega

theorem tabWords_getD : ∀ (t : List Tw) (i : Nat), (tabWords t).getD (2 * i) 0 = (twAt t i).w ∧
    (tabWords t).getD (2 * i + 1) 0 = (twAt t i).q
  | [], i => by simp [tabWords, twAt]
  | x :: t, 0 => by simp [tabWords, twAt]
  | x :: t, i + 1 => by
    have := tabWords_getD t i
    simpa [tabWords, twAt, show 2 * (i + 1) = 2 * i + 1 + 1 by omega] using this

theorem table_tabIs {f : Prime} (hf : PrimeOk f) (L : Nat) : TabIs f L (tabWords (table f L)) := by
  refine ⟨by rw [tabWords_length, table_length], fun i hi => ?_⟩
  obtain ⟨e1, e2⟩ := tabWords_getD (table f L) i
  rw [e1, e2]
  have h6 := hf.six
  haveI : NeZero f.p := ⟨by omega⟩
  obtain ⟨v, h1, h2, -⟩ := table_spec (R := Fin f.p) hf (Fin.ext (Nat.mod_self _)) hi
  rw [h2]
  refine ⟨h1, rfl, fun R _ hp => ?_⟩
  obtain ⟨v', -, h2', h3'⟩ := table_spec (R := R) hf hp hi
  rw [h2] at h2'
  rw [← h3', (Tw.mk.inj h2').1]

section
variable {f : Prime} (hf : PrimeOk f) {L : Nat}
include hf

theorem fwd_post {q n first : Nat} {as : List Nat} (hn : 2 * (first + n) ≤ 2 ^ L) :
    FwdPost f L q n first as (blocks (4 * q) (fwd4 f.p (table f L) q) n first as) := by
  intro R _ hp F h
  have h6 := hf.six
  exact (repB_split.mp (blocks_rep (G := fun b j => sub4 (tabR (rootR R f) L) q (first + b) (F b) (j / q) (j % q))
    (fun b x hb hx => rep_quarters.mpr ((fwd4_rep hp hf.lt (by omega) (M := 2 ^ L) (fun i hi => twAt_spec hf hp hi)
      (by omega) hx).congr fun c j hc hj => by rw [quot_eq hj, rem_eq hj])) h)).congr
    fun b j hb hj => by rw [quot_eq hj, rem_eq hj]

theorem fwd2_post {n first : Nat} {as : List Nat} (hn : first + n ≤ 2 ^ L) :
    Fwd2Post f L n first as (blocks 2 (fwd2 f.p (table f L)) n first as) := by
  intro R _ hp F h
  have h6 := hf.six
  exact blocks_rep (fun b x hb hx => fwd2_rep hp hf.lt (by omega) (M := 2 ^ L) (fun i hi => twAt_spec hf hp hi) (by omega) hx) h

theorem inv_post {q n first : Nat} {as : List Nat} (hn : 2 * (first + n) ≤ 2 ^ L) :
    InvPost f L q n first as (blocks (4 * q) (inv4 f.p (table f L) q) n first as) := by
  intro R _ hp F h
  have h6 := hf.six
  have h1 : RepB f.p 2 (4 * q) n (fun b j => F (4 * b + j / q) (j % q)) as := repB_split.mpr (h.congr fun b j hb hj => by
    rw [quot_eq hj, rem_eq hj, show 4 * (b / 4) + b % 4 = b by omega])
  refine blocks_rep (fun b x hb hx => rep_quarters.mpr ?_) h1
  refine (inv4_rep hp hf.lt (by omega) (M := 2 ^ L) (fun i hi => invAt_spec hf hp hi) (i := first + b) (by omega)
    ((rep_quarters.mp hx).congr (G := fun c => F (4 * b + c)) fun c j hc hj => by rw [quot_eq hj, rem_eq hj])).congr
    fun c j hc hj => by rw [quot_eq hj, rem_eq hj]

theorem inv2_post {n first : Nat} {as : List Nat} (hn : first + n ≤ 2 ^ L) :
    Inv2Post f L n first as (blocks 2 (inv2 f.p (table f L)) n first as) := by
  intro R _ hp F h
  have h6 := hf.six
  exact blocks_rep (fun b x hb hx => inv2_rep hp hf.lt (by omega) (M := 2 ^ L) (fun i hi => invAt_spec hf hp hi) (by omega) hx) h

theorem point_post {n : Nat} {as bs : List Nat} (ha : as.length = n) (hb : bs.length = n) (ha' : ∀ x ∈ as, x < 4 * f.p)
    (hb' : ∀ x ∈ bs, x < 4 * f.p) : PointPost f n as bs ((List.range n).map fun j =>
      mont f (red (as.getD j 0) (2 * f.p)) (red (bs.getD j 0) (2 * f.p))) := by
  refine ⟨by simp, fun j hj => ?_⟩
  have hlt := hf.lt
  have key : ∀ {l : List Nat}, l.length = n → (∀ x ∈ l, x < 4 * f.p) →
      red (l.getD j 0) (2 * f.p) < 2 * f.p ∧ red (l.getD j 0) (2 * f.p) % f.p = l.getD j 0 % f.p := by
    intro l hl h
    have hx : l.getD j 0 < 4 * f.p := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact h _ (List.getElem_mem _)
    generalize l.getD j 0 = x at hx ⊢
    rcases red_spec (x := x) (m := 2 * f.p) (by omega) with h | h
    · exact ⟨by omega, by rw [h.1]⟩
    · refine ⟨by omega, ?_⟩
      conv => rhs; rw [← h.1, Nat.add_mul_mod_self_right]
  obtain ⟨a1, a2⟩ := key ha ha'
  obtain ⟨b1, b2⟩ := key hb hb'
  rw [getD_map_range hj]
  obtain ⟨c1, c, c2⟩ := mont_spec hf a1 b1
  refine ⟨c1, ?_⟩
  rw [Nat.mul_mod (as.getD j 0), ← a2, ← b2, ← Nat.mul_mod, ← Nat.add_mul_mod_self_right _ c, c2, Nat.mul_comm f.p,
    Nat.add_mul_mod_self_right]
end

/-! ## The conditions are enough -/

section
variable {R : Type _} [CommRing R] {p k n first : Nat} {F : Nat → Nat → R} {zs : List Nat}

/-- The pointwise product stands for the products, times the inverse `v` of `2^64`: the premise of `coef_of_rep`. -/
theorem point_rep {f : Prime} (hp : (f.p : R) = 0) {v : R} (hv : ((2 ^ 64 : Nat) : R) * v = 1) {g h : Nat → R}
    {as bs : List Nat} (ha : Rep f.p 4 n g as) (hb : Rep f.p 4 n h bs) (hz : PointPost f n as bs zs) :
    Rep f.p 2 n (fun j => g j * h j * v) zs := by
  refine ⟨hz.1, fun j hj => ⟨(hz.2 j hj).1, ?_⟩⟩
  have e := congrArg (Nat.cast (R := R)) (hz.2 j hj).2
  rw [cast_mod hp, cast_mod hp, cast_mul, cast_mul, (ha.2 j hj).2, (hb.2 j hj).2] at e
  generalize ((2 ^ 64 : Nat) : R) = W at e hv
  grind

/-- Two layers forward and then `k` layers are `k + 2` layers. -/
theorem fwd_join {T : Nat → R} (h : RepB p 4 (2 ^ k) (4 * n)
      (fun b => fwdS T k (4 * first + b) (sub4 T (2 ^ k) (first + b / 4) (F (b / 4)) (b % 4))) zs) :
    RepB p 4 (4 * 2 ^ k) n (fun b => fwdS T (k + 2) (first + b) (F b)) zs :=
  repB_split.mpr (h.congr fun b j hb hj => by
    rw [fwdS_sub4 (Nat.mod_lt _ (by decide)) hj, show 4 * (first + b / 4) + b % 4 = 4 * first + b by omega])

/-- `k` layers backward and then two layers are `k + 2` layers. -/
theorem inv_join {U : Nat → R} (h : RepB p 2 (4 * 2 ^ k) n (fun b j => join4 U (first + b)
      (fun c => invS U k (4 * first + (4 * b + c)) (fun j => F b (c * 2 ^ k + j))) (j / 2 ^ k) (j % 2 ^ k)) zs) :
    RepB p 2 (4 * 2 ^ k) n (fun b => invS U (k + 2) (first + b) (F b)) zs :=
  h.congr fun b j hb hj => by
    have hq : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have h1 : j / 2 ^ k < 4 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hj)
    have h2 := invS_join4 (U := U) (i := first + b) (f := F b) h1 (Nat.mod_lt j hq)
    rw [Nat.div_add_mod'] at h2
    rw [h2]
    congr 1
    funext c
    rw [show 4 * first + (4 * b + c) = 4 * (first + b) + c by omega]
end

end PureVeir.Proof.Mpn.Fft
