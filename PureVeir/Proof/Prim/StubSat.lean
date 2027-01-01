module

public import PureVeir.Proof.Prim.StubMain
import PureVeir.Proof.Prim.StubProof
import all Veir.Interpreter.Memory

/-!
# The contract of a kernel can be met, for every signature

These proofs were in `PureVeirTest/Prim/StubContract.lean`. The number runtime uses them for its ideal kernels on arrays
(`Loop/CntRt.lean`).

`contract_sat`: for every signature `S`, domain `dom`, function `f`, stack pointer `sp` and frame `fr` there is
a kernel that meets `KernelSpec` and `KernelTotal` and returns only where the stack has room for `fr`. So the
premises of `stub_total` on the kernel do not contradict each other, whatever `f` is: the operands and the
memory determine the arguments (`kernelPre_unique`), overlapping inputs included.
-/

@[expose] public section

namespace PureVeir.Proof.Prim.Sat

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Prim
open PureVeir.Proof.Mpn (argPtr argWord Writes Filled LimbsAt)

variable {S : StubSig} {m : MemoryState}

/-! ## The operands determine the arguments -/

theorem argWord_inj {w w' : UInt64} (h : argWord w.toNat = argWord w'.toNat) : w = w' := by
  have h : BitVec.ofNat 64 w.toNat = BitVec.ofNat 64 w'.toNat := by simpa [argWord] using h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.toNat_lt, Nat.mod_eq_of_lt w'.toNat_lt] at this
  exact UInt64.toNat_inj.mp this

theorem flatAt_unique {a : Nat} {ws ws' : List UInt64} (hl : ws.length = ws'.length)
    (hh : HeapHolds m a (8 * ws.length)) (h : FlatAt m a ws) (h' : FlatAt m a ws') : ws = ws' := by
  have h1 := ((flatAt_iff hh).mp h).words.unique ((flatAt_iff (hl ▸ hh)).mp h').words (by simpa using hl)
  exact List.map_inj_right (fun _ _ => UInt64.toNat_inj.mp) |>.mp h1

theorem kInAt_buf_unique {dst len dst' len' : Nat} {ws ws' : List UInt64} {v : RuntimeValue}
    (hl : ws.length = ws'.length) (h : KInAt m dst len (.buf ws) v) (h' : KInAt m dst' len' (.buf ws') v) :
    ws = ws' := by
  obtain ⟨a, rfl, h1, h2, -⟩ := h
  obtain ⟨b, h3, h4, h5, -⟩ := h'
  have := h1.lt
  have := h4.lt
  obtain rfl := argPtr_inj (by omega) (by omega) h3
  exact flatAt_unique hl h1 h2 h5

theorem kin_unique {dst len dst' len' : Nat} {v : RuntimeValue} : ∀ {t : WTy} {y y' : t.repr.α},
    KInAt m dst len (t.kin y) v → KInAt m dst' len' (t.kin y') v → y = y'
  | .word, _, _, h, h' => argWord_inj (h.symm.trans h')
  | .count _, _, _, h, h' => argWord_inj (h.symm.trans h')
  | .arr _ n, y, y', h, h' => by
    refine Vector.toList_inj.mp (kInAt_buf_unique ?_ h h')
    rw [Vector.length_toList (xs := y), Vector.length_toList (xs := y')]

theorem selIns_unique {dst len dst' len' : Nat} (sel : Nat → WTy → Bool) : ∀ (ts : List WTy) (i : Nat)
    (x x' : StubArgs ts) (vs : List RuntimeValue), KInsAt m dst len (selIns sel ts i x) vs →
    KInsAt m dst' len' (selIns sel ts i x') vs → selIns sel ts i x = selIns sel ts i x'
  | [], _, _, _, _, _, _ => rfl
  | t :: ts, i, x, x', vs, h, h' => by
    simp only [selIns] at h h' ⊢
    by_cases hs : sel i t = true
    · simp only [hs, ite_true, List.singleton_append] at h h' ⊢
      match vs, h, h' with
      | v :: vs, h, h' =>
        rw [kin_unique h.1 h'.1, selIns_unique sel ts (i + 1) x.2 x'.2 vs h.2 h'.2]
    · simp only [hs, Bool.false_eq_true, ite_false, List.nil_append] at h h' ⊢
      exact selIns_unique sel ts (i + 1) x.2 x'.2 vs h h'

theorem kin_inj : ∀ {t : WTy} {y y' : t.repr.α}, t.kin y = t.kin y' → y = y'
  | .word, _, _, h => KIn.word.inj h
  | .count _, _, _, h => KIn.word.inj h
  | .arr _ _, _, _, h => Vector.toList_inj.mp (KIn.buf.inj h)

theorem words_inj : ∀ {t : WTy} {y y' : t.repr.α}, t.isArr = true → t.words y = t.words y' → y = y'
  | .word, _, _, h, _ => by cases h
  | .count _, _, _, h, _ => by cases h
  | .arr _ _, _, _, _, h => Vector.toList_inj.mp h

/-- An argument is an input, or its words are among those of `bs`. -/
theorem args_ext (sel : Nat → WTy → Bool) (bs : Nat → Bool) : ∀ (ts : List WTy) (i : Nat) (x x' : StubArgs ts),
    selWords bs ts i x = selWords bs ts i x' → selIns sel ts i x = selIns sel ts i x' →
    (∀ j t, ts[j]? = some t → sel (i + j) t = false → t.isArr = true ∧ bs (i + j) = true) → x = x'
  | [], _, _, _, _, _, _ => rfl
  | t :: ts, i, x, x', hw, hi, hc => by
    simp only [selWords] at hw
    simp only [selIns] at hi
    have hl : ((if bs i then t.words x.1 else []) : List UInt64).length =
        ((if bs i then t.words x'.1 else []) : List UInt64).length := by
      split <;> simp [WTy.words_length]
    obtain ⟨w1, w2⟩ := List.append_inj hw hl
    have hl' : ((if sel i t then [t.kin x.1] else []) : List KIn).length =
        ((if sel i t then [t.kin x'.1] else []) : List KIn).length := by split <;> rfl
    obtain ⟨i1, i2⟩ := List.append_inj hi hl'
    have h2 := args_ext sel bs ts (i + 1) x.2 x'.2 w2 i2 fun j t' h h' => by
      have := hc (j + 1) t' (by simpa using h) (by rw [show i + (j + 1) = i + 1 + j by omega]; exact h')
      rwa [show i + (j + 1) = i + 1 + j by omega] at this
    have h1 : x.1 = x'.1 := by
      by_cases hs : sel i t = true
      · simp only [hs, ite_true, List.cons.injEq, and_true] at i1
        exact kin_inj i1
      · obtain ⟨c1, c2⟩ := hc 0 t (by simp) (by simpa using hs)
        rw [Nat.add_zero] at c2
        simp only [c2, ite_true] at w1
        exact words_inj c1 w1
    exact Prod.ext h1 h2

theorem selWords_none : ∀ (ts : List WTy) (i : Nat) (x : StubArgs ts), selWords (fun _ => false) ts i x = []
  | [], _, _ => rfl
  | _ :: ts, i, x => by simp only [selWords, Bool.false_eq_true, ite_false, List.nil_append]; exact selWords_none ts _ _

theorem selWords_lt (b : Nat) : ∀ (ts : List WTy) (i : Nat) (x : StubArgs ts), b < i →
    selWords (· == b) ts i x = []
  | [], _, _, _ => rfl
  | _ :: ts, i, x, h => by
    have : (i == b) = false := by simp; omega
    simp only [selWords, this, Bool.false_eq_true, ite_false, List.nil_append]
    exact selWords_lt b ts _ _ (by omega)

theorem selWords_one : ∀ (ts : List WTy) (i j : Nat) (x : StubArgs ts),
    selWords (· == i + j) ts i x = argWords ts x j
  | [], _, _, _ => rfl
  | _ :: ts, i, 0, x => by
    simp only [selWords, Nat.add_zero, beq_self_eq_true, ite_true, argWords]
    rw [selWords_lt i ts _ _ (by omega), List.append_nil]
  | _ :: ts, i, j + 1, x => by
    have : (i == i + (j + 1)) = false := by simp
    simp only [selWords, this, Bool.false_eq_true, ite_false, List.nil_append, argWords]
    rw [show i + (j + 1) = i + 1 + j by omega]
    exact selWords_one ts (i + 1) j x.2

theorem argWords_length : ∀ (ts : List WTy) (j : Nat) (x : StubArgs ts) (t : WTy), ts[j]? = some t →
    (argWords ts x j).length = t.len
  | [], _, _, _, h => by simp at h
  | t :: _, 0, x, _, h => by
    obtain rfl : t = _ := by simpa using h
    exact t.words_length x.1
  | _ :: ts, j + 1, x, t, h => argWords_length ts j x.2 t (by simpa using h)

theorem inPlace_ext {j : Nat} (hj : S.inPlaceB j = true) {x x' : StubArgs S.args}
    (hi : selIns (fun i _ => i != j) S.args 0 x = selIns (fun i _ => i != j) S.args 0 x')
    (hp : argWords S.args x j = argWords S.args x' j) : x = x' := by
  obtain ⟨-, t, ht, hta, -⟩ := S.inPlaceB_iff hj
  refine args_ext (fun i _ => i != j) (· == j) S.args 0 x x' ?_ hi fun i t' h h' => ?_
  · have h1 := selWords_one S.args 0 j x
    have h2 := selWords_one S.args 0 j x'
    rw [Nat.zero_add] at h1 h2
    rw [h1, h2, hp]
  · rw [Nat.zero_add] at h' ⊢
    obtain rfl : i = j := by simpa using h'
    rw [ht] at h; cases h
    exact ⟨hta, by simp⟩

/-- **The operands and the memory determine the arguments**, in every mode. -/
theorem kernelPre_unique (hS : S.okB = true) {dst dst' : Nat} {x x' : StubArgs S.args} {vs : List RuntimeValue}
    (hd : S.res.isArr = true → dst = dst') (h : S.KernelPre m dst x vs) (h' : S.KernelPre m dst' x' vs) :
    x = x' := by
  obtain ⟨h1, h2, h3, -⟩ := h
  obtain ⟨-, h2', h3', -⟩ := h'
  simp only [StubSig.okB, Bool.and_eq_true] at hS
  have hS := hS.2
  have all : ∀ {sel : Nat → WTy → Bool}, (∀ i t, sel i t = true) →
      selIns sel S.args 0 x = selIns sel S.args 0 x' → x = x' := fun hs h =>
    args_ext _ (fun _ => false) S.args 0 x x' (by rw [selWords_none, selWords_none]) h
      fun j t _ h => by rw [hs] at h; cases h
  have pl : ∀ {j : Nat}, S.inPlaceB j = true → FlatAt m dst (argWords S.args x j) →
      FlatAt m dst' (argWords S.args x' j) → argWords S.args x j = argWords S.args x' j := by
    intro j hj f1 f2
    obtain ⟨hr, t, ht, -, htl⟩ := S.inPlaceB_iff hj
    obtain rfl := hd hr
    have hl : ∀ y : StubArgs S.args, (argWords S.args y j).length = S.res.len := fun y => by
      rw [argWords_length S.args j y t ht, htl]
    exact flatAt_unique (by rw [hl, hl]) (by rw [hl]; exact h1 hr) f1 f2
  unfold StubSig.inputs StubSig.sel at h2 h2'
  unfold StubSig.preload at h3 h3'
  cases hm : S.mode with
  | direct =>
    simp only [hm, reduceCtorEq, ite_false, List.nil_append] at h2 h2'
    exact all (fun _ _ => rfl) (selIns_unique _ _ _ _ _ _ h2 h2')
  | sep =>
    simp only [hm, reduceCtorEq, ite_false, List.nil_append] at h2 h2'
    exact all (fun _ _ => rfl) (selIns_unique _ _ _ _ _ _ h2 h2')
  | join =>
    simp only [hm, ite_true, List.singleton_append] at h2 h2'
    match vs, h2, h2' with
    | v :: vs, h2, h2' =>
      have hb : S.bufSel = fun _ => true := by simp only [StubSig.bufSel, hm]
      refine args_ext _ S.bufSel S.args 0 x x'
        (kInAt_buf_unique (by rw [selWords_length, selWords_length]) h2.1 h2'.1)
        (selIns_unique _ _ _ _ _ _ h2.2 h2'.2) fun j t _ h => ⟨by simpa using h, by rw [hb]⟩
  | inPlace j =>
    simp only [hm, reduceCtorEq, ite_false, List.nil_append] at h2 h2' h3 h3' hS
    exact inPlace_ext hS (selIns_unique _ _ _ _ _ _ h2 h2') (pl hS h3 h3')
  | inPlaceSep j =>
    simp only [hm, reduceCtorEq, ite_false, List.nil_append] at h2 h2' h3 h3' hS
    exact inPlace_ext hS (selIns_unique _ _ _ _ _ _ h2 h2') (pl hS h3 h3')

/-! ## A kernel for every function -/

theorem fill (hinv : HeapInv m) {dst N : Nat} : ∀ (ys : List UInt64) (zs : List Nat) (m₁ : MemoryState),
    zs.length + ys.length ≤ N → Filled m m₁ dst N zs → ∃ m₂, Filled m m₂ dst N (zs ++ nats ys)
  | [], zs, m₁, _, h => ⟨m₁, by simpa [nats] using h⟩
  | y :: ys, zs, m₁, hl, h => by
    simp only [List.length_cons] at hl
    obtain ⟨m₂, -, h2⟩ := h.snoc hinv (w := y.toNat) (by omega) y.toNat_lt
    obtain ⟨m₃, h3⟩ := fill hinv ys (zs ++ [y.toNat]) m₂ (by simp; omega) h2
    exact ⟨m₃, by simpa [nats] using h3⟩

theorem out_ex (hinv : HeapInv m) {dst : Nat} (hd : S.res.isArr = true → HeapHolds m dst (8 * S.res.len))
    (y : S.res.repr.α) : ∃ m' u, Writes m m' dst (8 * S.res.len) ∧ S.res.Out m' dst y u := by
  by_cases hr : S.res.isArr = true
  · have hh := hd hr
    have hl := S.res.words_length y
    obtain ⟨m', h⟩ := fill hinv (dst := dst) (N := S.res.len) (S.res.words y) [] m (by simp [hl])
      (Filled.start (LiveHolds.of_heapHolds hh))
    rw [List.nil_append] at h
    have hw : Writes m m' dst (8 * S.res.len) := by have := h.writes; rwa [nats_length, hl] at this
    have hh' : HeapHolds m' dst (8 * (S.res.words y).length) := by rw [hl]; exact hw.heapHolds hh
    exact ⟨m', argWord 0, hw, out_of_flat _ hr
      ((flatAt_iff hh').mpr ⟨by rw [nats_length]; exact hh', h.limbs, h.bytes⟩)⟩
  · revert y
    generalize S.res = t at hr
    cases t with
    | word => exact fun y => ⟨m, _, Writes.refl _ _ _, rfl⟩
    | count b => exact fun y => ⟨m, _, Writes.refl _ _ _, rfl⟩
    | arr nm n => exact absurd rfl hr

/-- A word as the result does not depend on the memory or on `dst`. -/
theorem out_word : ∀ {t : WTy} {m m' : MemoryState} {d d' : Nat} {y : t.repr.α} {u : RuntimeValue},
    t.isArr = false → t.Out m d y u → t.Out m' d' y u
  | .word, _, _, _, _, _, _, _, h => h
  | .count _, _, _, _, _, _, _, _, h => h
  | .arr _ _, _, _, _, _, _, _, h, _ => by cases h

/-- `r` is a correct outcome for every way to read the operands `a`. -/
def Good (S : StubSig) (dom : StubArgs S.args → Prop) (f : StubArgs S.args → S.res.repr.α)
    (a : Array RuntimeValue) (m : MemoryState) (r : MemoryState × Array RuntimeValue) : Prop :=
  ∀ dst x vs, dom x → S.KernelPre m dst x vs → a = (S.dstArg dst ++ vs).toArray →
    Writes m r.1 dst (8 * S.res.len) ∧ ∃ u, r.2 = #[u] ∧ S.res.Out r.1 dst (f x) u

theorem good_ex (hS : S.okB = true) {dom : StubArgs S.args → Prop} (f : StubArgs S.args → S.res.repr.α)
    (hinv : HeapInv m) {dst : Nat} {x : StubArgs S.args} {vs : List RuntimeValue} (hp : S.KernelPre m dst x vs) :
    ∃ r, Good S dom f (S.dstArg dst ++ vs).toArray m r := by
  by_cases hr : S.res.isArr = true
  · obtain ⟨m', u, h1, h2⟩ := out_ex hinv hp.1 (f x)
    refine ⟨(m', #[u]), fun dst' x' vs' _ hp' ha => ?_⟩
    replace ha := congrArg Array.toList ha
    simp only [StubSig.dstArg, hr, ite_true, List.singleton_append, List.cons.injEq] at ha
    obtain ⟨ha, rfl⟩ := ha
    have := (hp.1 hr).lt
    have := (hp'.1 hr).lt
    obtain rfl : dst = dst' := argPtr_inj (by omega) (by omega) ha
    obtain rfl := kernelPre_unique hS (fun _ => rfl) hp hp'
    exact ⟨h1, u, rfl, h2⟩
  · obtain ⟨m', u, h1, h2⟩ := out_ex (S := S) (dst := dst) hinv hp.1 (f x)
    refine ⟨(m, #[u]), fun dst' x' vs' _ hp' ha => ?_⟩
    replace ha := congrArg Array.toList ha
    simp only [StubSig.dstArg, hr, Bool.false_eq_true, ite_false, List.nil_append] at ha
    subst ha
    obtain rfl := kernelPre_unique hS (fun h => absurd h hr) hp hp'
    exact ⟨Writes.refl _ _ _, u, rfl, out_word (by simpa using hr) h2⟩

open Classical in
/-- **The contracts can be met**, by a kernel that returns only if the stack has room for its frame. -/
theorem contract_sat (hS : S.okB = true) (k : String) (dom : StubArgs S.args → Prop)
    (f : StubArgs S.args → S.res.repr.α) (sp : Nat → Nat) (fr : KFrame) : ∃ E : CallOracle,
    S.KernelSpec k dom f E ∧ S.KernelTotal k dom sp fr E ∧
      ∀ a m r, E (sym k) a m = .ok r → StackRoom (sp m.depth) fr m := by
  let E : CallOracle := fun _ a m =>
    if h : StackRoom (sp m.depth) fr m ∧ ∃ r, Good S dom f a m r then .ok h.2.choose else .fail none
  refine ⟨E, fun m hinv dst x vs hd hp => ?_, fun m hinv _ hr dst x vs hd hp => ?_, fun a m r h => ?_⟩
  · by_cases h : StackRoom (sp m.depth) fr m ∧ ∃ r, Good S dom f (S.dstArg dst ++ vs).toArray m r
    · exact .inr ⟨h.2.choose, by simp only [E, dite_eq_left h], h.2.choose_spec dst x vs hd hp rfl⟩
    · exact .inl ⟨none, by simp only [E, dite_eq_right h]⟩
  · have h : StackRoom (sp m.depth) fr m ∧ ∃ r, Good S dom f (S.dstArg dst ++ vs).toArray m r :=
      ⟨hr, good_ex hS f hinv hp⟩
    exact ⟨h.2.choose, by simp only [E, dite_eq_left h]⟩
  · by_cases h' : StackRoom (sp m.depth) fr m ∧ ∃ r, Good S dom f a m r
    · exact h'.1
    · simp only [E, dite_eq_right h'] at h; cases h

end PureVeir.Proof.Prim.Sat
