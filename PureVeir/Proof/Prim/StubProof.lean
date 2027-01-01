module

public import PureVeir.Proof.Prim.Stub
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.Pointer.Basic
import all Veir.Data.LLVM.Int.Basic

/-!
# The run of the stub: the parts

`OkIf P x Q`: `x` returns with `Q`, or it fails, and fails only if `P` is false. With `P := False` this is
`OkOrFail`, with `P := True` it is total correctness, so one proof gives both.

`Keep qs r r'`: the registers `r'` are `r` but for the registers of the kinds `qs`.

For each part of the code (`Stub.lean`) there is one lemma, by induction on the signature:
`copyOps_run`, `copyAll_run`, `zeroOps_run`, `data_run`, `params_bind`. `StubBody.lean` composes them.
-/

@[expose] public section

namespace PureVeir.Proof.Prim

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.Mpn (Writes argPtr argWord Apart Filled WordsAt LimbsAt Limbs)
open PureVeir.Proof.Mpn.Cnt (Own Fresh)

/-! ## Outcomes -/

def OkIf {α : Type} (P : Prop) (x : Interp α) (Q : α → Prop) : Prop :=
  (¬ P ∧ ∃ op, x = .fail op) ∨ ∃ a, x = .ok a ∧ Q a

section
variable {α β : Type} {P : Prop} {x : Interp α} {Q Q' : α → Prop}

theorem OkIf.ok {a : α} (h : Q a) : OkIf P (.ok a) Q := .inr ⟨a, rfl, h⟩

theorem OkIf.bind {f : α → Interp β} {R : β → Prop} (hx : OkIf P x Q) (hf : ∀ a, Q a → OkIf P (f a) R) :
    OkIf P (x >>= f) R := by
  rcases hx with ⟨hp, op, rfl⟩ | ⟨a, rfl, ha⟩
  · exact .inl ⟨hp, op, rfl⟩
  · exact hf a ha

theorem OkIf.mono (h : OkIf P x Q) (hQ : ∀ a, Q a → Q' a) : OkIf P x Q' :=
  h.imp id fun ⟨a, h1, h2⟩ => ⟨a, h1, hQ a h2⟩

theorem OkIf.okOrFail (h : OkIf P x Q) : OkOrFail x Q := h.imp And.right id

theorem OkIf.total (h : OkIf P x Q) (hp : P) : ∃ a, x = .ok a ∧ Q a := h.resolve_left fun h => h.1 hp

theorem OkIf.of (h : OkOrFail x Q) (ht : P → ∃ a, x = .ok a) : OkIf P x Q := by
  rcases h with ⟨op, h⟩ | h
  · refine .inl ⟨fun hp => ?_, op, h⟩
    obtain ⟨a, ha⟩ := ht hp
    rw [ha] at h; cases h
  · exact .inr h
end

/-! ## Registers -/

theorem Pf.str_digitFree (q : Pf) : DigitFree q.str := by
  intro c hc
  cases q <;> simp [Pf.str] at hc <;> subst hc <;> rfl

theorem rg_inj {q q' : Pf} {i j : Nat} (h : rg q i = rg q' j) : q = q' ∧ i = j := by
  have hij := fresh_ne q.str_digitFree q'.str_digitFree h
  subst hij
  have h1 : q.str = q'.str := by
    have := congrArg String.toList h
    simp only [rg, String.toList_append] at this
    exact String.toList_inj.mp (List.append_cancel_right this)
  exact ⟨by revert h1; cases q <;> cases q' <;> decide, rfl⟩

theorem set_rg (r : Regs) (q q' : Pf) (i j : Nat) (v : RuntimeValue) :
    (r.set (rg q i) v) (rg q' j) = if q' = q ∧ j = i then some v else r (rg q' j) := by
  unfold Regs.set
  by_cases h : rg q' j = rg q i
  · rw [ite_eq_left h, ite_eq_left (rg_inj h)]
  · rw [ite_eq_right h, ite_eq_right fun ⟨h1, h2⟩ => h (by rw [h1, h2])]

/-- The registers of the kinds outside `qs` are the same. -/
def Keep (qs : List Pf) (r r' : Regs) : Prop := ∀ q i, q ∉ qs → r' (rg q i) = r (rg q i)

theorem Keep.refl (qs : List Pf) (r : Regs) : Keep qs r r := fun _ _ _ => rfl

theorem Keep.trans {qs : List Pf} {r r' r'' : Regs} (h : Keep qs r r') (h' : Keep qs r' r'') :
    Keep qs r r'' := fun q i hq => (h' q i hq).trans (h q i hq)

theorem Keep.set {qs : List Pf} {r r' : Regs} (h : Keep qs r r') {q : Pf} (hq : q ∈ qs) (i : Nat)
    (v : RuntimeValue) : Keep qs r (r'.set (rg q i) v) := fun q' j hq' => by
  have hne : ¬ (q' = q ∧ j = i) := fun e => hq' (e.1 ▸ hq)
  rw [set_rg, ite_eq_right hne]; exact h q' j hq'

theorem Keep.weaken {qs qs' : List Pf} {r r' : Regs} (h : Keep qs r r') (hs : ∀ q ∈ qs, q ∈ qs') :
    Keep qs' r r' := fun q i hq => h q i fun h' => hq (hs q h')

/-- The registers of the parameters from `i` hold `vs`. -/
def RegsArgs (r : Regs) : Nat → List RuntimeValue → Prop
  | _, [] => True
  | i, v :: vs => r (rg .x i) = some v ∧ RegsArgs r (i + 1) vs

theorem RegsArgs.congr {r r' : Regs} : ∀ {vs : List RuntimeValue} {i : Nat},
    (∀ j, i ≤ j → r' (rg .x j) = r (rg .x j)) → RegsArgs r i vs → RegsArgs r' i vs
  | [], _, _, _ => trivial
  | _ :: _, i, h, ⟨h1, h2⟩ =>
    ⟨(h i (Nat.le_refl _)).trans h1, RegsArgs.congr (fun j hj => h j (by omega)) h2⟩

theorem RegsArgs.keep {r r' : Regs} {qs : List Pf} (hk : Keep qs r r') (hx : Pf.x ∉ qs)
    {vs : List RuntimeValue} {i : Nat} (h : RegsArgs r i vs) : RegsArgs r' i vs :=
  h.congr fun j _ => hk .x j hx

theorem params_bind {m : MemoryState} : ∀ (ts : List WTy) (i : Nat) (x : StubArgs ts)
    (args : List RuntimeValue), ArgsAt m ts x args →
    ∃ r, bindArgs (params ts i) args = some r ∧ RegsArgs r i args
  | [], _, _, [], _ => ⟨_, rfl, trivial⟩
  | [], _, _, _ :: _, h => h.elim
  | _ :: _, _, _, [], h => h.elim
  | t :: ts, i, x, v :: vs, h => by
    obtain ⟨r, h1, h2⟩ := params_bind ts (i + 1) x.2 vs h.2
    refine ⟨r.set (rg .x i) v, by simp only [params, bindArgs, h1, Option.map_some], ?_, ?_⟩
    · rw [set_rg, ite_eq_left ⟨rfl, rfl⟩]
    · exact h2.congr fun j hj => by rw [set_rg, ite_eq_right fun h => by omega]

/-! ## Copies and zeros -/

variable {T : MTy → TypeAttr} {call : CallOracle}

theorem gep_rg {r : Regs} {q : Pf} {i a k : Nat} {b : String} (hb : r b = some (argPtr a))
    (ha : a < 2 ^ 64) (m : MemoryState) :
    execOp T call (.gep (rg q i) b (k : Int)) (r, m) = .ok (r.set (rg q i) (argPtr (a + k)), m) := by
  simp only [execOp, hb, argPtr, Mpn.gep_ptr a k ha]

/-- **A copy**: the words of `src` from the word `i` go to the end of the filled part of `dst`. -/
theorem copyOps_run {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    {qs qd : Pf} {is id : Nat} (hs : qs ∉ [Pf.a, .v, .b]) (hd : qd ∉ [Pf.a, .v, .b])
    {m₀ : MemoryState} (hinv : HeapInv m₀) {a dst N : Nat} {xs : List Nat} (hx : LimbsAt m₀ (a + 8) xs)
    (hap : Apart (a + 8) (8 * xs.length) dst (8 * N)) (c : Nat) :
    ∀ (n i k : Nat) (r : Regs) (m : MemoryState) (ws : List Nat), i + n = xs.length → ws.length = k →
      k + n ≤ N → r (rg qs is) = some (argPtr a) → r (rg qd id) = some (argPtr dst) →
      Filled m₀ m dst N ws →
      ∃ r' m', execOps T call (copyOps (rg qs is) (rg qd id) c n i k) (r, m) = .ok (r', m') ∧
        Keep [.a, .v, .b] r r' ∧ Filled m₀ m' dst N (ws ++ xs.drop i)
  | 0, i, k, r, m, ws, hi, _, _, _, _, hF =>
    ⟨r, m, rfl, .refl _ _, by rw [List.drop_eq_nil_of_le (by omega), List.append_nil]; exact hF⟩
  | n + 1, i, k, r, m, ws, hi, hk, hN, h1, h2, hF => by
    have hik : i < xs.length := by omega
    have hlt := hx.1.lt
    have hdl := hF.room.lt
    have hs' : qs ≠ .a ∧ qs ≠ .v ∧ qs ≠ .b := by simpa using hs
    have hd' : qd ≠ .a ∧ qd ≠ .v ∧ qd ≠ .b := by simpa using hd
    have hxm : Mpn.WordsAt m (a + 8) xs := hF.writes.wordsAt hx.words (by
      have := hF.le; unfold Apart at hap; omega)
    have hl := Mpn.load_limb hT (hF.writes.heapInv hinv) hxm hik
    obtain ⟨m1, hst, hF1⟩ := hF.snoc hinv (by omega) (hx.2.1 _ (List.getElem_mem hik))
    rw [hk] at hst
    let r1 := (((r.set (rg .a (c + k)) (argPtr (a + wordOff i))).set (rg .v (c + k)) (argWord xs[i])).set (rg .b (c + k))
      (argPtr (dst + 8 * k)))
    have hkeep : Keep [.a, .v, .b] r r1 :=
      (((Keep.refl _ r).set (by simp) _ _).set (by simp) _ _).set (by simp) _ _
    obtain ⟨r', m', h3, h4, h5⟩ := copyOps_run hT hs hd hinv hx hap c n (i + 1) (k + 1) r1 m1 (ws ++ [xs[i]])
      (by omega) (by simp [hk]) (by omega) ((hkeep qs is hs).trans h1) ((hkeep qd id hd).trans h2) hF1
    refine ⟨r', m', ?_, hkeep.trans h4, ?_⟩
    · have e1 : a + wordOff i = a + 8 + 8 * i := by unfold wordOff; omega
      rw [copyOps, execOps_cons, gep_rg h1 (by omega), Interp.bind_ok, execOps_cons]
      simp only [execOp, set_rg, and_self, ite_true, argPtr]
      rw [e1, hl]
      simp only [Interp.bind_ok, Interp.pure_eq]
      rw [execOps_cons, gep_rg (a := dst) (by
        rw [set_rg, ite_eq_right fun h => hd'.2.1 h.1, set_rg, ite_eq_right fun h => hd'.1 h.1]
        exact h2) (by omega),
        Interp.bind_ok, execOps_cons]
      simp only [execOp, set_rg, reduceCtorEq, false_and, and_self, ite_true, ite_false, argPtr]
      rw [hst]
      simp only [Interp.bind_ok, Interp.pure_eq]
      rw [← h3]
      simp only [r1, e1, argPtr]
    · rw [List.append_assoc, List.singleton_append, List.getElem_cons_drop] at h5
      exact h5

/-- **Zeros**: the word in `z0` goes to `n` words of `dst` from the word `k`. -/
theorem zeroOps_run {qd : Pf} {id : Nat} (hd : qd ≠ .w) {m₀ : MemoryState} (hinv : HeapInv m₀)
    {dst N : Nat} : ∀ (n k : Nat) (r : Regs) (m : MemoryState), k + n = N →
      r (rg qd id) = some (argPtr dst) → r (rg .z 0) = some (argWord 0) →
      Filled m₀ m dst N (List.replicate k 0) →
      ∃ r' m', execOps T call (zeroOps (rg qd id) n k) (r, m) = .ok (r', m') ∧
        Keep [.w] r r' ∧ Filled m₀ m' dst N (List.replicate N 0)
  | 0, k, r, m, hk, _, _, hF => by
    obtain rfl : k = N := by omega
    exact ⟨r, m, rfl, .refl _ _, hF⟩
  | n + 1, k, r, m, hk, h1, h2, hF => by
    have hdl := hF.room.lt
    have hlen : (List.replicate k 0).length < N := by rw [List.length_replicate]; omega
    obtain ⟨m1, hst, hF1⟩ := hF.snoc hinv (w := 0) hlen (by decide)
    rw [List.length_replicate] at hst
    have hkeep : Keep [.w] r (r.set (rg .w k) (argPtr (dst + 8 * k))) := (Keep.refl _ r).set (by simp) _ _
    obtain ⟨r', m', h3, h4, h5⟩ := zeroOps_run (N := N) hd hinv n (k + 1) (r.set (rg .w k) (argPtr (dst + 8 * k)))
      m1 (by omega) ((hkeep qd id (by simpa using hd)).trans h1) ((hkeep .z 0 (by simp)).trans h2)
      (by rw [List.replicate_succ']; exact hF1)
    refine ⟨r', m', ?_, hkeep.trans h4, h5⟩
    rw [zeroOps, execOps_cons, gep_rg h1 (by omega), Interp.bind_ok, execOps_cons]
    simp only [execOp, set_rg, reduceCtorEq, false_and, and_self, ite_true, ite_false, argPtr, h2]
    rw [hst]
    simp only [Interp.bind_ok, Interp.pure_eq]
    exact h3

/-! ## Arguments apart from a buffer -/

/-- The arguments as in `ArgsAt`, the arrays apart from the bytes `[dst, dst + len)`. -/
def ArgsIn (m : MemoryState) (dst len : Nat) : (ts : List WTy) → StubArgs ts → List RuntimeValue → Prop
  | [], _, [] => True
  | t :: ts, x, v :: vs => (t.At m x.1 v ∧ ∀ a, t.isArr = true → v = argPtr a → a < 2 ^ 64 →
      Apart a (arrBytes t.len) dst len) ∧ ArgsIn m dst len ts x.2 vs
  | [], _, _ :: _ => False
  | _ :: _, _, [] => False

theorem argPtr_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : argPtr a = argPtr b) : a = b := by
  unfold argPtr at h
  have h1 : ptrAt a = ptrAt b := by injection h with h; injection h
  rw [← ptrAt_address ha, ← ptrAt_address hb, h1]

theorem WTy.At.mono {m m' : MemoryState} (he : Extends m m') : ∀ {t : WTy} {y : t.repr.α} {v : RuntimeValue},
    t.At m y v → t.At m' y v
  | .word, _, _, h => h
  | .count _, _, _, h => h
  | .arr _ _, _, _, ⟨a, h1, h2⟩ => ⟨a, h1, h2.mono he⟩

/-- The arguments of `m`, in an extension of `m`, are apart from every range that is new for `m`. -/
theorem ArgsAt.toIn {m m' : MemoryState} (he : Extends m m') {dst len : Nat} (hf : Fresh m dst len) :
    ∀ {ts : List WTy} {x : StubArgs ts} {args : List RuntimeValue}, ArgsAt m ts x args →
      ArgsIn m' dst len ts x args
  | [], _, [], _ => trivial
  | [], _, _ :: _, h => h.elim
  | _ :: _, _, [], h => h.elim
  | t :: ts, x, v :: vs, h => by
    refine ⟨⟨h.1.mono he, fun a ht hv ha => ?_⟩, ArgsAt.toIn he hf h.2⟩
    have h1 := h.1
    cases t with
    | word => simp [WTy.isArr] at ht
    | count _ => simp [WTy.isArr] at ht
    | arr nm n =>
      obtain ⟨b, hb, hA⟩ := h1
      have hlt := hA.lt
      have : a = b := argPtr_inj ha (by omega) (hv.symm.trans hb)
      subst this
      have hh := hA.holds
      rw [show (Vector.toList x.1).length = n from Vector.length_toList (xs := x.1)] at hh
      have := hf.apart (LiveHolds.of_heapHolds hh)
      unfold Apart at this ⊢
      simp only [WTy.len]
      omega

theorem selWords_length (bs : Nat → Bool) : ∀ (ts : List WTy) (i : Nat) (x : StubArgs ts),
    (selWords bs ts i x).length = selLen bs ts i
  | [], _, _ => rfl
  | t :: ts, i, x => by
    rw [selWords, selLen, List.length_append, selWords_length bs ts (i + 1) x.2]
    by_cases hb : bs i = true
    · simp only [hb, ite_true, WTy.words_length]
    · simp only [hb, Bool.false_eq_true, ite_false, List.length_nil]

/-- The arrays with a number in `bs` go to `dst`, in order. -/
theorem copyAll_run {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    {qd : Pf} {id : Nat} (hd : qd ∉ [Pf.a, .v, .b]) {m₀ : MemoryState} (hinv : HeapInv m₀) {dst N : Nat}
    (bs : Nat → Bool) :
    ∀ (ts : List WTy) (i k : Nat) (x : StubArgs ts) (args : List RuntimeValue) (r : Regs)
      (m : MemoryState) (ws : List Nat), ArgsIn m₀ dst (8 * N) ts x args → RegsArgs r i args →
      ws.length = k → k + selLen bs ts i ≤ N → r (rg qd id) = some (argPtr dst) → Filled m₀ m dst N ws →
      ∃ r' m', execOps T call (copyAll (rg qd id) bs ts i k) (r, m) = .ok (r', m') ∧
        Keep [.a, .v, .b] r r' ∧ Filled m₀ m' dst N (ws ++ nats (selWords bs ts i x))
  | [], i, k, x, args, r, m, ws, _, _, _, _, _, hF =>
    ⟨r, m, rfl, .refl _ _, by simpa [selWords, nats] using hF⟩
  | _ :: _, _, _, _, [], _, _, _, h, _, _, _, _, _ => h.elim
  | t :: ts, i, k, x, v :: vs, r, m, ws, hA, hr, hk, hN, hq, hF => by
    rw [selLen] at hN
    obtain ⟨r1, m1, h1, h2, h3⟩ : ∃ r1 m1, execOps T call
        (copyOps (rg .x i) (rg qd id) 0 (if bs i then t.len else 0) 0 k) (r, m) = .ok (r1, m1) ∧
        Keep [.a, .v, .b] r r1 ∧ Filled m₀ m1 dst N (ws ++ nats (if bs i then t.words x.1 else [])) := by
      by_cases hb : bs i = true
      · simp only [hb, ite_true] at hN ⊢
        cases t with
        | word => exact ⟨r, m, rfl, .refl _ _, by simpa [WTy.words, nats] using hF⟩
        | count _ => exact ⟨r, m, rfl, .refl _ _, by simpa [WTy.words, nats] using hF⟩
        | arr nm n =>
          obtain ⟨⟨a, rfl, hv⟩, hap⟩ := hA.1
          have hlen : (Vector.toList x.1).length = n := Vector.length_toList (xs := x.1)
          have hlt := hv.lt
          have := hap a rfl rfl (by omega)
          exact copyOps_run hT (by simp) hd hinv hv.limbs (by
            unfold Apart arrBytes at *; simp only [nats_length, hlen, WTy.len] at *; omega)
            0 n 0 k r m ws (by simp [hlen]) hk (by simp only [WTy.len] at hN; omega) hr.1 hq hF
      · simp only [hb, Bool.false_eq_true, ite_false]
        exact ⟨r, m, rfl, .refl _ _, by simpa [nats] using hF⟩
    have hl : (if bs i then t.words x.1 else []).length = if bs i then t.len else 0 := by
      split
      · exact WTy.words_length _ _
      · rfl
    obtain ⟨r2, m2, h4, h5, h6⟩ := copyAll_run hT hd hinv bs ts (i + 1) (k + if bs i then t.len else 0) x.2 vs
      r1 m1 _ hA.2 (hr.2.keep h2 (by simp)) (by rw [List.length_append, nats_length, hl, hk]) (by omega)
      ((h2 qd id hd).trans hq) h3
    refine ⟨r2, m2, ?_, h2.trans h5, ?_⟩
    · rw [copyAll, execOps_append, h1, Interp.bind_ok, h4]
    · rw [List.append_assoc] at h6
      simpa only [selWords, nats, List.map_append] using h6

/-! ## The operands of the kernel -/

theorem mapM_append_some {α β : Type} {g : α → Option β} {xs ys : List α} {us vs : List β}
    (h1 : xs.mapM g = some us) (h2 : ys.mapM g = some vs) : (xs ++ ys).mapM g = some (us ++ vs) := by
  simp [List.mapM_append, h1, h2]

theorem kInsAt_append {m : MemoryState} {dst len : Nat} : ∀ {is js : List KIn} {us vs : List RuntimeValue},
    KInsAt m dst len is us → KInsAt m dst len js vs → KInsAt m dst len (is ++ js) (us ++ vs)
  | [], _, [], _, _, h => h
  | [], _, _ :: _, _, h, _ => h.elim
  | _ :: _, _, [], _, h, _ => h.elim
  | _ :: _, _, _ :: _, _, h, h' => ⟨h.1, kInsAt_append h.2 h'⟩

/-- The kinds of the registers that `argOps` writes. -/
abbrev opQ : List Pf := [.p, .c, .e, .g, .k, .m, .n]

/-- `x + [b < x] * (b - x)` is the minimum. -/
theorem min_word (x b : Nat) (hx : x < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 (x + (if b < x then 1 else 0) * ((b + 2 ^ 64 - x) % 2 ^ 64)) =
      BitVec.ofNat 64 (if x ≤ b then x else b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  by_cases h : x ≤ b
  · rw [ite_eq_left h, ite_eq_right (by omega)]; omega
  · rw [ite_eq_right h, ite_eq_left (by omega)]; omega

/-- **The minimum**: after `clampOps` the register `n_i` holds the count, at most `b`. -/
theorem clamp_run {b : UInt64} {i : Nat} {r : Regs} {m : MemoryState} {w : UInt64}
    (hx : r (rg .x i) = some (argWord w.toNat)) :
    ∃ r', execOps T call (clampOps b i) (r, m) = .ok (r', m) ∧ Keep opQ r r' ∧
      (∀ q j, j < i → r' (rg q j) = r (rg q j)) ∧
      r' (rg .n i) = some (argWord (UInt64.toNat ((WTy.count b).clamp w))) := by
  have hw := w.toNat_lt
  have hb := b.toNat_lt
  have hu := Mpn.word_ult hb hw
  have hz := Mpn.word_zext (b.toNat < w.toNat) (by decide)
  have hs := Mpn.word_sub_wrap (x := b.toNat) hw
  have hm := min_word w.toNat b.toNat hw hb
  have hc : UInt64.toNat ((WTy.count b).clamp w) = if w.toNat ≤ b.toNat then w.toNat else b.toNat := by
    show UInt64.toNat (if w.toNat ≤ b.toNat then w else b) = _
    split <;> rfl
  rw [hc]
  refine ⟨(((((r.set (rg .c i) (argWord b.toNat)).set (rg .e i)
      (.int 1 (.val (if b.toNat < w.toNat then 1#1 else 0#1)))).set (rg .g i)
      (argWord (if b.toNat < w.toNat then 1 else 0))).set (rg .k i)
      (argWord ((b.toNat + 2 ^ 64 - w.toNat) % 2 ^ 64))).set (rg .m i)
      (argWord ((if b.toNat < w.toNat then 1 else 0) * ((b.toNat + 2 ^ 64 - w.toNat) % 2 ^ 64)))).set (rg .n i)
      (argWord (if w.toNat ≤ b.toNat then w.toNat else b.toNat)), ?_, ?_, ?_, ?_⟩
  · unfold clampOps
    simp only [argWord] at hx ⊢
    simp only [Mpn.ops_const, Mpn.ops_icmp, Mpn.ops_cast, Mpn.ops_binop, execOp, Mpn.regInt_eq,
      Mpn.constWord, set_rg, hx, reduceCtorEq, false_and, and_self, ite_true, ite_false,
      Mpn.intOfVal_some, LLVM.IntPred.fromNat, hu, hz, Interp.bind_ok, castSem, binopSem, hs,
      Mpn.word_mul, Mpn.word_add, hm, execOps_nil, ↓reduceDIte, Nat.reduceLT]
  · exact ((((((Keep.refl opQ r).set (by simp) _ _).set (by simp) _ _).set (by simp) _ _).set (by simp) _ _).set
      (by simp) _ _).set (by simp) _ _
  · intro q j hj
    have : ¬ j = i := by omega
    simp only [set_rg, this, and_false, ite_false]
  · simp only [set_rg, and_self, ite_true]

/-- **The operands**: after `dataOps` the registers of `kernelArgs` hold the inputs of the kernel. -/
theorem data_run {m : MemoryState} {dst len : Nat} (sel : Nat → WTy → Bool) :
    ∀ (ts : List WTy) (i : Nat) (x : StubArgs ts) (args : List RuntimeValue) (r : Regs),
      ArgsIn m dst len ts x args → RegsArgs r i args →
      ∃ r' vs, execOps T call (dataOps sel ts i) (r, m) = .ok (r', m) ∧ Keep opQ r r' ∧
        (∀ q j, j < i → r' (rg q j) = r (rg q j)) ∧
        (kernelArgs sel ts i).mapM (fun a => r' a.1) = some vs ∧
        KInsAt m dst len (selIns sel ts i (clampArgs ts x)) vs
  | [], _, _, _, r, _, _ => ⟨r, [], rfl, .refl _ _, fun _ _ _ => rfl, rfl, trivial⟩
  | _ :: _, _, _, [], _, h, _ => h.elim
  | t :: ts, i, x, v :: vs, r, hA, hr => by
    obtain ⟨r1, h1, hk1, hp1, hv⟩ : ∃ r1, execOps T call
        (if sel i t then argOps (rg .x i) 8 i t else []) (r, m) =
          .ok (r1, m) ∧ Keep opQ r r1 ∧ (∀ q j, j < i → r1 (rg q j) = r (rg q j)) ∧
        (sel i t = true → ∃ w, r1 (rg t.kind i) = some w ∧ KInAt m dst len (t.kin (t.clamp x.1)) w) := by
      by_cases hs : sel i t = true
      · simp only [hs, ite_true, true_implies]
        cases t with
        | word => exact ⟨r, rfl, .refl _ _, fun _ _ _ => rfl, v, hr.1, hA.1.1⟩
        | count b =>
          have hv : v = argWord (UInt64.toNat x.1) := hA.1.1
          obtain ⟨r1, h1, h2, h3, h4⟩ := clamp_run (T := T) (call := call) (b := b) (m := m) (hv ▸ hr.1)
          exact ⟨r1, h1, h2, h3, _, h4, rfl⟩
        | arr nm n =>
          obtain ⟨⟨a, rfl, hw⟩, hap⟩ := hA.1
          have hlen : (Vector.toList x.1).length = n := Vector.length_toList (xs := x.1)
          have hlt := hw.lt
          refine ⟨r.set (rg .p i) (argPtr (a + 8)), ?_, (Keep.refl _ r).set (by simp) _ _, fun q j hj => ?_,
            argPtr (a + 8), ?_, a + 8, rfl, hw.data.1, hw.data.2, ?_⟩
          · rw [argOps, execOps_cons, gep_rg hr.1 (by omega), Interp.bind_ok, execOps_nil]
          · rw [set_rg, ite_eq_right fun h => by omega]
          · rw [WTy.kind, set_rg, ite_eq_left ⟨rfl, rfl⟩]
          · have := hap a rfl rfl (by omega)
            show Apart (a + 8) (8 * (Vector.toList x.1).length) dst len
            unfold Apart arrBytes at *; simp only [WTy.len] at this; rw [hlen]; omega
      · simp only [hs, Bool.false_eq_true, ite_false, false_implies, and_true]
        exact ⟨r, rfl, .refl _ _, fun _ _ _ => rfl⟩
    obtain ⟨r2, us, h2, hk2, hp2, h3, h4⟩ := data_run sel ts (i + 1) x.2 vs r1 hA.2
      (hr.2.keep hk1 (by simp))
    have hex : execOps T call (dataOps sel (t :: ts) i) (r, m) = .ok (r2, m) := by
      rw [dataOps, execOps_append, h1, Interp.bind_ok, h2]
    have hpp : ∀ q j, j < i → r2 (rg q j) = r (rg q j) := fun q j hj =>
      (hp2 q j (by omega)).trans (hp1 q j hj)
    by_cases hs : sel i t = true
    · obtain ⟨w, hw1, hw2⟩ := hv hs
      refine ⟨r2, w :: us, hex, hk1.trans hk2, hpp, ?_, ?_⟩
      · simp only [kernelArgs, hs, ite_true]
        exact mapM_append_some (us := [w]) (by simp [hp2 t.kind i (by omega), hw1]) h3
      · simp only [selIns, hs, ite_true]
        exact ⟨hw2, h4⟩
    · refine ⟨r2, us, hex, hk1.trans hk2, hpp, ?_, ?_⟩
      · simp only [kernelArgs, hs, Bool.false_eq_true, ite_false, List.nil_append]; exact h3
      · simp only [selIns, hs, Bool.false_eq_true, ite_false, List.nil_append]; exact h4

def KIn.isBuf : KIn → Bool
  | .word _ => false
  | .buf _ => true

/-- **At most one buffer among the inputs**: no two overlap. -/
theorem kSep_of_one : ∀ {is : List KIn} {vs : List RuntimeValue}, is.countP KIn.isBuf ≤ 1 → KSep is vs
  | [], _, _ => .nil
  | _ :: _, [], _ => .nil
  | .word _ :: is, _ :: vs, h => List.pairwise_cons.mpr ⟨fun _ _ => trivial, kSep_of_one (by
      rwa [List.countP_cons_of_neg (by simp [KIn.isBuf])] at h)⟩
  | .buf ws :: is, v :: vs, h => by
    rw [List.countP_cons_of_pos rfl] at h
    refine List.pairwise_cons.mpr ⟨fun p hp => ?_, kSep_of_one (by omega)⟩
    obtain ⟨i, u⟩ := p
    cases i with
    | word w => trivial
    | buf ws' =>
      have := List.countP_pos_iff.mpr ⟨_, (List.of_mem_zip hp).1, (rfl : (KIn.buf ws').isBuf = true)⟩
      omega

theorem selIns_bufs (sel : Nat → WTy → Bool) : ∀ (ts : List WTy) (i : Nat) (x : StubArgs ts),
    (selIns sel ts i x).countP KIn.isBuf = selArrs sel ts i
  | [], _, _ => rfl
  | t :: ts, i, x => by
    rw [selIns, selArrs, List.countP_append, selIns_bufs sel ts (i + 1) x.2]
    congr 1
    by_cases hs : sel i t = true
    · cases t <;> simp [hs, WTy.kin, WTy.isArr, KIn.isBuf]
    · simp [hs]

/-- A buffer among the inputs starts at `lo` or later. -/
def From (lo : Nat) : KIn × RuntimeValue → Prop
  | (.buf ws, v) => ∃ a, v = argPtr a ∧ lo ≤ a ∧ a + 8 * ws.length < 2 ^ 64
  | (.word _, _) => True

theorem From.mono {lo lo' : Nat} (hl : lo' ≤ lo) : ∀ {p : KIn × RuntimeValue}, From lo p → From lo' p
  | (.buf _, _), ⟨a, h1, h2, h3⟩ => ⟨a, h1, by omega, h3⟩
  | (.word _, _), _ => trivial

/-- **The operands in copies**: the arguments with a number in `bs`, each array by its copy in the buffer at
    `t`, where the words of the arguments from `i` start at the word `k`. They are apart from each other and
    from every range that is apart from the buffer. -/
theorem split_run {m : MemoryState} {dst len t N : Nat} (hh : HeapHolds m t (8 * N))
    (hap : Apart t (8 * N) dst len) (bs : Nat → Bool) :
    ∀ (ts : List WTy) (i k : Nat) (x : StubArgs ts) (args : List RuntimeValue) (r : Regs),
      ArgsIn m dst len ts x args → RegsArgs r i args → r (rg .t 0) = some (argPtr t) →
      k + selLen bs ts i ≤ N → FlatAt m (t + 8 * k) (selWords bs ts i x) →
      ∃ r' vs, execOps T call (splitOps bs ts i k) (r, m) = .ok (r', m) ∧ Keep opQ r r' ∧
        (∀ q j, j < i → r' (rg q j) = r (rg q j)) ∧
        (kernelArgs (fun i _ => bs i) ts i).mapM (fun a => r' a.1) = some vs ∧
        KInsAt m dst len (selIns (fun i _ => bs i) ts i (clampArgs ts x)) vs ∧
        KSep (selIns (fun i _ => bs i) ts i (clampArgs ts x)) vs ∧
        ∀ p ∈ (selIns (fun i _ => bs i) ts i (clampArgs ts x)).zip vs, From (t + 8 * k) p
  | [], _, _, _, _, r, _, _, _, _, _ =>
    ⟨r, [], rfl, .refl _ _, fun _ _ _ => rfl, rfl, trivial, .nil, by simp [selIns]⟩
  | _ :: _, _, _, _, [], _, h, _, _, _, _ => h.elim
  | ty :: ts, i, k, x, v :: vs, r, hA, hr, ht, hN, hF => by
    rw [selLen] at hN
    have hlt := hh.lt
    by_cases hb : bs i = true
    · simp only [hb, ite_true] at hN
      -- the words of this argument and those of the others
      have hF1 : FlatAt m (t + 8 * k) (ty.words x.1) := fun j hj => by
        have := hF j (by simp only [selWords, hb, ite_true, List.length_append]; omega)
        simpa only [selWords, hb, ite_true, List.getElem_append_left hj] using this
      have hF2 : FlatAt m (t + 8 * (k + ty.len)) (selWords bs ts (i + 1) x.2) := fun j hj => by
        have := hF (ty.len + j) (by
          simp only [selWords, hb, ite_true, List.length_append, WTy.words_length]; omega)
        simp only [selWords, hb, ite_true] at this
        rw [List.getElem_append_right (by rw [WTy.words_length]; omega)] at this
        simp only [WTy.words_length, Nat.add_sub_cancel_left] at this
        rwa [show t + 8 * (k + ty.len) + 8 * j = t + 8 * k + 8 * (ty.len + j) by omega]
      obtain ⟨r1, h1, hk1, hp1, w, hw1, hw2, hw3⟩ : ∃ r1, execOps T call
          (argOps (rg .t 0) (8 * k) i ty) (r, m) =
            .ok (r1, m) ∧ Keep opQ r r1 ∧ (∀ q j, j < i → r1 (rg q j) = r (rg q j)) ∧
          ∃ w, r1 (rg ty.kind i) = some w ∧ KInAt m dst len (ty.kin (ty.clamp x.1)) w ∧
            From (t + 8 * k) (ty.kin (ty.clamp x.1), w) ∧
            ∀ p, From (t + 8 * (k + ty.len)) p → KApart (ty.kin (ty.clamp x.1), w) p := by
        cases ty with
        | word => exact ⟨r, rfl, .refl _ _, fun _ _ _ => rfl, v, hr.1, hA.1.1, trivial, fun _ _ => trivial⟩
        | count b =>
          have hv : v = argWord (UInt64.toNat x.1) := hA.1.1
          obtain ⟨r1, h1, h2, h3, h4⟩ := clamp_run (T := T) (call := call) (b := b) (m := m) (hv ▸ hr.1)
          exact ⟨r1, h1, h2, h3, _, h4, rfl, trivial, fun _ _ => trivial⟩
        | arr nm n =>
          have hlen : (Vector.toList x.1).length = n := Vector.length_toList (xs := x.1)
          have hlen' : (Vector.toList ((WTy.arr nm n).clamp x.1)).length = n := hlen
          simp only [WTy.len] at hN
          refine ⟨r.set (rg .p i) (argPtr (t + 8 * k)), ?_, (Keep.refl _ r).set (by simp) _ _, fun q j hj => ?_,
            argPtr (t + 8 * k), ?_, ⟨t + 8 * k, rfl, hh.sub (by omega) (by rw [hlen']; omega), hF1, ?_⟩,
            ⟨t + 8 * k, rfl, Nat.le_refl _, by rw [hlen']; omega⟩, fun p hp => ?_⟩
          · rw [argOps, execOps_cons, gep_rg ht (by omega), Interp.bind_ok, execOps_nil]
          · rw [set_rg, ite_eq_right fun h => by omega]
          · rw [WTy.kind, set_rg, ite_eq_left ⟨rfl, rfl⟩]
          · unfold Apart at *; rw [hlen']; omega
          · obtain ⟨q, u⟩ := p
            cases q with
            | word _ => trivial
            | buf ws =>
              obtain ⟨b, rfl, hb1, hb2⟩ := hp
              refine ⟨t + 8 * k, b, rfl, rfl, by rw [hlen']; omega, hb2, .inl ?_⟩
              simp only [WTy.len] at hb1
              rw [hlen']; omega
      obtain ⟨r2, us, h2, hk2, hp2, h3, h4, h5, h6⟩ := split_run hh hap bs ts (i + 1) (k + ty.len) x.2 vs r1
        hA.2 (hr.2.keep hk1 (by simp)) ((hk1 .t 0 (by simp)).trans ht) (by omega) hF2
      refine ⟨r2, w :: us, by simp only [splitOps, hb, ite_true]; rw [execOps_append, h1, Interp.bind_ok, h2],
        hk1.trans hk2, fun q j hj => (hp2 q j (by omega)).trans (hp1 q j hj), ?_, ?_, ?_, ?_⟩
      · simp only [kernelArgs, hb, ite_true]
        exact mapM_append_some (us := [w]) (by simp [hp2 ty.kind i (by omega), hw1]) h3
      · simp only [selIns, hb, ite_true]
        exact ⟨hw2, h4⟩
      · simp only [selIns, hb, ite_true, KSep, List.singleton_append, List.zip_cons_cons]
        exact List.pairwise_cons.mpr ⟨fun p hp => hw3.2 p (h6 p hp), h5⟩
      · simp only [selIns, hb, ite_true, List.singleton_append, List.zip_cons_cons]
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hw3.1
        · exact (h6 p hp).mono (by omega)
    · simp only [hb, Bool.false_eq_true, ite_false, Nat.zero_add] at hN
      obtain ⟨r2, us, h2, hk2, hp2, h3, h4, h5, h6⟩ := split_run hh hap bs ts (i + 1) k x.2 vs r hA.2 hr.2 ht hN
        (by simpa only [selWords, hb, Bool.false_eq_true, ite_false, List.nil_append] using hF)
      refine ⟨r2, us, by simpa only [splitOps, hb, Bool.false_eq_true, ite_false, List.nil_append,
        Nat.add_zero] using h2, hk2, fun q j hj => hp2 q j (by omega), ?_, ?_, ?_, ?_⟩ <;>
        simpa only [kernelArgs, selIns, hb, Bool.false_eq_true, ite_false, List.nil_append]

/-! ## Allocation -/

theorem Room.congr {m m' : MemoryState} {k : Nat} (h : Room m k) (ho : m'.objects = m.objects)
    (hl : m'.heapLimit = m.heapLimit) : Room m' k := by
  unfold Room MemoryState.nextBase at *; rw [ho, hl]; exact h

theorem Space.congr {sp : Nat} {fr : KFrame} {m m' : MemoryState} {k : Nat} (h : Space sp fr m k)
    (ho : m'.objects = m.objects) (hl : m'.heapLimit = m.heapLimit) : Space sp fr m' k :=
  ⟨h.heap.congr ho hl, ⟨h.stack.1, h.stack.2.1, h.stack.2.2.1, by rw [ho]; exact h.stack.2.2.2⟩, by
    have := h.apart; unfold MemoryState.nextBase at *; rw [ho]; exact this⟩

/-- **`pg_alloc`**: it fails only without room, and it gives a new object, the last one, outside the stack of
    the kernel. -/
theorem alloc_run {P : Prop} {sp : Nat} {fr : KFrame} {m₀ m : MemoryState} {L : List Nat} (hr : Own m₀ m L)
    {n k : Nat} (h : n < 2 ^ 64) (hroom : P → Space sp fr m (n + 16 + k)) :
    OkIf P (pgAlloc #[argWord n] m) fun r => Own m₀ r.1 (m.objects.size :: L) ∧
      Own m r.1 [m.objects.size] ∧ r.1.objects.size = m.objects.size + 1 ∧ (P → Space sp fr r.1 k) ∧
      ∃ a, r.2 = #[argPtr a] ∧ a % 16 = 0 ∧ 65536 ≤ a ∧ ObjAt r.1 m.objects.size a n := by
  have hw : (⟨BitVec.ofNat 64 n⟩ : UInt64).toNat = n := Mpn.word_toNat h
  have e : pgAlloc #[argWord n] m = (m.alloc ⟨BitVec.ofNat 64 n⟩ none >>= fun r =>
      .ok (r.1, #[RuntimeValue.addr (.val r.2)])) := rfl
  rw [e]
  cases ha : m.alloc ⟨BitVec.ofNat 64 n⟩ none with
  | ub e => exact absurd ha (alloc_ne_ub _ _ _ _)
  | fail e =>
    refine .inl ⟨fun hp => ?_, e, rfl⟩
    obtain ⟨h1, h2⟩ := (hroom hp).heap
    obtain ⟨m', p, h3, -⟩ := Mpn.alloc_room h (by omega) (by omega : m.nextBase + n + 1 ≤ m.heapLimit)
    have : (UInt64.ofNat n) = ⟨BitVec.ofNat 64 n⟩ := rfl
    rw [this, ha] at h3; cases h3
  | ok r =>
    obtain ⟨m', p⟩ := r
    have hA := allocAt_of_alloc ha
    obtain ⟨h1, -, -, h16, h64⟩ := alloc_ok ha
    obtain ⟨h3, -, ho⟩ := (PureVeir.Proof.RcBig.MpnG.RtAlloc.refl hr.heap).alloc ha
    rw [hw] at hA ho
    have hnew : Own m m' [m.objects.size] := by
      have key : ∀ (i : Nat) (o : MemoryObject), m'.objects[i]? = some o → m.objects.size ≤ i →
          (o.frame = none ∧ (o.live = true → i ∈ [m.objects.size])) ∧ o.base.toNat % 8 = 0 := by
        intro i o hi hl
        have h5 := (Array.getElem?_eq_some_iff.mp hi).1
        rw [hA.1] at hi h5
        simp only [Array.size_push] at h5
        obtain rfl : i = m.objects.size := by omega
        simp only [Array.getElem?_push_size, Option.some.injEq] at hi
        subst hi; exact ⟨⟨rfl, fun _ => by simp⟩, hA.2.2.2.1⟩
      exact ⟨h3, fun i o hi hl => (key i o hi hl).1, fun i o hi hl => (key i o hi hl).2⟩
    refine .inr ⟨_, rfl, (hr.trans hnew).sub (fun k hk => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; exact hk.symm),
      hnew, by rw [h1]; simp, fun hp => ?_, p.address.toNat, by simp [argPtr, Mpn.ptrAt_self], h16, h64, ho⟩
    obtain ⟨⟨h5, h6⟩, ⟨s1, s2, s0, s3⟩, s4⟩ := hroom hp
    obtain ⟨m2, p2, h7, h8, h9⟩ :=
      Mpn.alloc_room h (by omega) (by omega : m.nextBase + n + 1 ≤ m.heapLimit)
    have : (UInt64.ofNat n) = ⟨BitVec.ofNat 64 n⟩ := rfl
    rw [this, ha] at h7; cases h7
    have hnb : p.address.toNat = m.nextBase := (MemoryState.alloc_spec ha).2.1
    have hge : m.nextBase ≤ m'.nextBase := by rw [h1]; exact nextBase_push m _
    refine ⟨⟨show m'.nextBase + k ≤ _ by omega, show m'.nextBase + k ≤ m'.heapLimit by omega⟩,
      ⟨s1, s2, s0, fun r hr o ho hl => ?_⟩, fun r hr => ?_⟩
    · have := s4 r hr
      rw [hA.1] at ho
      rcases Array.mem_push.mp ho with ho | rfl
      · exact s3 r hr o ho hl
      · show p.address.toNat + n ≤ _ ∨ _ ≤ p.address.toNat; omega
    · have := s4 r hr
      show m'.nextBase + k ≤ _ ∨ _ ≤ m'.nextBase; omega

end PureVeir.Proof.Prim
