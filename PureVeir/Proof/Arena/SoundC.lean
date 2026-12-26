module

public import PureVeir.Proof.Arena.SoundB
public import PureVeir.Proof.ScalarLoad
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Soundness of the check: loads

`Sim.base`: an address that `ASt.base` accepts is of the equal kind, or it is `base + o` for a cell.
`Sim.hit`: if every world allows an access at `base + o`, it lies in the live cell. `load_sound`.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- The types of the loads. -/
structure TyOK (T : MTy → TypeAttr) : Prop where
  ptr : ∃ pa, (T .ptr).val = .llvmPointerType pa
  int : ∀ w, (w = 8 ∨ w = 16 ∨ w = 32) → ∃ sg, (T (.i w)).val = .integerType ⟨w, sg⟩

variable [NumB] {X : Ctx} {s s' : ASt} {T : MTy → TypeAttr} {cM : W → CallOracle} {cA : CallOracle}

/-- The address `base + o` of a cell, in the worlds and in the arena. -/
def AtC (c : Cell) (o : Nat) (v : W → RuntimeValue) (u : RuntimeValue) : Prop :=
  (∀ i, v i = .addr (.val (ptrAt (c.base i + o)))) ∧ u = .addr (.val (ptrAt (c.y + o)))

theorem gepV_ptrAt (a o : Nat) : gepV (.addr (.val (ptrAt a))) o = .addr (.val (ptrAt (a + o))) := by
  simp only [gepV, gepSem_nat]
  congr 2
  simp only [ptrAt]; congr 1; apply UInt64.toNat_inj.1; simp

/-- **The address in the register `p`.** -/
theorem Sim.base (h : Sim X s) {p b : String} {lo hi : Nat} {al : Bool} (hb : s.base p = some (b, lo, hi, al))
    {kb : AV} (hk : s.get b = some kb) (hkb : kb = .hv ∨ kb = .sp) :
    ∃ v u, X.RV p v u ∧ (CA v u ∨ ∃ o c, lo ≤ o ∧ o ≤ hi ∧ (al = true → o % 8 = 0) ∧ c ∈ X.H ∧ X.IsB b c ∧
      X.ρ b = some (.addr (.val (ptrAt c.y))) ∧ (kb = .hv → c.fr = none) ∧ (kb = .sp → c.fr ≠ none) ∧
      AtC c o v u) := by
  obtain ⟨v, u, h1, h2⟩ := h.get hk
  have hB : CA v u ∨ ∃ c ∈ X.H, (kb = .hv → c.fr = none) ∧ (kb = .sp → c.fr ≠ none) ∧
      (∀ i, v i = .addr (.val (ptrAt (c.base i)))) ∧ u = .addr (.val (ptrAt c.y)) := by
    rcases hkb with rfl | rfl
    · rcases h2 with h2 | ⟨c, h3, h4, h5, h6⟩
      · exact .inl h2
      · exact .inr ⟨c, h3, fun _ => h4, fun h => (by cases h), h5, h6⟩
    · obtain ⟨c, h3, h4, h5, h6⟩ := h2
      exact .inr ⟨c, h3, fun h => (by cases h), fun _ => h4, h5, h6⟩
  have h0 : ∀ q, q = p → s.get p = some kb → b = p → lo = 0 → hi = 0 → ∃ v u, X.RV p v u ∧ (CA v u ∨
      ∃ o c, lo ≤ o ∧ o ≤ hi ∧ (al = true → o % 8 = 0) ∧ c ∈ X.H ∧ X.IsB b c ∧
      X.ρ b = some (.addr (.val (ptrAt c.y))) ∧ (kb = .hv → c.fr = none) ∧ (kb = .sp → c.fr ≠ none) ∧
      AtC c o v u) := by
    rintro _ - hp rfl rfl rfl
    refine ⟨v, u, h1, hB.imp id ?_⟩
    rintro ⟨c, h3, h4, h4', h5, h6⟩
    exact ⟨0, c, Nat.le_refl _, Nat.le_refl _, fun _ => rfl, h3, fun i => by rw [h1.1, h5], by rw [h1.2, h6],
      h4, h4', h5, h6⟩
  unfold ASt.base at hb
  split at hb
  · rename_i hp; cases hb; exact h0 _ rfl hk rfl rfl rfl
  · rename_i hp; cases hb; exact h0 _ rfl hk rfl rfl rfl
  · rename_i b' lo' hi' al' hp
    cases hb
    obtain ⟨v1, u1, h3, h4⟩ := h.get hp
    refine ⟨v1, u1, h3, ?_⟩
    rcases h4 with h4 | ⟨o, h5, h6, h7, v2, u2, h8, -, h9, h10⟩
    · exact .inl h4
    obtain ⟨rfl, rfl⟩ := h1.uniq h8
    rcases hB with hB | ⟨c, h11, h12, h12', h13, h14⟩
    · left
      obtain rfl : v1 = fun i => gepV (v i) o := funext h9
      rw [h10]; exact hB.gepV o
    · right
      exact ⟨o, c, h5, h6, h7, h11, fun i => by rw [h1.1, h13], by rw [h1.2, h14], h12, h12',
        fun i => by rw [h9, h13, gepV_ptrAt], by rw [h10, h14, gepV_ptrAt]⟩
  · cases hb

/-- **An access that every world allows** through an address of the cell `c`. -/
theorem Sim.hit (h : Sim X s) {c : Cell} (hc : c ∈ X.H) {o k : Nat} (ho : o < 2 ^ 64) (hk : 0 < k)
    (hk' : k < 2 ^ 64) (ha : ∀ i, (X.M i).checkAccess (ptrAt (c.base i + o)) (UInt64.ofNat k) = .ok ()) :
    c ∈ X.L ∧ o + k ≤ c.n := by
  have hkn : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' hk'
  refine hit_cell h.mr.st.geo h.mr.st.sub hc ho hk fun i => ?_
  have := inW_of_check h.mr.st.geo h.mr.st.sub (h.mr.st.live i)
    (fun h0 => by rw [h0] at hkn; simp at hkn; omega) (ha i)
  rw [hkn] at this
  simpa [ptrAt] using this

/-- No access through an address of the equal kind is allowed in every world. -/
theorem Sim.noHit (h : Sim X s) {q : Pointer} {k : Nat} (hk : 0 < k) (hk' : k < 2 ^ 64)
    (ha : ∀ i, (X.M i).checkAccess q (UInt64.ofNat k) = .ok ()) : False := by
  have hkn : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' hk'
  refine hit_clean h.mr.st.geo h.mr.st.sub (a := q.address.toNat) hk fun i => ?_
  have := inW_of_check h.mr.st.geo h.mr.st.sub (h.mr.st.live i)
    (fun h0 => by rw [h0] at hkn; simp at hkn; omega) (ha i)
  rwa [hkn] at this

/-- Two live heap cells with the same bases are the same. -/
theorem Ctx.IsB.uniq (h : MR X.lo X.hi (fun s => X.Comp s = true) X.H X.L X.M X.m X.pd) {r : String} {c c' : Cell}
    (hc : c ∈ X.H) (hc' : c' ∈ X.H) (h1 : X.IsB r c) (h2 : X.IsB r c') : c = c' := by
  refine Classical.byContradiction fun hne => ?_
  have h3 := h1 none
  rw [h2 none] at h3
  simp only [Option.some.injEq, RuntimeValue.addr.injEq, LLVM.Ptr.val.injEq] at h3
  have h4 := base_disj h.st.geo hc hc' hne none
  have h5 := Cell.base_lt h.st.geo hc none
  have h6 := Cell.base_lt h.st.geo hc' none
  have h7 := congrArg (fun p : Pointer => p.address.toNat) h3
  simp only [ptrAt] at h7
  rw [UInt64.toNat_ofNat_of_lt' (show c'.base none < 2 ^ 64 by omega),
    UInt64.toNat_ofNat_of_lt' (show c.base none < 2 ^ 64 by omega)] at h7
  omega

/-! ## Loads -/

theorem check_cases (m : MemoryState) (p : Pointer) (k : UInt64) :
    m.checkAccess p k = .ok () ∨ m.checkAccess p k = .ub none := by
  unfold MemoryState.checkAccess
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · exact .inr rfl

/-- The bytes of a load. -/
def tyB : MTy → Nat
  | .ptr => 8
  | .i w => w / 8

/-- A load is undefined behaviour, or its range is allowed. -/
theorem llvmLoad_ub (hT : TyOK T) {ty : MTy} (hty : ty = .ptr ∨ ∃ w, ty = .i w ∧ (w = 8 ∨ w = 16 ∨ w = 32))
    (m : MemoryState) (p : Pointer) :
    (∃ e, m.llvmLoad p (T ty) = .ub e) ∨ m.checkAccess p (UInt64.ofNat (tyB ty)) = .ok () := by
  rcases check_cases m p (UInt64.ofNat (tyB ty)) with h | h
  · exact .inr h
  left
  refine ⟨none, ?_⟩
  unfold MemoryState.llvmLoad
  by_cases hn : p = .null
  · simp [hn]
  simp only [hn, ite_false]
  rcases hty with rfl | ⟨w, rfl, hw⟩
  · obtain ⟨pa, hpa⟩ := hT.ptr
    rw [hpa]
    simp only [MemoryState.loadByte, Nat.reduceMod, ne_eq, not_true_eq_false, ite_false, MemoryState.loadPoison]
    rw [show ((64 / 8 : Nat).toUInt64) = UInt64.ofNat (tyB .ptr) from rfl, h]; rfl
  · obtain ⟨sg, hsg⟩ := hT.int w hw
    rw [hsg]
    rcases hw with rfl | rfl | rfl <;> simp only [MemoryState.load]
    · rw [show (1 : UInt64) = UInt64.ofNat (tyB (.i 8)) from rfl, h]; rfl
    · rw [show (2 : UInt64) = UInt64.ofNat (tyB (.i 16)) from rfl, h]; rfl
    · rw [show (4 : UInt64) = UInt64.ofNat (tyB (.i 32)) from rfl, h]; rfl

/-- The base register of a successful load holds the base of a heap cell. -/
theorem Sim.note {r p b : String} {q : Nat × Nat × Bool} {kb : AV} (h : Sim X s') (hb : s.base p = some (b, q))
    (hk : s.get b = some kb) (hB : kb = .hv → b ≠ r → ∃ v u, X.RV b v u ∧ VHeap X.H v u) : Sim X (s'.note s r p) := by
  unfold ASt.note
  rw [hb]
  simp only [hk]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Option.some.injEq, bne_iff_ne] at hc
    refine ⟨h.mr, h.gp, h.env, h.facts, h.pend, h.armed, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hB (of_decide_eq_true hc.1) hc.2
    · exact h.hp x hx
  · exact h

/-- The outcome of a load through a checked address: undefined behaviour in a world, or the values at a place
    in a live cell. -/
theorem load_cases (hT : TyOK T) (h : Sim X s) {r p b : String} {lo hi : Nat} {al : Bool} {ty : MTy}
    (hty : ty = .ptr ∨ ∃ w, ty = .i w ∧ (w = 8 ∨ w = 16 ∨ w = 32)) (hb : s.base p = some (b, lo, hi, al))
    {kb a : AV} (hk : s.get b = some kb) (hkb : kb = .hv ∨ kb = .sp) (hs : s.set r a = some s')
    (key : ∀ o c, (o < 2 ^ 64 → True) → (lo = hi → hi < 2 ^ 64 → o = lo) → (al = true → o % 8 = 0) → c ∈ X.L →
      o + tyB ty ≤ c.n → X.IsB b c → (kb = .hv → c.fr = none) → (kb = .sp → c.fr ≠ none) →
      ∃ v u, (∀ i, (X.M i).llvmLoad (ptrAt (c.base i + o)) (T ty) = .ok (v i)) ∧
        X.m.llvmLoad (ptrAt (c.y + o)) (T ty) = .ok u ∧ AVC X a v u) :
    OpS X (s'.note s r p) (fun i => execOp T (cM i) (.load r ty p) (X.R i, X.M i))
      (execOp T cA (.load r ty p) (X.ρ, X.m)) := by
  have hk0 : 0 < tyB ty := by rcases hty with rfl | ⟨w, rfl, rfl | rfl | rfl⟩ <;> decide
  have hk1 : tyB ty < 2 ^ 64 := by rcases hty with rfl | ⟨w, rfl, rfl | rfl | rfl⟩ <;> decide
  obtain ⟨v, u, h1, h2⟩ := h.base hb hk hkb
  rcases h2 with ⟨x, y, h3, h4, -⟩ | ⟨o, c, h3, h4, h5, h6, h7, h7', h8, h8', h9, h10⟩
  · cases x with
    | poison => exact .ub ⟨none, none, by simp only [execOp, h1.1, h3]⟩
    | val q =>
      refine Classical.byContradiction fun hno => h.noHit (q := q) hk0 hk1 fun i => ?_
      rcases llvmLoad_ub hT hty (X.M i) q with ⟨e, h5⟩ | h5
      · exact absurd (OpS.ub ⟨i, e, by simp only [execOp, h1.1, h3, h5]; rfl⟩) hno
      · exact h5
  · by_cases hall : ∀ i, (X.M i).checkAccess (ptrAt (c.base i + o)) (UInt64.ofNat (tyB ty)) = .ok ()
    · have e : ∀ a, ptrAt (a + o) = ptrAt (a + o % 2 ^ 64) := fun a => by
        rw [← ptrAt_mod (a + o), ← ptrAt_mod (a + o % 2 ^ 64)]; congr 1; omega
      obtain ⟨hc, hn⟩ := h.hit h6 (o := o % 2 ^ 64) (Nat.mod_lt _ (by decide)) hk0 hk1
        fun i => by rw [← e]; exact hall i
      obtain ⟨v', u', h11, h12, h13⟩ := key (o % 2 ^ 64) c (fun _ => trivial)
        (fun h14 h15 => by rw [Nat.mod_eq_of_lt (by omega)]; omega) (fun h14 => by have := h5 h14; omega)
        hc hn h7 h8 h8'
      refine .inr (.inr (.inr ⟨fun i => ((X.R i).set r (v' i), X.M i), (X.ρ.set r u', X.m), fun i => ?_, ?_,
        X.setR r v' u', ⟨rfl, rfl, rfl, fun _ h => h, .refl _, rfl, rfl⟩,
        (h.set hs h13).note hb hk fun hkv hbr => ⟨_, _, Ctx.RV.setR_ne hbr _ _ ⟨h7, h7'⟩, c, h6, h8 hkv, fun _ => rfl, rfl⟩,
        fun _ => rfl, rfl⟩))
      · show execOp _ _ _ _ = _
        simp only [execOp, h1.1, h9]; rw [e, h11]; rfl
      · simp only [execOp, h1.2, h10]; rw [e, h12]; rfl
    · obtain ⟨i, hi⟩ := Classical.not_forall.1 hall
      rcases llvmLoad_ub hT hty (X.M i) (ptrAt (c.base i + o)) with ⟨e, h11⟩ | h11
      · exact .ub ⟨i, e, by simp only [execOp, h1.1, h9, h11]; rfl⟩
      · exact absurd h11 hi

theorem ofNat_two_pow_inj8 {a : Nat} (ha : a < 256) (h : (BitVec.ofNat 8 a).toNat = 245) : a = 245 := by
  rw [BitVec.toNat_ofNat] at h; omega

/-- The byte that an `i8` load returned. -/
theorem i8_byte {m : MemoryState} {a : Nat} (ha0 : 0 < a) (ha : a < 2 ^ 64) {ty : TypeAttr} {sg : IntegerType.Signedness}
    (hty : ty.val = .integerType ⟨8, sg⟩) (hc : m.checkAccess (ptrAt a) (UInt64.ofNat 1) = .ok ())
    {b : BitVec 8} (hl : m.llvmLoad (ptrAt a) ty = .ok (.int 8 (.val b))) (h245 : b.toNat = 245) :
    m.byte (UInt64.ofNat a) = ⟨245, 0⟩ := by
  have hne := ptrAt_ne ha0 ha
  have e0 : (ptrAt a).address + (0 : Nat).toUInt64 = UInt64.ofNat a := by rw [ptrAt_add']; rfl
  by_cases hp : (m.byte (UInt64.ofNat a)).poison = 0
  · have hz : ∃ x : UInt8, m.byte (UInt64.ofNat a) = ⟨x, 0⟩ :=
      ⟨(m.byte (UInt64.ofNat a)).value, by rw [← hp]⟩
    obtain ⟨x, hx⟩ := hz
    unfold MemoryState.llvmLoad at hl
    simp only [hne, ite_false] at hl
    rw [hty] at hl
    rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl] at hl
    have e1 : (⟨Array.ofFn fun i : Fin (UInt64.ofNat 1).toNat =>
        (m.byte ((ptrAt a).address + i.val.toUInt64)).value⟩ : ByteArray) = ⟨#[x]⟩ := by
      congr 1; apply Array.ext
      · rfl
      · intro i h1 h2
        have : i = 0 := by simpa using h2
        subst this; simp only [Array.getElem_ofFn]; rw [e0, hx]; rfl
    have e2 : (⟨Array.ofFn fun i : Fin (UInt64.ofNat 1).toNat =>
        (m.byte ((ptrAt a).address + i.val.toUInt64)).poison⟩ : ByteArray) = ⟨#[0]⟩ := by
      congr 1; apply Array.ext
      · rfl
      · intro i h1 h2
        have : i = 0 := by simpa using h2
        subst this; simp only [Array.getElem_ofFn]; rw [e0, hx]; rfl
    have l1 : m.load (ptrAt a) (UInt64.ofNat 1) = .ok ⟨#[x]⟩ := by
      unfold MemoryState.load; rw [hc, e1]; rfl
    have l2 : m.loadPoison (ptrAt a) (UInt64.ofNat 1) = .ok ⟨#[0]⟩ := by
      unfold MemoryState.loadPoison; rw [hc, e2]; rfl
    have l3 : m.hasPoison (ptrAt a) (UInt64.ofNat 1) = .ok false :=
      MemoryState.hasPoison_of_zero l2 fun j hj => by
        have : j = 0 := Nat.lt_one_iff.1 hj
        subst this; rfl
    rw [l1, l3] at hl
    have hx' : x.toNat = 245 := by
      have hl' : (RuntimeValue.int 8 (.val (BitVec.ofNat 8 x.toNat))) = .int 8 (.val b) := by
        have h0 : (⟨#[x]⟩ : ByteArray)[0]! = x := rfl
        simp only [Interp.bind_ok, Bool.false_eq_true, ite_false, Interp.pure_eq, h0, Interp.ok.injEq] at hl
        exact hl
      simp only [RuntimeValue.int.injEq, heq_eq_eq, true_and, LLVM.Int.val.injEq] at hl'
      rw [← hl'] at h245
      exact ofNat_two_pow_inj8 x.toNat_lt h245
    rw [hx]; congr 1; exact UInt8.toNat_inj.1 hx'
  · have := llvmLoad_int_poison hty (.inl rfl) hne hc (i := 0) (by decide) (by rw [e0]; exact hp)
    rw [this] at hl
    simp at hl

theorem vle_int {w : Nat} {x u : LLVM.Int w} (h : VLe (.int w x) (.int w u)) : x = .poison ∨ u = x := by
  rcases h with h | ⟨w', v, h1, h2⟩ | ⟨p, h1, -⟩
  · simp only [RuntimeValue.int.injEq, heq_eq_eq, true_and] at h; exact .inr h.symm
  · simp only [RuntimeValue.int.injEq] at h1
    obtain ⟨rfl, h1⟩ := h1; exact .inl (eq_of_heq h1)
  · cases h1

/-- An integer load of bytes of the equal kind. -/
theorem load_ci (hT : TyOK T) (h : Sim X s) {c : Cell} (hc : c ∈ X.L) {w o : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32)
    (ho : o + w / 8 ≤ c.n) (hcl : ∀ i, i < w / 8 → CleanB X.M X.m c (o + i)) :
    ∃ v u, (∀ i, (X.M i).llvmLoad (ptrAt (c.base i + o)) (T (.i w)) = .ok (v i)) ∧
        X.m.llvmLoad (ptrAt (c.y + o)) (T (.i w)) = .ok u ∧ CI w v u := by
  obtain ⟨sg, hsg⟩ := hT.int w hw
  obtain ⟨x, u, h1, h2, h3⟩ := load_int_clean (h.mr.acc hc) hsg (by omega) ho hcl
  exact ⟨fun _ => .int w x, _, h1, h2, x, u, fun _ => rfl, rfl, vle_int h3⟩

theorem vle_addr {x u : LLVM.Ptr} (h : VLe (.addr x) (.addr u)) : x = .poison ∨ u = x := by
  rcases h with h | ⟨w', v, h1, -⟩ | ⟨p, h1, h2⟩
  · simp only [RuntimeValue.addr.injEq] at h; exact .inr h.symm
  · cases h1
  · simp only [RuntimeValue.addr.injEq] at h1; exact .inl h1

theorem load_ca (hT : TyOK T) (h : Sim X s) {c : Cell} (hc : c ∈ X.L) {j : Nat} (ho : 8 * j + 8 ≤ c.n)
    (hcl : CleanW X.M X.m c j) :
    ∃ v u, (∀ i, (X.M i).llvmLoad (ptrAt (c.base i + 8 * j)) (T .ptr) = .ok (v i)) ∧
        X.m.llvmLoad (ptrAt (c.y + 8 * j)) (T .ptr) = .ok u ∧ CA v u := by
  obtain ⟨pa, hpa⟩ := hT.ptr
  obtain ⟨x, u, h1, h2, h3⟩ := load_ptr_clean (h.mr.acc hc) hpa ho hcl
  exact ⟨fun _ => .addr x, _, h1, h2, x, u, fun _ => rfl, rfl, vle_addr h3⟩

theorem byte_mod (y : Nat) {i : Nat} (hi : i < 8) :
    UInt8.ofNat (y % 2 ^ 64 / 2 ^ (8 * i)) = UInt8.ofNat (y / 2 ^ (8 * i)) := by
  apply UInt8.toNat_inj.1
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- A pointer load from a word that holds the base of a heap cell, live or not. -/
theorem load_hv (hT : TyOK T) (h : Sim X s) {c t : Cell} (hc : c ∈ X.L) (ht : t ∈ X.H) {j : Nat}
    (hn : 8 * j + 8 ≤ c.n) (hp : PtrTo X.M X.m c t j) :
    (∀ i, (X.M i).llvmLoad (ptrAt (c.base i + 8 * j)) (T .ptr) = .ok (.addr (.val (ptrAt (t.base i))))) ∧
      X.m.llvmLoad (ptrAt (c.y + 8 * j)) (T .ptr) = .ok (.addr (.val (ptrAt t.y))) := by
  obtain ⟨pa, hpa⟩ := hT.ptr
  have := load_ptr_to (t := { t with y := t.y % 2 ^ 64 }) (h.mr.acc hc) hpa hn
    (fun i => by
      have := Cell.base_lt h.mr.st.geo ht i
      show t.base i < _; omega) (Nat.mod_lt _ (by decide))
    ⟨hp.1, fun i hi => by rw [hp.2 i hi]; congr 1; exact (byte_mod _ hi).symm⟩
  refine ⟨this.1, ?_⟩
  rw [this.2]; simp only [ptrAt_mod]

/-- **Loads are sound.** -/
theorem load_sound (hT : TyOK T) (h : Sim X s) {r p : String} {ty : MTy} {sig : Sig}
    (hs : stOp sig X.Comp s (.load r ty p) = some s') (hN : NOpt (opN X.ap s (.load r ty p))) :
    OpS X s' (fun i => execOp T (cM i) (.load r ty p) (X.R i, X.M i))
      (execOp T cA (.load r ty p) (X.ρ, X.m)) := by
  have hN : NumB.k = none ∨ X.ap = true ∨ avLoad s ty p ≠ some .fn := hN.imp id fun h => by
    simpa only [opN, Bool.or_eq_true, bne_iff_ne] using h
  simp only [stOp, avLoad, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
  obtain ⟨a, ⟨⟨b, lo, hi, al⟩, hb, kb, hk, ha⟩, s1, hs, rfl⟩ := hs
  have hav : avLoad s ty p = some a := by
    simp only [avLoad, Option.bind_eq_bind, Option.bind_eq_some_iff]
    exact ⟨_, hb, kb, hk, ha⟩
  cases ty with
  | ptr =>
    simp only at ha
    split at ha
    · cases ha
    rename_i hal
    have hal : al = true := by simpa using hal
    split at ha
    · rename_i hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hf⟩ := hf
      cases ha
      refine load_cases hT h (.inl rfl) hb hk (.inl rfl) hs fun o c _ ho _ hc hn hB h1 _ => ?_
      obtain rfl := ho rfl (by decide)
      obtain ⟨hw0, hw⟩ : (X.ap = true → c.num = false) ∧ CloW (fun s => X.Comp s = true) X.M X.m c :=
        h.facts _ (List.contains_iff_mem.1 hf) c hc (h1 rfl) hB
      have hnum : c.num = false := by
        rcases hN with hN | hN | hN
        · exact h.mr.st.geo.old hN c (h.mr.st.sub c hc)
        · exact hw0 hN
        · exact absurd hav hN
      have hn' : 16 ≤ c.n := hn
      obtain ⟨v, u, h2, h3, h4⟩ := load_ca hT h hc (j := 1) (by omega) (hw.w1 hn')
      refine ⟨v, u, h2, h3, h4, fun q hq => ?_⟩
      have hA := h.mr.acc hc
      obtain ⟨pa, hpa⟩ := hT.ptr
      rcases hw.fn hnum hn' with ⟨i, hi, h5⟩ | ⟨g, q', h5, h6, h7⟩
      · have := llvmLoad_ptr_poison (m := X.M none) hpa (p := ptrAt (c.base none + 8))
          (by have := hA.posb none; exact ptrAt_ne (by omega) (by omega)) (hA.checkM (k := 8) hn (by decide) none) hi
          (by rw [ptrAt_add', Nat.add_assoc]; exact h5 none)
        have h8 := h2 none
        rw [show 8 * 1 = 8 from rfl, this, hq none] at h8
        cases h8
      · refine ⟨g, h5, ?_⟩
        have h8 := h2 none
        have hb0 := hA.posb none
        rw [show 8 * 1 = 8 from rfl, llvmLoad_ptr_bytes q'.address.toNat_lt (by omega)
          ((hA.model none).sub (by omega) (by omega))
          (fun i hi => by rw [Nat.add_assoc]; exact h7 i hi none) hpa, hq none] at h8
        simp only [Interp.ok.injEq, RuntimeValue.addr.injEq, LLVM.Ptr.val.injEq] at h8
        rw [h6, ← h8]
        congr 1
        cases q'; simp [ptrAt]
    · split at ha
      · rename_i hkb
        cases ha
        refine load_cases hT h (.inl rfl) hb hk (by simpa using hkb) hs fun o c _ _ ho hc hn hB _ _ => ?_
        have ho := ho hal
        obtain ⟨j, rfl⟩ : ∃ j, o = 8 * j := ⟨o / 8, by omega⟩
        rcases h.mr.wr c hc j hn with h1 | ⟨t, ht, hf, h1⟩
        · obtain ⟨v, u, h2, h3, h4⟩ := load_ca hT h hc hn h1
          exact ⟨v, u, h2, h3, .inl h4⟩
        · obtain ⟨h2, h3⟩ := load_hv hT h hc ht hn h1
          exact ⟨_, _, h2, h3, .inr ⟨t, ht, hf, fun _ => rfl, rfl⟩⟩
      · cases ha
  | i w =>
    simp only at ha
    split at ha
    case isFalse => cases ha
    rename_i hc0
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc0
    obtain ⟨⟨rfl, rfl⟩, hw⟩ := hc0
    have hw : w = 8 ∨ w = 16 ∨ w = 32 := by omega
    have hty : (MTy.i w) = .ptr ∨ ∃ w', MTy.i w = .i w' ∧ (w' = 8 ∨ w' = 16 ∨ w' = 32) := .inr ⟨w, rfl, hw⟩
    split at ha
    · rename_i hc1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
      obtain ⟨rfl, rfl⟩ := hc1
      cases ha
      refine load_cases hT h hty hb hk (.inl rfl) hs fun o c _ ho _ hc hn hB h1 _ => ?_
      obtain rfl := ho rfl (by decide)
      have hn' : 7 + 1 ≤ c.n := hn
      obtain ⟨v, u, h2, h3, h4⟩ := load_ci hT h hc hw (o := 7) hn' fun i hi =>
        (Nat.zero_add (7 + i)) ▸ h.mr.w0 c hc (h1 rfl) (7 + i) (by omega)
      refine ⟨v, u, h2, h3, h4, fun bb hbb h245 c' hc' _ hB' i => ?_⟩
      obtain rfl := Ctx.IsB.uniq h.mr (h.mr.st.sub _ hc') (h.mr.st.sub _ hc) hB' hB
      have hA := h.mr.acc hc
      obtain ⟨sg, hsg⟩ := hT.int 8 (.inl rfl)
      have := hA.posb i
      exact i8_byte (by omega) (by omega) hsg (hA.checkM (k := 1) hn' (by decide) i) (by rw [h2, hbb]) h245
    · split at ha
      · rename_i hl
        cases ha
        refine load_cases hT h hty hb hk (.inl rfl) hs fun o c _ ho _ hc hn hB h1 _ => ?_
        obtain rfl := ho rfl (by omega)
        exact load_ci hT h hc hw hn fun i hi =>
          (Nat.zero_add (o + i)) ▸ h.mr.w0 c hc (h1 rfl) (o + i) (by omega)
      · split at ha
        · rename_i hl
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
          obtain ⟨⟨hl1, hl2⟩, hf⟩ := hl
          cases ha
          refine load_cases hT h hty hb hk (.inl rfl) hs fun o c _ ho _ hc hn hB h1 _ => ?_
          obtain rfl := ho rfl (by omega)
          have hn' : o + w / 8 ≤ c.n := hn
          have hw' : CloW (fun s => X.Comp s = true) X.M X.m c :=
            (h.facts _ (List.contains_iff_mem.1 hf) c hc (h1 rfl) hB).2
          have := h.mr.st.geo.al c (h.mr.st.sub c hc)
          refine load_ci hT h hc hw hn fun i hi => ?_
          have := hw'.w2 (by omega) (o + i - 16) (by omega)
          rwa [show 8 * 2 + (o + i - 16) = o + i by omega] at this
        · cases ha

end PureVeir.Proof.Arena
