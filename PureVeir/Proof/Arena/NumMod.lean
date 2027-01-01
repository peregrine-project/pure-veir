module

public import PureVeir.Proof.Arena.NumFree
public import PureVeir.Proof.RcNumRt.DivMod
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The remainder in the arena simulation

The remainder can return its first argument, with one more in the count of the object (`ModArg`). The model `mMod`
makes the same choice as the code, from the numbers alone. `mod_fun`: the relation is kept.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure
open PureVeir.Proof.Mpn (argPtr toLimbs toLimbs_lval lval Writes)
open PureVeir.Proof.Mpn.Cnt (Own RetN HasCount)
open PureVeir.Proof.RcMain.Free (cntRep)

/-- The remainder of `a` by `b` is the object of `a` itself. -/
def ModArg (a b : Nat) : Prop := 2 ^ 63 ≤ a ∧ (b = 0 ∨ (toLimbs a).length < (toLimbs b).length)

instance (a b : Nat) : Decidable (ModArg a b) := by unfold ModArg; infer_instance

/-- The bytes of a count. -/
def cntB (k i : Nat) : MemoryByte := ⟨UInt8.ofNat (k / 2 ^ (8 * i)), 0⟩

/-- The count at `a` is `k + 1`. -/
def CntIs (m : MemoryState) (a k : Nat) : Prop := BytesVal m a 4 (k + 1)

/-- The arguments of the remainder: two numbers `a`, `b`, and `k + 1` is the count of `a` if that is an object. -/
def IsMod (args : Array RuntimeValue) (m : MemoryState) (x : Pointer × Nat × Nat × Nat) : Prop :=
  ∃ q : Pointer, args = #[.addr (.val x.1), .addr (.val q)] ∧ MArg m x.1.address.toNat x.2.1 ∧
    MArg m q.address.toNat x.2.2.1 ∧ (2 ^ 63 ≤ x.2.1 → CntIs m x.1.address.toNat x.2.2.2)

open Classical in
/-- **The remainder of the model runtime.** -/
noncomputable def mMod (w : W) : AllocFn := fun args m =>
  if h : ∃ x, IsMod args m x then
    let x := Classical.choose h
    if ModArg x.2.1 x.2.2.1 then
      -- as the code: the call fails where there is no room for one more reference
      if x.2.2.2 + 2 < 2 ^ 32 then .ok (putB m x.1.address.toNat (cntB (x.2.2.2 + 2)) 4, #[.addr (.val x.1)])
      else .fail none
    else mRes w (x.2.1 % x.2.2.1) m
  else .ub none

/-- The argument `p` is returned with one more in its count; nothing else changes. -/
def IncAt (m : MemoryState) (p : Pointer) (r : MemoryState × Array RuntimeValue) : Prop :=
  r.2 = #[.addr (.val p)] ∧ Writes m r.1 p.address.toNat 4 ∧
    ∃ k, BytesVal m p.address.toNat 4 (k + 1) ∧ BytesVal r.1 p.address.toNat 4 (k + 2)

/-- The contract of the runtime's remainder in the arena run. -/
def RtMod (G : AllocFn) : Prop :=
  ∀ (m : MemoryState) (p q : Pointer) (a b : Nat), NatObj cntRep m p.address.toNat a →
    NatObj cntRep m q.address.toNat b → HasCount m p.address.toNat →
    OkOrFail (G #[.addr (.val p), .addr (.val q)] m) fun r =>
      (RetN m (a % b) r ∧ ¬ ModArg a b) ∨ (IncAt m p r ∧ ModArg a b)

variable [NumB] {lo hi : Nat} {H L : List Cell} {M M' : W → MemoryState} {m m' : MemoryState}

/-- **One more in the count of a number object**, in all worlds and in the arena. -/
theorem MR.incr {Comp : ByteArray → Prop} (h : MR lo hi Comp H L M m none) {c : Cell} {n k : Nat}
    (hc : NumCell H L M m c n) (hk2 : k + 2 < 2 ^ 32) (hA : Writes m m' c.y 4) (hv : BytesVal m' c.y 4 (k + 2)) :
    MR lo hi Comp H L (fun w => putB (M w) (c.base w) (cntB (k + 2)) 4) m' none := by
  have hsz := hc.size
  have hb := fun w => Cell.base_lt h.st.geo hc.memH w
  have hsM : ∀ w, SameOutside (M w) (putB (M w) (c.base w) (cntB (k + 2)) 4) (c.base w + 0) 4 := fun w =>
    putB_same _ _ _ _ (by have := hb w; omega)
  have hsA : SameOutside m m' (c.y + 0) 4 := ⟨hA.objects, hA.globals, hA.bytes⟩
  have hyl := (h.acc hc.memL).posy.2
  have hbl := fun w => ((h.acc hc.memL).posb w).2
  have cl0 : CleanW (fun w => putB (M w) (c.base w) (cntB (k + 2)) 4) m' c 0 := by
    intro i hi
    by_cases hi4 : i < 4
    · refine ⟨cntB (k + 2) i, fun w => ?_, fun _ => ?_⟩
      · rw [Nat.mul_zero, Nat.zero_add]
        exact putB_get _ _ _ _ (by have := hb w; omega) i hi4
      · rw [Nat.mul_zero, Nat.zero_add]; exact BytesVal.byte hv hi4
    · refine (h.w0 c hc.memL hc.fr i hi).same ⟨fun w => ?_, ?_⟩
      · exact (hsM w).bytes _ (by have := hbl w; omega) (by omega)
      · exact hsA.bytes _ (by omega) (by omega)
  refine h.write hc.memL (off := 0) (k := 4) (by omega) hsM (fun w => putB_limit _ _ _ _) (fun w => putB_depth _ _ _ _)
    hsA hA.depth (fun j _ h1 h2 => ?_) (fun _ _ _ => cl0) (fun _ _ => ⟨fun hN => ?_, fun htag => ?_⟩)
    (fun _ _ h => h) (fun _ _ j _ h1 h2 => ?_)
  · obtain rfl : j = 0 := by omega
    exact .inl cl0
  · rw [hc.num] at hN; cases hN
  · have hs : ∀ i, i < c.n → 4 ≤ i → SameB M (fun w => putB (M w) (c.base w) (cntB (k + 2)) 4) m m' c i :=
      fun i hi h4 => ⟨fun w => (hsM w).bytes _ (by have := hbl w; omega) (by omega),
        hsA.bytes _ (by omega) (by omega)⟩
    refine ((h.hd c hc.memL hc.fr (by simp)).clo fun w => ?_).same (fun i h1 h2 _ => hs i h2 (by omega))
      (pointerToGlobal_congr hA.globals fun s i _ => by rw [hA.objects])
    rw [← (hs 7 (by omega) (by omega)).1 w]; exact htag w
  · obtain rfl : j = 0 := by omega
    exact .inl cl0

/-- **The remainder** keeps the relation. -/
theorem mod_fun {Comp : ByteArray → Bool} (hk : NumB.k ≠ none) {G : AllocFn} (hG : RtMod G) :
    FunR lo hi Comp [.ptr, .ptr] .ptr mMod G := by
  intro H L M m hm vs us hv
  by_cases hR : ∀ w, ∃ x, IsMod (vs w).toArray (M w) x
  · have hs := fun w => Classical.choose_spec (hR w)
    obtain ⟨x, hx⟩ : ∃ x : W → Pointer × Nat × Nat × Nat, x = fun w => Classical.choose (hR w) := ⟨_, rfl⟩
    have hs : ∀ w, IsMod (vs w).toArray (M w) (x w) := fun w => by rw [hx]; exact hs w
    obtain ⟨v, v', u, u', h1, h2, hvs, rfl⟩ := two_args hv
    have hs' : ∀ w, ∃ q' : Pointer, (v w = .addr (.val (x w).1) ∧ v' w = .addr (.val q')) ∧
        MArg (M w) (x w).1.address.toNat (x w).2.1 ∧ MArg (M w) q'.address.toNat (x w).2.2.1 ∧
          (2 ^ 63 ≤ (x w).2.1 → CntIs (M w) (x w).1.address.toNat (x w).2.2.2) := fun w => by
      obtain ⟨q', h3, h4⟩ := hs w
      rw [hvs w] at h3
      exact ⟨q', by simpa using h3, h4⟩
    obtain ⟨q', hq⟩ : ∃ q' : W → Pointer, ∀ w, (v w = .addr (.val (x w).1) ∧ v' w = .addr (.val (q' w))) ∧
        MArg (M w) (x w).1.address.toNat (x w).2.1 ∧ MArg (M w) (q' w).address.toNat (x w).2.2.1 ∧
          (2 ^ 63 ≤ (x w).2.1 → CntIs (M w) (x w).1.address.toNat (x w).2.2.2) :=
      ⟨fun w => Classical.choose (hs' w), fun w => Classical.choose_spec (hs' w)⟩
    obtain ⟨a, p, rfl, ha, ha', hca⟩ := arg_rel hm.mr h1 (fun w => (hq w).1.1) (fun w => (hq w).2.1)
    obtain ⟨b, q, rfl, hb, hb', -⟩ := arg_rel hm.mr h2 (fun w => (hq w).1.2) (fun w => (hq w).2.2.1)
    -- the count is the same everywhere
    have hcount : ∀ c, NumCell H L M m c a → (∀ w, (x w).1 = ptrAt (c.base w)) → ∀ w,
        (x w).2.2.2 = (x none).2.2.2 ∧ BytesVal m c.y 4 ((x none).2.2.2 + 1) := by
      intro c hc hp
      have had : ∀ w, (x w).1.address.toNat = c.base w := fun w => by
        have := Cell.base_lt hm.mr.st.geo hc.memH w
        rw [hp w]; exact ptrAt_address (by omega)
      have h63 : ∀ w, 2 ^ 63 ≤ (x w).2.1 := fun w => by rw [ha w]; exact (hc.valW none).1
      have hct : ∀ w, BytesVal (M w) (c.base w) 4 ((x w).2.2.2 + 1) := fun w => by
        rw [← had w]; exact (hq w).2.2.2 (h63 w)
      obtain ⟨c1, c2⟩ := clean_val (c := c) (off := 0) (w₀ := none)
        ((hm.mr.w0 c hc.memL hc.fr).sub (off := 0) (k := 4) (by omega) (by omega)) (hct none)
      exact fun w => ⟨by have := bytesVal_unique (hct w) (c1 w); omega, c2⟩
    have hhas : HasCount m p.address.toNat := by
      intro hev
      rcases hca with ⟨h3, -, h4⟩ | ⟨c, hc, hp, rfl⟩
      · rw [h4] at hev; simp only [boxWord] at hev; omega
      · have hy := (hm.mr.numHolds hc.memL hc.fr hc.num).1.lt
        have hb : (x none).2.2.2 + 1 < 2 ^ 32 :=
          ((hq none).2.2.2 (by rw [ha none]; exact (hc.valW none).1)).1
        refine ⟨(x none).2.2.2, ?_, hb⟩
        rw [ptrAt_address (by omega)]
        exact (hcount c hc hp none).2
    have hw : ∀ w, mMod w (vs w).toArray (M w) = if ModArg a b then
        (if (x w).2.2.2 + 2 < 2 ^ 32 then .ok (putB (M w) (x w).1.address.toNat (cntB ((x w).2.2.2 + 2)) 4, #[v w])
          else .fail none) else mRes w (a % b) (M w) := by
      intro w
      simp only [mMod, hR w, dite_true]
      have e : Classical.choose (hR w) = x w := by rw [hx]
      rw [e, ha w, hb w, (hq w).1.1]
    rcases hG m p q a b ha' hb' hhas with ⟨e, h3⟩ | ⟨r, h3, ⟨h4, h5⟩ | ⟨⟨h4, h6, k, h7, h8⟩, h5⟩⟩
    · exact .inl ⟨e, h3⟩
    · exact (mRes_rel hk hm h4).congr (fun w => by rw [hw w, ite_eq_right h5]) h3
    · rcases hca with ⟨h9, -⟩ | ⟨c, hc, hp, rfl⟩
      · have := h5.1; omega
      have hy := (hm.mr.numHolds hc.memL hc.fr hc.num).1.lt
      rw [ptrAt_address (by omega)] at h6 h7 h8
      have hkk : k = (x none).2.2.2 := by
        have := bytesVal_unique h7 (hcount c hc hp none).2; omega
      subst hkk
      have hk2 : (x none).2.2.2 + 2 < 2 ^ 32 := h8.1
      have h10 := hm.mr.incr hc hk2 h6 h8
      have hsg : SameG m r.1 :=
        ⟨pointerToGlobal_congr h6.globals fun s i _ => by rw [h6.objects],
          globalAt?_congr' h6.globals fun s i _ => by rw [h6.objects]⟩
      refine .inr (.inr (.inr ⟨fun w => (putB (M w) (c.base w) (cntB ((x none).2.2.2 + 2)) 4, #[v w]), _, fun w => ?_,
        h3, H, L, _, r.1, v, _, fun _ h => h, ⟨h10, hsg.gp hm.gp⟩, hsg, h6.depth, fun _ => rfl, Prod.ext rfl h4, h1⟩))
      have had : (x w).1.address.toNat = c.base w := by
        have := Cell.base_lt hm.mr.st.geo hc.memH w
        rw [hp w]; exact ptrAt_address (by omega)
      show mMod w (vs w).toArray (M w) = _
      rw [hw w, ite_eq_left h5, had, (hcount c hc hp w).1, ite_eq_left hk2]
  · obtain ⟨w, hw⟩ := Classical.not_forall.1 hR
    exact .inr (.inr (.inl ⟨w, none, by simp only [mMod, hw, dite_false]⟩))

end PureVeir.Proof.Arena
