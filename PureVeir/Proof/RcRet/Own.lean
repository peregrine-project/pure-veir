module

public import PureVeir.Proof.RcRet.Words
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# Owned objects and credits

`Own lim c m₀ m L` is `Mpn.Cnt.Own m₀ m L` with the credit `c` left in `m`. An allocation of `n` bytes needs
`cell n + c` and leaves `c` (`alloc_ruleC`). `RetN lim c m₀ n r`: the function returns `n` and leaves `c`.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Mpn PureVeir.Proof.Mpn.Cnt
open PureVeir.Proof.RcBig (Grow)

/-- The memory `m` in a function that started at `m₀`, with the live new objects `L` and the credit `c`. -/
structure Own (lim c : Nat) (m₀ m : MemoryState) (L : List Nat) : Prop where
  base : Cnt.Own m₀ m L
  room : Room lim c m

instance {lim c : Nat} {m₀ m : MemoryState} {L : List Nat} : CoeOut (Own lim c m₀ m L) (Cnt.Own m₀ m L) :=
  ⟨Own.base⟩

section
variable {lim c c' c₁ : Nat} {m₀ m m₁ m₂ : MemoryState} {L L' : List Nat}

theorem Own.rt (h : Own lim c m₀ m L) : PureVeir.Proof.RcBig.MpnG.RtAlloc m₀ m := h.base.rt
theorem Own.ext (h : Own lim c m₀ m L) : Extends m₀ m := h.base.ext
theorem Own.heap (h : Own lim c m₀ m L) : HeapInv m := h.base.heap
theorem Own.grow (h : Own lim c m₀ m L) : Grow m₀ m := h.base.grow
theorem Own.size (h : Own lim c m₀ m L) : m₀.objects.size ≤ m.objects.size := h.base.size
theorem Own.depth (h : Own lim c m₀ m L) : m.depth = m₀.depth := h.base.depth
theorem Own.next (h : Own lim c m₀ m L) : m.nextBase ≤ lim := h.room.next
theorem Own.nla (h : Own lim c m₀ m L) (hn : NLA m₀) : NLA m := h.base.nla hn

theorem Own.refl (h : HeapInv m) (hr : Room lim c m) : Own lim c m m [] := ⟨.refl h, hr⟩

theorem Own.sub (h : Own lim c m₀ m L) (hs : ∀ i ∈ L, i ∈ L') : Own lim c m₀ m L' := ⟨h.base.sub hs, h.room⟩

/-- Credit may be given up. -/
theorem Own.less (h : Own lim c m₀ m L) (hc : c' ≤ c) : Own lim c' m₀ m L := ⟨h.base, h.room.sub hc⟩

theorem Own.writes {a len : Nat} (h : Own lim c m₀ m₁ L) (hw : Writes m₁ m₂ a len) (hf : Fresh m₀ a len)
    (hinv : HeapInv m₀) : Own lim c m₀ m₂ L := ⟨h.base.writes hw hf hinv, h.room.writes hw⟩

theorem Own.trans (h₁ : Own lim c₁ m₀ m₁ L) (h₂ : Own lim c m₁ m₂ L') : Own lim c m₀ m₂ (L ++ L') :=
  ⟨h₁.base.trans h₂.base, h₂.room⟩

theorem Own.enter (h : Own lim c m₀ m L) : Own lim c (enter m₀) (enter m) L := ⟨h.base.enter, h.room.enter⟩

theorem Own.ret (hn : NLA m₀) (h : Own lim c (Mpn.enter m₀) m L) : Own lim c m₀ (m.popFrame m₀.depth) L :=
  ⟨h.base.ret hn, h.room.popFrame _⟩

theorem Own.fresh (h : Own lim c m₀ m L) {i a s : Nat} (ho : ObjAt m i a s) (hi : m₀.objects.size ≤ i) :
    Fresh m₀ a s := h.base.fresh ho hi

theorem Room.kill (h : Room lim c m) (i : Nat) : Room lim c (kill i m) := by
  refine h.shape rfl (kill_size i m) fun k o o' h1 h2 => ?_
  obtain ⟨o₁, h3, h4, h5, -⟩ := kill_shape h2
  rw [h1] at h3; cases h3; exact ⟨h4, h5⟩

/-- **`pg_alloc` returns**: the new object is the last one. -/
theorem alloc_ruleC {n : Nat} (hr : Own lim (cell n + c) m₀ m L) (hn : NLA m) (h : n < 2 ^ 64) :
    OkOrFail (pgAlloc #[argWord n] m) fun r => Own lim c m₀ r.1 (m.objects.size :: L) ∧ NLA r.1 ∧
      Own lim c m r.1 [m.objects.size] ∧ ∃ a, r.2 = #[argPtr a] ∧ a % 8 = 0 ∧ 65536 ≤ a ∧ a + n < 2 ^ 64 ∧
        ObjAt r.1 m.objects.size a n ∧ Fresh m a n ∧ Fresh m₀ a n := by
  have hw : (⟨BitVec.ofNat 64 n⟩ : UInt64).toNat = n := word_toNat h
  have e : pgAlloc #[argWord n] m = (m.alloc ⟨BitVec.ofNat 64 n⟩ none >>= fun r =>
      .ok (r.1, #[RuntimeValue.addr (.val r.2)])) := rfl
  obtain ⟨m', p, ha, hroom⟩ := alloc_room (n := ⟨BitVec.ofNat 64 n⟩) (by rw [hw]; exact hr.room)
  have hok : pgAlloc #[argWord n] m = .ok (m', #[RuntimeValue.addr (.val p)]) := by rw [e, ha]; rfl
  obtain ⟨r, h1, -, h2, h3, h4, h5⟩ := OkOrFail.weak (Q := fun _ => True) ⟨_, hok, trivial⟩
    (Cnt.alloc_ruleC hr.base hn h)
  obtain rfl : r = (m', #[RuntimeValue.addr (.val p)]) := by rw [hok] at h1; cases h1; rfl
  exact ⟨_, hok, ⟨h2, hroom⟩, h3, ⟨h4, hroom⟩, h5⟩

/-- **`pg_free` of a new object.** -/
theorem free_rule (h : Own lim c m₀ m L) (hn : NLA m) {i a s : Nat} (ho : ObjAt m i a s)
    (hi : m₀.objects.size ≤ i) (hs : 0 < s) (hL : ∀ k ∈ L, k = i ∨ k ∈ L') :
    OkOrFail (pgFreeModel #[argPtr a] m) fun r => r = (kill i m, #[argPtr a]) ∧ Own lim c m₀ (kill i m) L' ∧
      NLA (kill i m) :=
  ⟨_, pgFree_at ho hs (h.base.uniq ho hi hs), rfl, ⟨h.base.kill hi hL, h.room.kill i⟩, kill_nla hn⟩

/-! ## Results -/

/-- What a function returns: an owned number, no other new object is live, and the credit `c` is left. -/
def RetN (lim c : Nat) (m₀ : MemoryState) (n : Nat) (r : MemoryState × Array RuntimeValue) : Prop :=
  ∃ L p, p < 2 ^ 64 ∧ r.2 = #[argPtr p] ∧ Own lim c m₀ r.1 L ∧ NumO m₀.objects.size r.1 L p n

theorem RetN.base {n : Nat} {r : MemoryState × Array RuntimeValue} (h : RetN lim c m₀ n r) :
    Cnt.RetN m₀ n r ∧ Room lim c r.1 := by
  obtain ⟨L, p, h1, h2, h3, h4⟩ := h; exact ⟨⟨L, p, h1, h2, h3.base, h4⟩, h3.room⟩

theorem RetN.less {n : Nat} {r : MemoryState × Array RuntimeValue} (h : RetN lim c m₀ n r) (hc : c' ≤ c) :
    RetN lim c' m₀ n r := by
  obtain ⟨L, p, h1, h2, h3, h4⟩ := h; exact ⟨L, p, h1, h2, h3.less hc, h4⟩

/-- **The return from a call.** -/
theorem RetN.ret {n : Nat} (hn : NLA m) {r : MemoryState × Array RuntimeValue}
    (h : RetN lim c (Mpn.enter m) n r) : RetN lim c m n (r.1.popFrame m.depth, r.2) := by
  obtain ⟨L, p, h1, h2, h3, h4⟩ := h
  exact ⟨L, p, h1, h2, h3.ret hn, h4.popFrame⟩

theorem retN_box {n : Nat} (h : Own lim c m₀ m []) {k : Nat} (hk : k < 2 ^ 63) (he : n = k) :
    RetN lim c m₀ n (m, #[argPtr (boxWord k)]) :=
  ⟨[], boxWord k, boxWord_lt hk, rfl, h, .inl ⟨by omega, by rw [he], rfl⟩⟩

end

/-- An amount of memory that no run has. -/
theorem Room.absurd {lim c : Nat} {m : MemoryState} (h : Room lim c m) (hc : 2 ^ 64 ≤ c) : False := by
  have h1 := h.le
  have h2 := h.top
  have h3 : 65536 ≤ m.nextBase := arena_le_nextBase m
  omega

end PureVeir.Proof.RcRet
