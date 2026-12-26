module

public import PureVeir.Proof.Arena.SoundE
public import PureVeir.Proof.RcMul.Model
import all Veir.Interpreter.Memory

/-!
# `lean_nat_overflow_mul` in the arena

The run with the arena and the model's run call the multiplication on different memories.

* **The model's runs** (all worlds) use `ovfMulModel`: the box of a product below `2^63`, the memory
  unchanged. It is the instance `OvfRt.model` of the parameter `OvfRt` of `knotRC` (`ovfRt_model`), so the
  worlds keep equal numbers of objects.
* **The run with the arena** uses the linked function `OvfRt.f`, on the arena's memory, with a failure for
  every result that is not good (`arMul`). `OvfResA` is what a good result is: the box, and `ArKeep`: the
  invariant of the arena, for the same cells, and the bytes of the cells are kept. The function may take
  blocks and free them, so the free lists and the end of the used region may change.

`arMul_fun`: with these two the relation is kept. `arMul_le`: a run with `arMul` is a run of the linked
function, so no hypothesis on that function is needed. `arMul_eq`: the check removes nothing where the
function fails or has a good result.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- The model's knot answers by `ovfMulModel` for the instance `OvfRt.model`. -/
theorem ovfRt_model (a : Array RuntimeValue) (m : MemoryState) :
    @ovfRt OvfRt.model a m = ovfMulModel a m := by
  letI : OvfRt := OvfRt.model
  cases h : ovfMulModel a m with
  | ok r => exact ovfRt_iff.mpr ⟨h, ovfRes_model h⟩
  | fail e =>
    have h1 : e = none := by
      unfold ovfMulModel at h
      split at h
      · split at h <;> cases h; rfl
      · cases h; rfl
    subst h1
    unfold ovfRt
    rw [show OvfRt.f a m = .fail none from h]
  | ub e =>
    unfold ovfMulModel at h
    split at h
    · split at h <;> cases h
    · cases h

/-- The symbol of the multiplication. -/
abbrev ovfSym : ByteArray := sym "lean_nat_overflow_mul"

/-- The model's answer to `lean_nat_overflow_mul` in every world: that of `knotRC` for `OvfRt.model`. -/
noncomputable abbrev modelMul : AllocFn := @ovfRt OvfRt.model

/-- **The arena is kept**: for every arena and all its cells, the invariant and the bytes of the cells. -/
structure ArKeep (m m' : MemoryState) : Prop where
  inv : ∀ lo hi L, ArInv lo hi L m → ArInv lo hi L m'
  bytes : ∀ lo hi L, ArInv lo hi L m → ∀ c ∈ L, ∀ k, k < c.n →
    m'.byte (UInt64.ofNat (c.y + k)) = m.byte (UInt64.ofNat (c.y + k))
  depth : m'.depth = m.depth
  globals : m'.globals = m.globals
  bases : ∀ i : Nat, i < m.objects.size → m'.objects[i]?.map (·.base) = m.objects[i]?.map (·.base)
  nla : NLA m → NLA m'

theorem ArKeep.refl (m : MemoryState) : ArKeep m m :=
  ⟨fun _ _ _ h => h, fun _ _ _ _ _ _ _ _ => rfl, rfl, rfl, fun _ _ => rfl, id⟩

theorem ArKeep.trans {a b c : MemoryState} (h : ArKeep a b) (h' : ArKeep b c) : ArKeep a c := by
  refine ⟨fun lo hi L hi' => h'.inv lo hi L (h.inv lo hi L hi'), fun lo hi L hi' d hd k hk =>
    (h'.bytes lo hi L (h.inv lo hi L hi') d hd k hk).trans (h.bytes lo hi L hi' d hd k hk),
    h'.depth.trans h.depth, h'.globals.trans h.globals, fun i hi => ?_, fun hn => h'.nla (h.nla hn)⟩
  have h1 := h.bases i hi
  have h2 : i < b.objects.size := by
    rcases Nat.lt_or_ge i b.objects.size with h3 | h3
    · exact h3
    · rw [Array.getElem?_eq_none h3, Array.getElem?_eq_getElem hi] at h1; cases h1
  exact (h'.bases i h2).trans h1

/-- **A memory that only grew keeps the arena**: new objects lie outside of it. -/
theorem ArInvW.grow {lo hi : Nat} {L : List Cell} {m m' : MemoryState} {p : Nat} {B : List (Nat × Nat)}
    {F : List Node} (h : ArInvW lo hi L m p B F) (hg : PureVeir.Proof.RcBig.Grow m m') :
    ArInvW lo hi L m' p B F := by
  have hmem : ∀ o ∈ m.objects, o ∈ m'.objects := fun o ho => by
    obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp ho
    exact Array.mem_of_getElem? (hg.objs i o hi)
  have hh : ∀ {a n}, HeapHolds m a n → HeapHolds m' a n := fun ⟨o, ho, hr⟩ => ⟨o, hmem o ho, hr⟩
  have hw : ∀ {a v}, WordAt m a v → WordAt m' a v := by
    rintro a v ⟨h1, h2, h3⟩
    refine ⟨h1, hh h2, fun i hi => ?_⟩
    obtain ⟨o, ho, -, -, h4, h5, h6⟩ := h2
    rw [hg.bytes (a + i) (by omega) ⟨o, ho, by omega, by omega⟩]
    exact h3 i hi
  refine ⟨h.al, h.lo0, hh h.arena, hh h.state, h.sep, h.top, hw h.ptr, hw h.lim, h.le, h.tiles, h.perm,
    h.node, fun k hk => ?_, h.cells, fun c hc d hd => ?_, h.stackD, fun K hK => by cases hK⟩
  · obtain ⟨a, h1, h2⟩ := h.slots k hk
    exact ⟨a, hw h1, h2.congr fun _ _ _ => hw⟩
  · obtain ⟨h1, h2, o, ho, h3⟩ := h.stack c hc d hd
    exact ⟨h1, h2, o, hmem o ho, h3⟩

theorem ArKeep.of_grow {m m' : MemoryState} (hg : PureVeir.Proof.RcBig.Grow m m')
    (hd : m'.depth = m.depth) (hn : NLA m → NLA m') : ArKeep m m' := by
  refine ⟨fun lo hi L ⟨p, B, F, h⟩ => ⟨p, B, F, h.grow hg⟩, fun lo hi L ⟨p, B, F, h⟩ c hc k hk => ?_, hd,
    hg.globals, fun i hi => ?_, hn⟩
  · obtain ⟨⟨o, ho, -, h1, h2, h3⟩, -⟩ := h.live hc
    exact hg.bytes _ (by omega) ⟨o, ho, by omega, by omega⟩
  · rw [hg.objs i _ (Array.getElem?_eq_getElem hi), Array.getElem?_eq_getElem hi]

/-- A good result of `lean_nat_overflow_mul` in the arena. -/
structure OvfResA (a : Array RuntimeValue) (m : MemoryState) (r : MemoryState × Array RuntimeValue) :
    Prop where
  res : ∃ x y : BitVec 64, a = #[.int 64 (.val x), .int 64 (.val y)] ∧ x.toNat * y.toNat < 2 ^ 63 ∧
    r.2 = #[.addr (.val (ptrAt (boxWord (x.toNat * y.toNat))))]
  mem : ArKeep m r.1

/-- A result that the check of `knotRC` accepts is good in the arena. -/
theorem OvfResA.of_ovfRes {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : OvfRes a m r) : OvfResA a m r :=
  ⟨h.res, .of_grow h.mem.grow h.depth h.nla⟩

section
variable [OvfRt] {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}

open Classical in
/-- **The arena's answer to `lean_nat_overflow_mul`**: the linked function, with a failure for every result
    that is not good. -/
noncomputable def arMul (a : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match OvfRt.f a m with
  | .ok r => if OvfResA a m r then .ok r else .fail none
  | .fail _ => .fail none
  | .ub _ => .fail none

theorem arMul_iff : arMul a m = .ok r ↔ OvfRt.f a m = .ok r ∧ OvfResA a m r := by
  unfold arMul
  cases h : OvfRt.f a m with
  | ok r' =>
    simp only
    split
    · rename_i hg
      exact ⟨fun h => by cases h; exact ⟨rfl, hg⟩, fun h => h.1⟩
    · rename_i hg
      refine ⟨fun h => ?_, fun h => ?_⟩
      · cases h
      · obtain ⟨h1, h2⟩ := h; cases h1; exact absurd h2 hg
  | fail e => simp
  | ub e => simp

/-- **The check only removes results.** -/
theorem arMul_le (h : arMul a m = .ok r) : OvfRt.f a m = .ok r := (arMul_iff.mp h).1

theorem arMul_okOrFail (a : Array RuntimeValue) (m : MemoryState) :
    OkOrFail (arMul a m) (OvfResA a m) := by
  cases h : arMul a m with
  | ok r => exact .inr ⟨r, rfl, (arMul_iff.mp h).2⟩
  | fail e => exact .inl ⟨e, rfl⟩
  | ub e =>
    unfold arMul at h
    split at h
    · split at h <;> cases h
    · cases h
    · cases h

/-- **The check removes nothing** from a function that fails or whose result is good. -/
theorem arMul_eq (h : OkOrFail (OvfRt.f a m) (OvfResA a m)) :
    (∃ e, OvfRt.f a m = .fail e ∧ arMul a m = .fail none) ∨ arMul a m = OvfRt.f a m := by
  rcases h with ⟨e, he⟩ | ⟨r, hr, hg⟩
  · exact .inl ⟨e, he, by unfold arMul; rw [he]⟩
  · exact .inr (by rw [hr]; exact arMul_iff.mpr ⟨hr, hg⟩)

theorem arMul_nla (h : arMul a m = .ok r) (hm : NLA m) : NLA r.1 ∧ r.1.depth = m.depth :=
  ⟨(arMul_iff.mp h).2.mem.nla hm, (arMul_iff.mp h).2.mem.depth⟩

omit [OvfRt] in
theorem ovfMulModel_poison {x y : LLVM.Int 64} (h : x = .poison ∨ y = .poison) (m : MemoryState) :
    ovfMulModel #[.int 64 x, .int 64 y] m = .fail none := by
  rcases h with rfl | rfl
  · rfl
  · cases x <;> rfl

omit [OvfRt] in
theorem ArKeep.ms {lo hi : Nat} {Comp : ByteArray → Bool} {H L : List Cell} {M : W → MemoryState}
    {m' : MemoryState} (h : MS lo hi Comp H L M m) (hk : ArKeep m m') :
    MS lo hi Comp H L M m' ∧ SameG m m' := by
  have hG : SameG m m' :=
    ⟨pointerToGlobal_congr hk.globals fun s i hi => hk.bases i (h.mr.gbase none s i hi).1,
      globalAt?_congr' hk.globals fun s i hi => hk.bases i (h.mr.gbase none s i hi).1⟩
  exact ⟨⟨h.mr.shrink (List.Sublist.refl L) h.mr.st (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (hk.inv _ _ _ h.mr.ar) (fun w => (h.mr.dep w).trans hk.depth.symm) hk.globals hk.bases
    (hk.bytes _ _ _ h.mr.ar), hG.gp h.gp⟩, hG⟩

/-- **The multiplication keeps the relation**: the model's function in every world, the checked linked
    function in the arena. -/
theorem arMul_fun (lo hi : Nat) (Comp : ByteArray → Bool) :
    FunR lo hi Comp [.i 64, .i 64] .ptr (fun _ => ovfMulModel) arMul := by
  intro H L M m hm vs us hv
  cases hv with
  | cons h1 hv =>
  cases hv with
  | cons h2 hv =>
  cases hv
  obtain ⟨x, x', e1, rfl, h1⟩ := h1
  obtain ⟨y, y', e2, rfl, h2⟩ := h2
  simp only [e1, e2]
  by_cases hp : x = .poison ∨ y = .poison
  · exact .inr (.inl ⟨none, ovfMulModel_poison hp _⟩)
  obtain ⟨hp1, hp2⟩ := not_or.1 hp
  obtain rfl := h1.resolve_left hp1
  obtain rfl := h2.resolve_left hp2
  cases x' with
  | poison => exact absurd rfl hp1
  | val x =>
  cases y' with
  | poison => exact absurd rfl hp2
  | val y =>
  by_cases hs : x.toNat * y.toNat < 2 ^ 63
  · rcases arMul_okOrFail #[.int 64 (.val x), .int 64 (.val y)] m with ⟨e, he⟩ | ⟨r, hr, hg⟩
    · exact .inl ⟨e, he⟩
    · obtain ⟨x₁, y₁, ha, -, hr2⟩ := hg.res
      cases ha
      obtain ⟨h3, h4⟩ := hg.mem.ms hm
      refine .inr (.inr (.inr ⟨_, r, fun w => ovfMulModel_small hs (M w), hr, H, L, M, r.1,
        fun _ => .addr (.val (ptrAt (boxWord (x.toNat * y.toNat)))),
        .addr (.val (ptrAt (boxWord (x.toNat * y.toNat)))), fun _ h => h, h3, h4, hg.mem.depth, fun _ => rfl,
        Prod.ext rfl hr2, .inl ⟨_, _, fun _ => rfl, rfl, .inr rfl⟩⟩))
  · refine .inr (.inl ⟨none, ?_⟩)
    show ovfMulModel #[.int 64 (.val x), .int 64 (.val y)] _ = _
    simp only [ovfMulModel, ite_eq_right hs]

end

end PureVeir.Proof.Arena
