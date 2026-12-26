module

public import PureVeir.Proof.ReuseInv.ResetStep
public import PureVeir.Compiler.AllocInline
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# Allocation as a contract clause

The runtime-contract `RuntimeContract` (lean-to-lambdabox `proof/Middle/Contract/Bump.lean`) fixes the
allocation of the runtime by its clause `alloc : ext (sym "pg_alloc") = some pgAlloc`: VeIR's heap
allocation, a new object past every object. The owned-only counted heap uses this model in its
constructor rule (`hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m`).

* `AllocSpecV own A`: a specification of an allocator `A`, abstract over its implementation: a
  request of `n` bytes fails, or returns the base of a live heap object of at least `n` bytes
  that is new (the index `m.objects.size`) or a dead object revived with its base and size (the
  head of a free list); other objects and the global symbols are unchanged, and the bytes only
  inside the object and inside the allocator's own memory `own`.
* `pgAlloc_specV`: VeIR's allocation meets it (new objects, `own` empty).
* `AllocClause ext`: the clause of the runtime contract in this form, `alloc_clause_pgAlloc`:
  the runtime-contract clause implies it.
* `extendsV_update_dead`: **the view side of the reuse of freed memory**: the view may change
  inside a counted object that is not in the counted heap (freed, or detached) and keep
  `ExtendsV`, because no value at a held reference reaches it.

What is not proved here: that the emitted fast path `inlineAlloc`
meets `AllocSpecV`. In VeIR's model of the runtime, `pg_free` kills the freed object
(`pgFreeModel`), so the head of a free list is the base of a dead object; the fast path writes
into it with ordinary stores, which in VeIR is undefined behaviour unless a live object holds the
bytes (`MemoryState.checkAccess`); no VeIR operation revives an object. `pgFree_noLiveAt` and
`pgFree_store_ub` state this: after `pgFreeModel` no live object holds the freed address, and a
store there is undefined behaviour. On the owned-only side, `UDisj.not_revive`: a counted entry at the
address of an entry of the universe (which keeps the freed objects) contradicts `UDisj`. A proof needs the free
model of the runtime with free-listed objects kept live (owned by the allocator) and the owned-only
`pg_dec`/`pg_free` rules re-proved for it; the view side of both the push (`pg_free` writing the
next pointer into the freed object) and the pop (the new header and fields) is
`extendsV_update_dead`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- **The specification of an allocator**, abstract over its implementation; `own`: the addresses
    of the allocator's own memory (its state), which it may write. -/
structure AllocSpecV (own : Nat → Prop)
    (A : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)) : Prop where
  spec : ∀ (n : BitVec 64) (m : MemoryState), OkOrFail (A #[.int 64 (.val n)] m) fun r =>
    ∃ (p : Pointer) (j : Nat) (o : MemoryObject), r.2 = #[.addr (.val p)] ∧
      r.1.objects[j]? = some o ∧ o.live = true ∧ o.frame = none ∧ o.base = p.address ∧
      n.toNat ≤ o.size ∧ o.base.toNat + o.size < 2 ^ 64 ∧
      (j = m.objects.size ∨
        ∃ o₀ : MemoryObject, m.objects[j]? = some o₀ ∧ o₀.live = false ∧ o₀.base = o.base ∧
          o₀.size = o.size ∧ o₀.frame = none) ∧
      (∀ i, i ≠ j → r.1.objects[i]? = m.objects[i]?) ∧
      r.1.globals = m.globals ∧
      ∀ b, b < 2 ^ 64 → (b < o.base.toNat ∨ o.base.toNat + o.size ≤ b) → ¬ own b →
        r.1.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)

/-- **VeIR's allocation meets the specification**: a new object, no memory of its own. -/
theorem pgAlloc_specV : AllocSpecV (fun _ => False) pgAlloc := by
  refine ⟨fun n m => ?_⟩
  simp only [pgAlloc]
  unfold MemoryState.alloc
  by_cases hc : m.nextBase + (UInt64.ofBitVec n).toNat + 1 > 2 ^ 64 ∨
      m.nextBase + (UInt64.ofBitVec n).toNat + 1 > m.heapLimit
  · simp only [hc, ite_true]
    exact .inl ⟨none, rfl⟩
  · simp only [hc, ite_false, Interp.pure_eq, Interp.bind_ok]
    have hlt : m.nextBase + (UInt64.ofBitVec n).toNat + 1 ≤ 2 ^ 64 := by omega
    have hb : (UInt64.ofNat m.nextBase).toNat = m.nextBase :=
      UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)
    have hn : (UInt64.ofBitVec n).toNat = n.toNat := rfl
    have h2 : (UInt64.ofNat m.nextBase).toNat + (UInt64.ofBitVec n).toNat < 2 ^ 64 := by
      rw [hb]; omega
    refine .inr ⟨_, rfl, ⟨UInt64.ofNat m.nextBase⟩, m.objects.size,
      { base := UInt64.ofNat m.nextBase, size := (UInt64.ofBitVec n).toNat, frame := none }, rfl,
      by simp, rfl, rfl, rfl, by rw [hn]; exact Nat.le_refl _, h2, .inl rfl, fun i hi => ?_, rfl, fun b _ _ _ => rfl⟩
    simp only [Array.getElem?_push]
    split
    · rename_i h; exact absurd h hi
    · rfl

/-- **The allocation clause of the runtime contract**, abstract over the allocator: the runtime's
    `pg_alloc` is an allocator meeting `AllocSpecV` for its own memory `own`. -/
def AllocClause (ext : ByteArray → Option (Array RuntimeValue → MemoryState →
    Interp (MemoryState × Array RuntimeValue))) : Prop :=
  ∃ (own : Nat → Prop) (alloc : Array RuntimeValue → MemoryState →
      Interp (MemoryState × Array RuntimeValue)),
    ext (sym "pg_alloc") = some alloc ∧ AllocSpecV own alloc

/-- The runtime-contract clause (`pg_alloc` is VeIR's allocation) is a case. -/
theorem alloc_clause_pgAlloc {ext : ByteArray → Option (Array RuntimeValue → MemoryState →
    Interp (MemoryState × Array RuntimeValue))} (h : ext (sym "pg_alloc") = some pgAlloc) :
    AllocClause ext :=
  ⟨fun _ => False, pgAlloc, h, pgAlloc_specV⟩

/-! ## The view side of the reuse of freed memory -/

/-- **A change of the view inside a counted object that is not in the counted heap keeps the
    generalised view relation**: no value at a reference held outside the heap (`T` among the
    references `Tk`) reaches a freed or detached object. -/
theorem extendsV_update_dead {R : RtCtx} [NoKinds R] {U G : List CEnt} {m M m₀ m₀' : MemoryState}
    {T Tk D : List Nat} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hh : CHeap U m G Tk)
    (hcl : CClosed G Tk) (hT : ∀ a ∈ T, a ∈ Tk) (hext : Extends M m₀) {g : CEnt} (hgU : g ∈ U)
    (hgG : ∀ e ∈ G, e.a ≠ g.a)
    (hobj : m₀'.objects = m₀.objects) (hglob : m₀'.globals = m₀.globals)
    (hbytes : ∀ b, b < 2 ^ 64 → (b < g.a ∨ g.a + g.s ≤ b) →
      m₀'.byte (UInt64.ofNat b) = m₀.byte (UInt64.ofNat b)) :
    ExtendsV R T M m₀' := by
  refine ⟨fun i o hi hf => by rw [hobj]; exact hext.objects i o hi hf,
    fun p s h => by rw [globalAt_of_objects hobj hglob]; exact hext.globalAt p s h,
    hglob.trans hext.globals, fun v a ha hr hrel => ?_⟩
  refine RObj_frameP (P := CReach G T) ⟨hv, hh, fun a ha => CReach.valid hcl hT ha,
    fun e he hP q hq => .field he hP hq, hobj, hglob, fun e he hP b hb1 hb2 => hbytes b ?_ ?_⟩
    v a hr (.root ha) (RObj_mono_ext hext v a hrel)
  · obtain ⟨o, -, -, -, -, -, hlt⟩ := (hh.obj e he).obj
    omega
  · have := (hh.udisj.disj e (hh.sub e he) g hgU (hgG e he)).2
    omega

/-! ## The obstacle for the inline fast path in VeIR's model -/

/-- **After `pg_free` (VeIR's model `pgFreeModel`), no live object holds the freed address**, when
    at most one live object held it before. -/
theorem pgFree_noLiveAt {m m' : MemoryState} {p : Pointer} {rs : Array RuntimeValue}
    (h : pgFreeModel #[.addr (.val p)] m = .ok (m', rs))
    (hone : ∀ (j k : Nat) (hj : j < m.objects.size) (hk : k < m.objects.size),
      m.objects[j].live = true → m.objects[k].live = true → m.objects[j].holds p.address 1 = true →
      m.objects[k].holds p.address 1 = true → j = k) :
    m'.NoLiveAt p.address := by
  unfold pgFreeModel at h
  simp only at h
  cases hi : m.objects.findIdx? (fun o => o.base == p.address && o.frame.isNone && o.live &&
      0 < o.size) with
  | none => rw [hi] at h; cases h
  | some i =>
    rw [hi] at h
    simp only [Interp.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨hb, -⟩, hl⟩, hs⟩ := hp
    have hhi : m.objects[i].holds p.address 1 = true := by
      simp only [MemoryObject.holds, hb, decide_eq_true_eq]; omega
    intro o ho hh
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp ho
    rw [Array.getElem_modify hj] at hh ⊢
    have hj' : j < m.objects.size := by simpa using hj
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ite_false] at hh ⊢
      cases hlj : m.objects[j].live with
      | false => rfl
      | true => exact absurd (hone i j hlt hj' hl hlj hhi hh) hij

/-- **A store into an object that `pg_free` released is undefined behaviour in VeIR**: the
    inline fast path of `inlineAlloc`, which writes the header of an object popped from a free
    list, has no defined run in VeIR's model of `pg_free`. -/
theorem pgFree_store_ub {m m' : MemoryState} {p : Pointer} {rs : Array RuntimeValue}
    (h : pgFreeModel #[.addr (.val p)] m = .ok (m', rs))
    (hone : ∀ (j k : Nat) (hj : j < m.objects.size) (hk : k < m.objects.size),
      m.objects[j].live = true → m.objects[k].live = true → m.objects[j].holds p.address 1 = true →
      m.objects[k].holds p.address 1 = true → j = k)
    (v : BitVec 64) : m'.llvmStore p (.int 64 (.val v)) = .ub none :=
  MemoryState.llvmStore_dead (pgFree_noLiveAt h hone) _ (.inl ⟨64, _, rfl, by omega⟩)

/-- **A revived object cannot join the owned-only universe of counted objects**: the universe keeps freed
    objects, and its addresses are distinct (`UDisj`), so a new counted entry at the address of an
    entry already in the universe (the base of a freed object popped from a free list) gives no
    `UDisj`; the owned-only allocation step (`CHeap.alloc`) adds entries past every object (`NewObj`). -/
theorem UDisj.not_revive {U : List CEnt} {e e' : CEnt} (h : UDisj (e' :: U)) (he : e ∈ U)
    (ha : e'.a = e.a) : False := by
  have hnd := h.nodup
  rw [List.map_cons, List.nodup_cons] at hnd
  exact hnd.1 (ha ▸ List.mem_map_of_mem he)

end PureVeir.Proof
