module

public import PureVeir.Proof.Arena.NumOps
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# Freeing a number object in the arena simulation

* `mFreeBig`: the model of `pg_free_big`: `pg_free` of the digits, then of the header. It has undefined behaviour at
  an argument that is no number object.
* `MR.freeCell`: `pg_free` of a number cell in all worlds, and in the arena run the death of its object.
* `RtFree G`: the contract of the runtime's `pg_free_big` in the arena run. The base of an object is that of no
  other object: `OrdM` gives this, and every run keeps `OrdM`.
* `free_fun`: with this contract the relation is kept.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure
open PureVeir.Proof.Mpn (argPtr)
open PureVeir.Proof.Mpn.Cnt (kill kill_get kill_shape objAt_kill kill_size)
open PureVeir.Proof.RcMain.Free (cntRep rd rd_of_bytesVal)

/-- The base of the object `i` is that of no other object, live or freed. -/
def BaseUniq (m : MemoryState) (i : Nat) (a : Nat) : Prop :=
  ∀ (k : Nat) (o : MemoryObject), m.objects[k]? = some o → o.base.toNat = a → k = i

theorem BaseUniq.kill {m : MemoryState} {i j a : Nat} (h : BaseUniq m i a) : BaseUniq (kill j m) i a := by
  intro k o hk hb
  obtain ⟨o₁, h1, h2, -⟩ := kill_shape hk
  exact h k o₁ h1 (h2 ▸ hb)

/-- What the model of `pg_free_big` asks of the object at `a`: an address of a number object, and the address of a
    live object in the last field. The value plays no part. -/
structure FArg (m : MemoryState) (a : Nat) : Prop where
  al : a % 16 = 8
  holds : HeapHolds m a 32
  dig : ∃ b, BytesVal m (a + 24) 8 b ∧ HeapHolds m b 8

open Classical in
/-- **The model of `pg_free_big`.** -/
noncomputable def mFreeBig : AllocFn := fun args m => match args.toList with
  | [.addr (.val p)] =>
    if FArg m p.address.toNat then
      pgFreeModel #[.addr (.val (ptrAt (rd m (p.address.toNat + 24) 8)))] m >>= fun r =>
        pgFreeModel #[.addr (.val p)] r.1
    else .ub none
  | _ => .ub none

/-- **The contract of the runtime's `pg_free_big`** in the arena run. -/
def RtFree [NumB] (G : AllocFn) : Prop :=
  ∀ (m : MemoryState) (i j a b s s' : Nat), (∀ K, NumB.k = some K → K ≤ i ∧ K ≤ j) → ObjAt m i a s → 32 ≤ s →
    j ≠ i → ObjAt m j b s' → 0 < s' → WordAt m (a + 24) b →
    OkOrFail (G #[.addr (.val (ptrAt a))] m) fun r => BaseUniq m i a ∧ BaseUniq m j b ∧
      r = (kill i (kill j m), #[.addr (.val (ptrAt a))])

variable [NumB] {lo hi : Nat} {H L L1 L2 : List Cell} {M M' : W → MemoryState} {m m' : MemoryState}

/-- **The death of the object of a number cell** keeps the invariant of the arena. -/
theorem ArInv.killC {c : Cell} (hlh : lo < hi) (h : ArInv lo hi (L1 ++ c :: L2) m) (hf : c.fr = none)
    (hN : c.num = true) (hnm : ∀ d ∈ L1 ++ L2, d ≠ c) (hn : 0 < c.n)
    (hnd : ∀ d ∈ L1 ++ L2, d.fr = none → 0 < d.n) {i s : Nat} (ho : ObjAt m i c.y s) (hu : BaseUniq m i c.y) :
    ArInv lo hi (L1 ++ L2) (kill i m) := by
  have hcL : c ∈ L1 ++ c :: L2 := by simp
  have hsub : (L1 ++ L2).Sublist (L1 ++ c :: L2) :=
    List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _)
  have hy : ∀ d ∈ L1 ++ L2, d.fr = none → d.y ≠ c.y := fun d hd hdf e => by
    have h1 := h.disj (hsub.subset hd) hcL (hnm d hd)
    have := hnd d hd hdf
    omega
  obtain ⟨p, B, F, h⟩ := h
  have haf : c.af = some 0 := by simp [Cell.af, hN]
  obtain ⟨c1, c2, -⟩ := h.stack c hcL 0 haf
  have hkeep : ∀ o ∈ m.objects, o.base.toNat ≠ c.y → o ∈ (kill i m).objects := by
    intro o hom hb
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hom
    refine Array.mem_of_getElem? (i := k) ?_
    rw [kill_get, ite_eq_right (fun e => hb ?_)]
    · exact hk
    · subst e
      obtain ⟨o', h1, -, -, h2, -⟩ := ho
      rw [hk] at h1; cases h1; exact h2
  have hh : ∀ {a n}, a < c.y → HeapHolds m a n → HeapHolds (kill i m) a n := fun hlt ⟨o, hom, h1, h2, h3, h4⟩ =>
    ⟨o, hkeep o hom (by omega), h1, h2, h3, h4⟩
  have hw : ∀ {a v}, a < c.y → WordAt m a v → WordAt (kill i m) a v := fun hlt ⟨h1, h2, h3⟩ => ⟨h1, hh hlt h2, h3⟩
  have hhp : heapB (L1 ++ L2) = heapB (L1 ++ c :: L2) := by simp [heapB, haf]
  have hst : 16 ≤ stLen := by simp only [stLen]; omega
  refine ⟨p, B, F, h.al, h.lo0, hh (by omega) h.arena, hh (by omega) h.state, h.sep, h.top, hw (by omega) h.ptr,
    hw (by omega) h.lim, h.le, h.tiles, by rw [hhp]; exact h.perm, h.node, fun k hk => ?_,
    fun d hd => h.cells d (hsub.subset hd), fun d hd e he => ?_, fun d hd d' hd' => h.stackD d (hsub.subset hd) d' (hsub.subset hd'),
    fun K hK => ⟨by rw [kill_size]; exact (h.own K hK).1, fun k o hk hKk hl hfo => ?_, fun d hd hdf hdN => ?_⟩⟩
  · obtain ⟨a, h1, h2⟩ := h.slots k hk
    refine ⟨a, hw (by simp only [freeSlot, stLen] at *; omega) h1, h2.congr fun x hx v => hw ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have h3 := h.node_in (List.mem_filter.1 hy).1
    have := h.le
    omega
  · obtain ⟨h1, h2, o, hom, h3, h4, h5, h6⟩ := h.stack d (hsub.subset hd) e he
    refine ⟨h1, h2, o, ?_, h3, h4, h5, h6⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hom
    refine Array.mem_of_getElem? (i := k) ?_
    rw [kill_get, ite_eq_right (fun e => ?_)]
    · exact hk
    · subst e
      obtain ⟨o', a1, -, a2, a3, -⟩ := ho
      rw [hk] at a1; cases a1
      exact hy d hd (h4 ▸ a2) (h5.symm.trans a3)
  · obtain ⟨o₁, h1, h2, h3, h4, h5⟩ := kill_shape hk
    obtain ⟨d, hd, h6, h7, h8⟩ := (h.own K hK).2.1 k o₁ h1 hKk (h5 hl).1 (h4 ▸ hfo)
    refine ⟨d, ?_, h6, h7, by rw [h2]; exact h8⟩
    have hne : d ≠ c := fun e => (h5 hl).2 (hu k o₁ h1 (by rw [← h8, e])).symm
    simp only [List.mem_append, List.mem_cons] at hd ⊢
    rcases hd with hd | hd | hd
    · exact .inl hd
    · exact absurd hd hne
    · exact .inr hd
  · obtain ⟨k, s', h1, h2, h3⟩ := (h.own K hK).2.2 d (hsub.subset hd) hdf hdN
    refine ⟨k, s', h1, objAt_kill h2 fun e => ?_, h3⟩
    subst e
    obtain ⟨o, a1, -, -, a3, -⟩ := h2
    obtain ⟨o', b1, -, -, b3, -⟩ := ho
    rw [a1] at b1; cases b1
    exact hy d hd hdf (a3.symm.trans b3)

section
variable {Comp : ByteArray → Prop}

/-- **`pg_free` of a number cell**: in all worlds the model's function, in the arena the death of its object. -/
theorem MR.freeCell {c : Cell} (hlh : lo < hi) (h : MR lo hi Comp H (L1 ++ c :: L2) M m none) (hf : c.fr = none)
    (hN : c.num = true) {i s : Nat} (ho : ObjAt m i c.y s) (hu : BaseUniq m i c.y) :
    ∃ M', (∀ w, pgFreeModel #[.addr (.val (ptrAt (c.base w)))] (M w) =
        .ok (M' w, #[.addr (.val (ptrAt (c.base w)))]) ∧ (M' w).bytes = (M w).bytes) ∧
      MR lo hi Comp H (L1 ++ L2) M' (kill i m) none := by
  have hcL : c ∈ L1 ++ c :: L2 := by simp
  have hn := (h.small c hcL hf).1
  have hsub : (L1 ++ L2).Sublist (L1 ++ c :: L2) :=
    List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _)
  have hnm : ∀ d ∈ L1 ++ L2, d ≠ c := by
    intro d hdL e; subst e
    have := h.st.nd
    rw [List.nodup_append] at this
    rcases List.mem_append.1 hdL with h1 | h1
    · exact this.2.2 d h1 d (by simp) rfl
    · exact (List.nodup_cons.1 this.2.1).1 h1
  have hfree := pgFree_cell h.st hf (by omega)
  refine ⟨fun w => killAt (M w) (Classical.choose (hfree w)),
    fun w => ⟨(Classical.choose_spec (hfree w)).1, rfl⟩, ?_⟩
  exact h.shrink hsub (h.st.kill hsub (fun w => (Classical.choose_spec (hfree w)).2) (fun w => rfl)
    (fun w => rfl) (fun w => by simp [killAt]) fun w => killAt_nb _ _) (fun w => rfl) (fun w => rfl)
    (fun w i => killAt_base _ _ _)
    (h.ar.killC hlh hf hN hnm (by omega)
      (fun d hd hdf => by have := (h.small d (hsub.subset hd) hdf).1; omega) ho hu)
    (fun w => h.dep w) rfl (fun k _ => killAt_base m i k) (fun _ _ _ _ => rfl)
end

/-- **An argument with `FArg` in every world** is the base of a live number cell with live digits. -/
theorem arg_free {Comp : ByteArray → Prop} (h : MR lo hi Comp H L M m none) {v : W → RuntimeValue} {u : RuntimeValue}
    (hv : HV H v u) {p : W → Pointer} (hp : ∀ w, v w = .addr (.val (p w)))
    (ha : ∀ w, FArg (M w) (p w).address.toNat) :
    ∃ c, c ∈ H ∧ c ∈ L ∧ c.fr = none ∧ c.num = true ∧ 32 ≤ c.n ∧ (∀ w, p w = ptrAt (c.base w)) ∧
      u = .addr (.val (ptrAt c.y)) ∧ ∃ t ∈ L, t ≠ c ∧ t.fr = none ∧ t.num = true ∧ WordAt m (c.y + 24) t.y ∧
        ∀ w, BytesVal (M w) (c.base w + 24) 8 (t.base w) := by
  have hs := h.st
  have hG := hs.geo
  rcases hv with ⟨x, y, h1, rfl, h2⟩ | ⟨c, hcH, hf, h1, rfl⟩
  · exfalso
    have hx : ∀ w, x = .val (p w) := fun w => by have := (h1 w).symm.trans (hp w); simpa using this
    have hpe : ∀ w, p w = p none := fun w => by have := (hx w).symm.trans (hx none); simpa using this
    exact hit_clean hG hs.sub (a := (p none).address.toNat) (k := 32) (by decide) fun w => by
      rw [← hpe w]; exact inW_of_heapHolds hs (by decide) (ha w).holds
  have hpc : ∀ w, p w = ptrAt (c.base w) := fun w => by have := (hp w).symm.trans (h1 w); simpa using this
  have hpn : ∀ w, (p w).address.toNat = c.base w := fun w => by
    have := Cell.base_lt hG hcH w
    rw [hpc w]; exact ptrAt_address (by omega)
  have ha : ∀ w, FArg (M w) (c.base w) := fun w => hpn w ▸ ha w
  have hN : c.num = true := (Cell.base_num c none).1 (ha none).al
  obtain ⟨hcL, hcn⟩ := hit_cell hG hs.sub hcH (off := 0) (k := 32) (by decide) (by decide) fun w => by
    have := Cell.base_lt hG hcH w
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    exact inW_of_heapHolds hs (by decide) (ha w).holds
  have hcn : 32 ≤ c.n := by omega
  refine ⟨c, hcH, hcL, hf, hN, hcn, hpc, rfl, ?_⟩
  obtain ⟨hyh, -⟩ := h.numHolds hcL hf hN
  rcases h.dig c hcL hf hN 3 (by omega) with h3 | ⟨hce, -, t, htH, htf, htN, hte, htP1, htP2⟩
  · exfalso
    obtain ⟨b, hb, -⟩ := (ha none).dig
    have hdd := (clean_val (w₀ := none) (h3.sub (off := 24) (k := 8) (by omega) (by omega)) hb).1
    refine hit_clean hG hs.sub (a := b) (k := 8) (by decide) fun w => ?_
    obtain ⟨b', hb', hh⟩ := (ha w).dig
    rw [bytesVal_unique (hdd w) hb']
    exact inW_of_heapHolds hs (by decide) hh
  have htb : ∀ w, BytesVal (M w) (c.base w + 24) 8 (t.base w) := fun w => by
    have := Cell.base_lt hG htH w
    refine .mk' (by omega) fun i hi => ?_
    rw [Nat.add_assoc]; exact htP1 w i hi
  obtain ⟨htL, -⟩ := hit_cell hG hs.sub htH (off := 0) (k := 8) (by decide) (by decide) fun w => by
    have := Cell.base_lt hG htH w
    obtain ⟨b', hb', hh⟩ := (ha w).dig
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega), bytesVal_unique (htb w) hb']
    exact inW_of_heapHolds hs (by decide) hh
  have hty : t.y < 2 ^ 64 := by have := (h.numHolds htL htf htN).1.lt; omega
  have hv : BytesVal m (c.y + 24) 8 t.y := .mk' (by omega) fun i hi => by rw [Nat.add_assoc]; exact htP2 i hi
  exact ⟨t, htL, fun e => hce (by rw [← e]; exact hte), htf, htN,
    ⟨hv.1, by simpa using hyh.sub (by omega) (by omega), hv.2⟩, htb⟩

/-- **Freeing a number object** keeps the relation. -/
theorem free_fun {Comp : ByteArray → Bool} (hlh : lo < hi) (hk : NumB.k ≠ none) {G : AllocFn} (h : RtFree G) :
    FunR lo hi Comp [.ptr] .ptr (fun _ => mFreeBig) G := by
  intro H L M m hm vs us hv
  cases hv with
  | cons h1 hv =>
  cases hv
  rename_i v u
  by_cases hR : ∀ w, ∃ p : Pointer, v w = .addr (.val p) ∧ FArg (M w) p.address.toNat
  · have hs := fun w => Classical.choose_spec (hR w)
    obtain ⟨c, hcH, hcL, hcf, hcN, hsz, hp, rfl, t, htL, htc, htf, htN, htw, htW⟩ :=
      arg_free hm.mr h1 (fun w => (hs w).1) (fun w => (hs w).2)
    · obtain ⟨K, hK⟩ := Option.ne_none_iff_exists'.1 hk
      obtain ⟨p, B, F, ha⟩ := id hm.mr.ar
      obtain ⟨i, s, b1, b2, b3⟩ := (ha.own K hK).2.2 c hcL hcf hcN
      obtain ⟨j, s', d1, d2, d3⟩ := (ha.own K hK).2.2 t htL htf htN
      have htn := (hm.mr.small t htL htf).1
      have hij : j ≠ i := by
        rintro rfl
        obtain ⟨o, a1, -, -, a3, -⟩ := b2
        obtain ⟨o', a4, -, -, a5, -⟩ := d2
        rw [a1] at a4; cases a4
        have := hm.mr.ar.disj htL hcL htc
        omega
      rcases h m i j c.y t.y s s' (fun K' hK' => by rw [hK] at hK'; cases hK'; exact ⟨b1, d1⟩) b2 (by omega) hij d2
        (by omega) htw with ⟨e, h5⟩ | ⟨r, h5, hu1, hu2, rfl⟩
      · exact .inl ⟨e, h5⟩
      obtain ⟨A, B', rfl⟩ := List.append_of_mem htL
      obtain ⟨M1, e1, r1⟩ := hm.mr.freeCell hlh htf htN d2 hu2
      have hcL' : c ∈ A ++ B' := by
        have := hcL
        simp only [List.mem_append, List.mem_cons] at this ⊢
        rcases this with h | h | h
        · exact .inl h
        · exact absurd h.symm htc
        · exact .inr h
      obtain ⟨A', B'', hAB⟩ := List.append_of_mem hcL'
      rw [hAB] at r1
      obtain ⟨M2, e2, r2⟩ := r1.freeCell hlh hcf hcN (objAt_kill b2 hij.symm) hu1.kill
      have hsg : SameG m (kill i (kill j m)) := by
        have hb : ∀ k : Nat, (kill i (kill j m)).objects[k]?.map (·.base) = m.objects[k]?.map (·.base) := fun k =>
          (killAt_base (kill j m) i k).trans (killAt_base m j k)
        exact ⟨pointerToGlobal_congr rfl fun s k _ => hb k, globalAt?_congr' rfl fun s k _ => hb k⟩
      refine .inr (.inr (.inr ⟨fun w => (M2 w, #[v w]), _, fun w => ?_, h5, H, _, M2, _, v, _, fun _ h => h,
        ⟨r2, hsg.gp hm.gp⟩, hsg, rfl, fun _ => rfl, rfl, h1⟩))
      have hvw : v w = .addr (.val (ptrAt (c.base w))) := by rw [(hs w).1, hp w]
      have hlt := Cell.base_lt hm.mr.st.geo hcH w
      have had : (ptrAt (c.base w)).address.toNat = c.base w := ptrAt_address (by omega)
      have hex : FArg (M w) (ptrAt (c.base w)).address.toNat := by rw [← hp w]; exact (hs w).2
      simp only [mFreeBig, hvw, hex, ite_true]
      rw [had, rd_of_bytesVal (htW w), (e1 w).1]
      exact (e2 w).1
  · obtain ⟨w, hw⟩ := Classical.not_forall.1 hR
    refine .inr (.inr (.inl ⟨w, none, ?_⟩))
    simp only [mFreeBig]
    split
    · rename_i p he
      have he : v w = .addr (.val p) := by simpa using he
      rw [ite_eq_right]
      exact fun h3 => hw ⟨p, he, h3⟩
    · rfl

end PureVeir.Proof.Arena
