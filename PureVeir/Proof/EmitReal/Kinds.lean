module

public import PureVeir.Proof.EmitReal.CHeapX

/-!
# Arrays as a further kind of objects of `RObj`

`RObj` takes the further kinds of objects from its context (`RtCtx.kinds`, `Rv.lean`). Here Lean's
array object and integer word are such kinds, for encodings `E` of arrays and integers:

* `arrKinds R E I hI`: the kinds; their relation is `RX R E I` (`Obj.lean`), so the elements of an
  array may be arrays; `R.withArr E I hI`: the context `R` with these kinds;
* `robj_withArr`: **at that context `RObj` is `RX`**, for encodings of constructor values only
  (`REnc.OnCtor`): the second relation `RX` is an instance of the first;
* allocation, read and write against the runtime contract (`Models.lean`), with values related by
  `RObj`: `arrEmpty_robj`, `arrRepl_robj`, `arrSize_robj`, `arrFGet_robj`, `arrFSet_robj`; the
  values at the held references are kept (`KeepsR`);
* the write in place when the count is one, on the counted heap: `arrStore_one`. The store of one
  word in the counted memory gives, in the same object, the array with the element set, keeps the
  count, and keeps every value at another held reference. `updOk_of_count_one`: with count one the
  condition `UpdOk` of the contract's updates holds.

`unreached_of_cheapX` (`CHeapX.lean`) has the counted heap for the callers' references `T` alone
and the count one for `L ++ T`, so the count word of the updated object is `0` there. The lemmas
here take the counted heap for all held references `g.a :: S`, so the count word is `1`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## The relation along VeIR's memory refinement -/

/-- The integer objects survive VeIR's refinement of memories. -/
def IntRep.Up (I : IntRep) : Prop :=
  ∀ {m m' : MemoryState} {a : Nat} {z : Int}, MemoryState.isRefinedBy m m' → I.At m a z →
    I.At m' a z

theorem ArrObjAt.up {m m' : MemoryState} (hm : MemoryState.isRefinedBy m m') {a : Nat}
    {ps : List Nat} (h : ArrObjAt m a ps) : ArrObjAt m' a ps := by
  obtain ⟨h0, h1, h2, h3, cap, h4, h5, h6, h7⟩ := h
  exact ⟨h0, h1.up hm, h2.up hm, ScalarAt.up hm h3, cap, h4, ScalarAt.up hm h5, h6.up hm,
    fun k hk => ScalarAt.up hm (h7 k hk)⟩

theorem ByteObjAt.up {m m' : MemoryState} (hm : MemoryState.isRefinedBy m m') {a : Nat}
    {bs : List Nat} (h : ByteObjAt m a bs) : ByteObjAt m' a bs := by
  obtain ⟨h0, h1, h2, h3, cap, h4, h5, h6, h7⟩ := h
  exact ⟨h0, h1.up hm, h2.up hm, ScalarAt.up hm h3, cap, h4, ScalarAt.up hm h5, h6.up hm,
    fun k hk => ScalarAt.up hm (h7 k hk)⟩

theorem RX.up {R : RtCtx} {E : REnc} {I : IntRep} (hI : I.Up) {m m' : MemoryState}
    (hm : MemoryState.isRefinedBy m m') {v : IVal} {a : Nat} (h : RX R E I m v a) :
    RX R E I m' v a := by
  induction h using RX.rec (motive_2 := fun vs a _ => RXF R E I m' vs a)
      (motive_3 := fun vs ps _ => RXL R E I m' vs ps) with
  | arr hv ha _ ih => exact .arr hv (ha.up hm) ih
  | int h1 h2 h3 => exact .int h1 h2 (h3.imp id fun h => ⟨h.1, hI hm h.2⟩)
  | byt h1 h2 h3 h4 => exact .byt h1 h2 h3 (h4.up hm)
  | erased h1 h2 => exact .erased h1 h2
  | num h1 h2 => exact .num h1 (h2.up hm)
  | ctorBox h1 h2 h3 h4 h5 h6 => exact .ctorBox h1 h2 h3 h4 h5 h6
  | ctor h1 h2 h3 h4 _ h6 h7 ih => exact .ctor h1 (h2.up hm) (h3.up hm) h4 ih (h6.up hm) h7
  | pap h1 h2 _ h4 ih => exact .pap h1 (h2.up hm) ih h4
  | fnil => exact .fnil
  | fcons hp _ _ ih1 ih2 => exact .fcons (ScalarAt.up hm hp) ih1 ih2
  | lnil => exact .lnil
  | lcons _ _ ih1 ih2 => exact .lcons ih1 ih2

/-! ## The kinds -/

/-- Lean's array objects and integer words as further kinds of objects. -/
def arrKinds (R : RtCtx) (E : REnc) (I : IntRep) (hI : I.Up) : ObjKinds where
  is v := (E.arr v).isSome || (E.int v).isSome || (E.byt v).isSome
  At m v a := RX R E I m v a
  mono he h := h.mono he
  up hm h := h.up hI hm

/-- The context `R` with arrays and integers. -/
def RtCtx.withArr (R : RtCtx) (E : REnc) (I : IntRep) (hI : I.Up) : RtCtx :=
  { R with kinds := arrKinds R E I hI }

/-- The encodings decode constructor values only (`Array.mk`, `Int.ofNat`, `Int.negSucc`). -/
def REnc.OnCtor (E : REnc) : Prop := ∀ v, (∀ i os sc, v ≠ .ctor i os sc) → E.Plain v

theorem arrKinds_is_false {R : RtCtx} {E : REnc} {I : IntRep} {hI : I.Up} {v : IVal} :
    (R.withArr E I hI).kinds.is v = false ↔ E.Plain v := by
  simp [RtCtx.withArr, arrKinds, REnc.Plain, Option.isSome_eq_false_iff, and_assoc]

section
variable {R : RtCtx} {E : REnc} {I : IntRep} {hI : I.Up} {m : MemoryState}

mutual
theorem rx_of_robjA (hE : E.OnCtor) :
    ∀ (v : IVal) (a : Nat), RObj (R.withArr E I hI) m v a → RX R E I m v a
  | .erased, _, h => .erased (hE _ (by simp)) h
  | .num _, _, h => .num (hE _ (by simp)) h
  | .str _, _, h => h.elim
  | .ctor i os sc, a, h => by
    cases hk : (R.withArr E I hI).kinds.is (.ctor i os sc) with
    | true => exact (RObj_kind hk).mp h
    | false =>
      have hp := arrKinds_is_false.mp hk
      rcases (RObj_ctor hk).mp h with ⟨h1, h2, h3, rfl, rfl, h6, h7⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
      · exact .ctorBox hp h1 h2 h3 h6 h7
      · exact .ctor hp h1 h2 h3 (rxf_of_rfieldsA hE os _ h4) h5 h6
  | .pap f us, a, h => by
    rw [RObj] at h
    exact .pap (hE _ (by simp)) h.1 (rxf_of_rfieldsA hE us _ h.2.1) h.2.2
  | .jp .., _, h => h.elim

theorem rxf_of_rfieldsA (hE : E.OnCtor) :
    ∀ (vs : List IVal) (a : Nat), RFields (R.withArr E I hI) m vs a → RXF R E I m vs a
  | [], _, _ => .fnil
  | v :: vs, a, h => by
    rw [RFields] at h
    obtain ⟨⟨q, hq, hr⟩, hs⟩ := h
    exact .fcons hq (rx_of_robjA hE v q hr) (rxf_of_rfieldsA hE vs _ hs)
end

/-- A value of the kinds is related through its kind. -/
theorem robjA_of_kind (hE : E.OnCtor) {v : IVal} {a : Nat} (hv : ¬ E.Plain v)
    (h : RX R E I m v a) : RObj (R.withArr E I hI) m v a := by
  cases v with
  | ctor i os sc =>
    refine (RObj_kind ?_).mpr h
    cases hk : (R.withArr E I hI).kinds.is (.ctor i os sc) with
    | true => rfl
    | false => exact absurd (arrKinds_is_false.mp hk) hv
  | erased => exact absurd (hE _ (by simp)) hv
  | num => exact absurd (hE _ (by simp)) hv
  | str => exact absurd (hE _ (by simp)) hv
  | pap => exact absurd (hE _ (by simp)) hv
  | jp => exact absurd (hE _ (by simp)) hv

theorem robjA_of_rx (hE : E.OnCtor) {v : IVal} {a : Nat} (h : RX R E I m v a) :
    RObj (R.withArr E I hI) m v a := by
  induction h using RX.rec (motive_2 := fun vs a _ => RFields (R.withArr E I hI) m vs a)
      (motive_3 := fun _ _ _ => True) with
  | arr hv ha hl => exact robjA_of_kind hE (fun h => by rw [h.1] at hv; cases hv) (.arr hv ha hl)
  | int h1 h2 h3 => exact robjA_of_kind hE (fun h => by rw [h.2.1] at h2; cases h2) (.int h1 h2 h3)
  | byt h1 h2 h3 h4 => exact robjA_of_kind hE (fun h => by rw [h.2.2] at h3; cases h3) (.byt h1 h2 h3 h4)
  | erased _ h2 => rw [RObj]; exact h2
  | num _ h2 => rw [RObj]; exact h2
  | ctorBox hp h2 h3 h4 h5 h6 =>
    exact (RObj_ctor (arrKinds_is_false.mpr hp)).mpr (.inl ⟨h2, h3, h4, rfl, rfl, h5, h6⟩)
  | ctor hp h2 h3 h4 _ h6 h7 ih =>
    exact (RObj_ctor (arrKinds_is_false.mpr hp)).mpr (.inr ⟨h2, h3, h4, ih, h6, h7⟩)
  | pap _ h2 _ h4 ih => rw [RObj]; exact ⟨h2, ih, h4⟩
  | fnil => rw [RFields]; trivial
  | fcons hp _ _ ih1 ih2 => rw [RFields]; exact ⟨⟨_, hp, ih1⟩, ih2⟩
  | lnil => trivial
  | lcons => trivial

/-- **`RObj` with the kinds of arrays and integers is `RX`.** -/
theorem robj_withArr (hE : E.OnCtor) (v : IVal) (a : Nat) :
    RObj (R.withArr E I hI) m v a ↔ RX R E I m v a :=
  ⟨rx_of_robjA hE v a, robjA_of_rx hE⟩

end

/-! ## Allocation, read and write against the runtime contract -/

/-- The values (with their scalar fields inside their objects, `XVal`) related by `RObj` at the
    references `T` stay related. -/
def KeepsR (R : RtCtx) (T : List Nat) (M m : MemoryState) : Prop :=
  ∀ (v : IVal) (a : Nat), a ∈ T → XVal R v → RObj R M v a → RObj R m v a

section
variable {R : RtCtx} {E : REnc} {I : IntRep} {hI : I.Up}

mutual
/-- `XVal` reads only the widths of the context. -/
theorem xval_withArr : ∀ (v : IVal), XVal (R.withArr E I hI) v → XVal R v
  | .erased, _ => trivial
  | .num _, _ => trivial
  | .str _, _ => trivial
  | .ctor _ os _, h => ⟨h.1, xvals_withArr os h.2⟩
  | .pap _ us, h => xvals_withArr us h
  | .jp .., _ => trivial

theorem xvals_withArr : ∀ (vs : List IVal), XVals (R.withArr E I hI) vs → XVals R vs
  | [], _ => trivial
  | v :: vs, h => ⟨xval_withArr v h.1, xvals_withArr vs h.2⟩
end

theorem ExtendsX.keepsR (hE : E.OnCtor) {T : List Nat} {M m : MemoryState}
    (h : ExtendsX R E I T M m) : KeepsR (R.withArr E I hI) T M m :=
  fun v a ha hx hv => (robj_withArr hE v a).mpr
    (h.vals v a ha (xval_withArr v hx) ((robj_withArr hE v a).mp hv))

/-- **Allocation of an empty array**: the result is related to every encoding of `[]`. -/
theorem arrEmpty_robj (hE : E.OnCtor) {f : RtFn} (hf : ArrEmptyX R E I f) {T : List Nat}
    {M : MemoryState} {c : Pointer} {n : Nat} (hinv : HeapInv M) (hc : NatObj R.nat M (adr c) n) :
    OkOrFail (f #[ptrV c] M) fun r => KeepsR (R.withArr E I hI) T M r.1 ∧ HeapInv r.1 ∧
      ∃ p : Pointer, r.2 = #[ptrV p] ∧
        ∀ w, E.arr w = some [] → RObj (R.withArr E I hI) r.1 w (adr p) :=
  OkOrFail.mono (hf T M c n hinv hc) fun _ ⟨hx, hi, p, hp, hobj⟩ =>
    ⟨hx.keepsR hE, hi, p, hp, fun w hw => (robj_withArr hE w _).mpr (.arr hw hobj .lnil)⟩

/-- **Allocation of an array of `n` copies** of a held value. -/
theorem arrRepl_robj (hE : E.OnCtor) {f : RtFn} (hf : ArrReplX R E I f) {T : List Nat}
    {M : MemoryState} {c v : Pointer} {n : Nat} {vv : IVal} (hinv : HeapInv M)
    (hc : NatObj R.nat M (adr c) n) (hv : RObj (R.withArr E I hI) M vv (adr v))
    (hXv : XVal R vv) :
    OkOrFail (f #[ptrV c, ptrV v] M) fun r => KeepsR (R.withArr E I hI) T M r.1 ∧ HeapInv r.1 ∧
      ∃ p : Pointer, r.2 = #[ptrV p] ∧
        ∀ w, E.arr w = some (List.replicate n vv) → RObj (R.withArr E I hI) r.1 w (adr p) := by
  refine OkOrFail.mono (hf (adr v :: T) M c v n hinv hc) fun r ⟨hx, hi, p, hp, hobj⟩ =>
    ⟨(hx.sub fun b hb => by simp [hb]).keepsR hE, hi, p, hp, fun w hw =>
      (robj_withArr hE w _).mpr (.arr hw hobj (rxl_iff.mpr ⟨by simp, fun k h1 h2 => ?_⟩))⟩
  simp only [List.getElem_replicate]
  exact hx.vals _ _ (by simp) hXv ((robj_withArr hE vv _).mp hv)

/-- **The size**: the number of elements. -/
theorem arrSize_robj (hE : E.OnCtor) {f : RtFn} (hf : ArrSizeX R E I f) {T : List Nat}
    {M : MemoryState} {a : Pointer} {va : IVal} {xs : List IVal} (hinv : HeapInv M)
    (hva : E.arr va = some xs) (ha : RObj (R.withArr E I hI) M va (adr a)) :
    OkOrFail (f #[ptrV a] M) fun r => KeepsR (R.withArr E I hI) T M r.1 ∧ HeapInv r.1 ∧
      ∃ w : Pointer, r.2 = #[ptrV w] ∧
        RObj (R.withArr E I hI) r.1 (.num xs.length) (adr w) :=
  OkOrFail.mono (size_rx hf (T := T) hinv hva ((robj_withArr hE va _).mp ha) (hE _ (by simp)))
    fun _ ⟨hx, hi, w, hw, hn⟩ => ⟨hx.keepsR hE, hi, w, hw, (robj_withArr hE _ _).mpr hn⟩

/-- **Read** of the element `k` in bounds: the result is related to the element. -/
theorem arrFGet_robj (hE : E.OnCtor) {f : RtFn} (hf : ArrFGetX R E I f) {T : List Nat}
    {M : MemoryState} {a i : Pointer} {va : IVal} {xs : List IVal} {k : Nat} (hinv : HeapInv M)
    (hva : E.arr va = some xs) (ha : RObj (R.withArr E I hI) M va (adr a))
    (hi : NatObj R.nat M (adr i) k) (hk : k < xs.length) (hXs : XVals R xs) :
    OkOrFail (f #[ptrV a, ptrV i] M) fun r => KeepsR (R.withArr E I hI) T M r.1 ∧ HeapInv r.1 ∧
      ∃ x : Pointer, r.2 = #[ptrV x] ∧ RObj (R.withArr E I hI) r.1 xs[k] (adr x) := by
  have ha' := (robj_withArr hE va _).mp ha
  obtain ⟨ps, hobj, hxs⟩ := rx_arr_inv hva ha'
  obtain ⟨hkp, hrx⟩ := rxl_getElem hxs hk
  refine OkOrFail.mono (hf (ps ++ T) M a i ps k hinv hobj hi hkp) fun r ⟨hx, hi', x, hx2, hxk⟩ =>
    ⟨(hx.sub fun b hb => by simp [hb]).keepsR hE, hi', x, hx2, (robj_withArr hE _ _).mpr ?_⟩
  have hq : ps[k] = adr x := by rw [List.getElem?_eq_getElem hkp] at hxk; exact Option.some.inj hxk
  rw [← hq]
  exact hx.vals _ _ (List.mem_append_left _ (List.getElem_mem hkp))
    ((xvals_iff xs).1 hXs _ (List.getElem_mem hk)) hrx

/-- **Write** of the element `k` in bounds: the result is related to every encoding of the list
    with the element set. The runtime writes in place or copies; the condition `UpdOk` holds with
    count one (`updOk_of_count_one`). -/
theorem arrFSet_robj (hE : E.OnCtor) {f : RtFn} (hf : ArrFSetX R E I f) {T : List Nat}
    {M : MemoryState} {a i v : Pointer} {va vv : IVal} {xs : List IVal} {k : Nat}
    (hinv : HeapInv M) (hva : E.arr va = some xs) (ha : RObj (R.withArr E I hI) M va (adr a))
    (hi : NatObj R.nat M (adr i) k) (hk : k < xs.length)
    (hv : RObj (R.withArr E I hI) M vv (adr v)) (hXs : XVals R xs) (hXv : XVal R vv)
    (hu : ∀ ps, ArrObjAt M (adr a) ps → UpdOk R E I (T ++ adr v :: ps) M (adr a)) :
    OkOrFail (f #[ptrV a, ptrV i, ptrV v] M) fun r =>
      KeepsR (R.withArr E I hI) T M r.1 ∧ HeapInv r.1 ∧ ∃ p : Pointer, r.2 = #[ptrV p] ∧
        ∀ w, E.arr w = some (xs.set k vv) → RObj (R.withArr E I hI) r.1 w (adr p) :=
  OkOrFail.mono (fset_rx hf hinv hva ((robj_withArr hE va _).mp ha) hi hk
      ((robj_withArr hE vv _).mp hv) hXs hXv hu)
    fun _ ⟨hx, hi, p, hp, h⟩ => ⟨hx.keepsR hE, hi, p, hp, fun w hw =>
      (robj_withArr hE w _).mpr (h w hw)⟩

end

/-! ## Count one -/

/-- A cover of more addresses covers fewer, when they are closed under the entries' words. -/
theorem CoverX.sub {R : RtCtx} {I : IntRep} {M : MemoryState} {G : List CEnt} {P Q : Nat → Prop}
    (H : CoverX R I M G P) (hQ : ∀ a, Q a → P a)
    (hws : ∀ e ∈ G, Q e.a → ∀ q ∈ e.ws, Q q) : CoverX R I M G Q :=
  { H with
    valid := fun a h => H.valid a (hQ a h)
    ws := hws
    intLocal := fun a z h => H.intLocal a z (hQ a h) }

/-- The only reference to `c` is the first held one: no other held reference and no word of an
    entry is `c`. -/
theorem refs_one_iff {G : List CEnt} {S : List Nat} {c : Nat} (h : refs G (c :: S) c = 1) :
    c ∉ S ∧ ∀ e ∈ G, c ∉ e.ws := by
  rw [refs_cons_self] at h
  unfold refs at h
  refine ⟨fun hS => ?_, fun e he hc => ?_⟩
  · have := List.count_pos_iff.mpr hS; omega
  · have h1 := List.count_pos_iff.mpr hc
    have h2 := nat_le_sum_of_mem
      (List.mem_map.mpr ⟨e, he, rfl⟩ : e.ws.count c ∈ G.map fun e => e.ws.count c)
    omega

section
variable {R : RtCtx} {E : REnc} {I : IntRep} {hI : I.Up} {U : List CEnt} {m m₀ : MemoryState}
  {G : List CEnt} {S : List Nat} {g : CEnt}

/-- **Count one: nothing else depends on the object.** On a view of a counted heap whose held
    references are `g.a` and `S`, with count one for `g`: no value at `S` or at a word of an entry
    depends on the bytes of `g`'s object. -/
theorem unreached_of_count_one (H : CHeapX U m G (g.a :: S))
    (hv : CountView (G.map CEnt.a) m₀ m) (hcl : CClosed G (g.a :: S))
    (hI0 : ∀ m b z, ¬ I.At m b z) (hinv : HeapInv m₀)
    (hX : ∀ v xs, E.arr v = some xs → XVal R v → XVals R xs) (hg : g ∈ G)
    (h1 : refs G (g.a :: S) g.a = 1) : Unreached R E I (S ++ g.ws) m₀ g.a := by
  obtain ⟨hS, hw⟩ := refs_one_iff h1
  have hsub : ∀ a, CReach G (S ++ g.ws) a → CReach G (g.a :: S) a := by
    intro a h
    induction h with
    | root h =>
      rcases List.mem_append.mp h with h | h
      · exact .root (List.mem_cons_of_mem _ h)
      · exact .field hg (.root List.mem_cons_self) h
    | field he _ hq ih => exact .field he ih hq
  have hc := (coverX_of_cheapX (R := R) (I := I) H hv hcl hI0).sub hsub
    fun e he h q hq => .field he h hq
  intro m' hs v b hb hx hr
  refine rx_frame_cover hc hinv hX hs (fun e _ hP heq => ?_) v b hr (.root hb) hx
  rw [heq] at hP
  cases hP with
  | root h =>
    rcases List.mem_append.mp h with h | h
    · exact hS h
    · exact hw g hg h
  | field he _ hq => exact hw _ he hq

/-- **With count one the condition of the contract's updates holds** (`UpdOk`), for the other held
    references `S` and the words of the array. -/
theorem updOk_of_count_one (H : CHeapX U m G (g.a :: S))
    (hv : CountView (G.map CEnt.a) m₀ m) (hcl : CClosed G (g.a :: S))
    (hI0 : ∀ m b z, ¬ I.At m b z) (hinv : HeapInv m₀)
    (hX : ∀ v xs, E.arr v = some xs → XVal R v → XVals R xs) (hg : g ∈ G)
    (h1 : refs G (g.a :: S) g.a = 1) {T : List Nat} (hT : ∀ b ∈ T, b ∈ S ++ g.ws) :
    UpdOk R E I T m₀ g.a :=
  .inl ((unreached_of_count_one H hv hcl hI0 hinv hX hg h1).sub hT)

end

/-! ## The write in place -/

/-- The word stored for a pointer with the address `w`. -/
def wordV (w : Nat) : RuntimeValue := .int 64 (.val (BitVec.ofNat 64 w))

/-- The store of the word at the element `k` in a live object based at `a` succeeds and changes
    only the eight bytes of the element. -/
theorem arrStore_word {m : MemoryState} {a k w : Nat} {o : MemoryObject} (ho : o ∈ m.objects)
    (hol : o.live = true) (hob : o.base.toNat = a) (hos : arrDataOff (k + 1) ≤ o.size)
    (holt : a + o.size < 2 ^ 64) :
    ∃ m', m.llvmStore (ptrAt (a + arrDataOff k)) (wordV w) = .ok m' ∧
      ∀ x, x < 2 ^ 64 → (x < a + arrDataOff k ∨ a + arrDataOff k + 8 ≤ x) →
        m'.byte (UInt64.ofNat x) = m.byte (UInt64.ofNat x) := by
  unfold arrDataOff at hos
  have hlive : LiveHolds m (a + arrDataOff k) 8 :=
    ⟨o, ho, hol, by unfold arrDataOff; omega, by unfold arrDataOff; omega, by omega⟩
  obtain ⟨m', hs⟩ := llvmStore_i64_ok hlive (by unfold arrDataOff; omega) (BitVec.ofNat 64 w)
  have hsb : storeBytes (.int 64 (.val (BitVec.ofNat 64 w))) = 8 := rfl
  have hpa : (ptrAt (a + arrDataOff k)).address.toNat = a + arrDataOff k :=
    ptrAt_address (by unfold arrDataOff; omega)
  exact ⟨m', hs, fun x hx hd => llvmStore_byte_other hs hx
    (by rw [hsb, hpa]; unfold arrDataOff; omega) (by rw [hsb, hpa]; exact hd)⟩

/-- **The store of the element word `k`** of an array object, in a heap object based at the array:
    it succeeds, changes only the eight bytes of the element, and gives the array object with the
    element set, at the same address. -/
theorem arrStore_spec {m : MemoryState} {a k w : Nat} {ps : List Nat} {o : MemoryObject}
    (hinv : HeapInv m) (hobj : ArrObjAt m a ps) (hk : k < ps.length) (ho : o ∈ m.objects)
    (hol : o.live = true) (hob : o.base.toNat = a) (hos : arrDataOff (k + 1) ≤ o.size)
    (holt : a + o.size < 2 ^ 64) (hw : w < 2 ^ 64) :
    ∃ m', m.llvmStore (ptrAt (a + arrDataOff k)) (wordV w) = .ok m' ∧ InPlaceAt m m' a ∧
      HeapInv m' ∧ ArrObjAt m' a (ps.set k w) := by
  obtain ⟨hev, h7, h6, hsz, cap, hcap, hcw, hhh, hel⟩ := hobj
  obtain ⟨m', hs, hother⟩ := arrStore_word (w := w) ho hol hob hos holt
  unfold arrDataOff at hos
  have hobjs := (MemoryState.llvmStore_objects hs).1
  have hglob := (MemoryState.llvmStore_objects hs).2.1
  have hip : InPlaceAt m m' a := by
    refine ⟨hobjs, fun p s hp => by rw [globalAt_of_objects hobjs hglob p]; exact hp, hglob,
      fun b hb' => ⟨o, ho, hob, ?_, ?_⟩⟩ <;>
    · apply Classical.byContradiction
      intro hcon
      apply hb'
      have := hother b.toNat (UInt64.toNat_lt _) (by unfold arrDataOff at *; omega)
      simpa using this
  have hkeep : ∀ {y n w : Nat}, ScalarAt m y n w →
      (y + n ≤ a + arrDataOff k ∨ a + arrDataOff k + 8 ≤ y) → ScalarAt m' y n w :=
    fun {y n w} h hd => ScalarAt.of_bytes hobjs h fun j hj => by
      have := h.2.1.lt
      simp only [leBytes_length] at this
      exact hother (y + j) (by omega) (by omega)
  refine ⟨m', hs, hip, HeapInv.of_llvmStore hs hinv, ⟨hev,
    hkeep h7 (.inl (by unfold arrDataOff; omega)), hkeep h6 (.inl (by unfold arrDataOff; omega)),
    ?_, cap, by simpa using hcap, hkeep hcw (.inl (by unfold arrDataOff; omega)),
    hhh.of_llvmStore hs, fun j hj => ?_⟩⟩
  · rw [List.length_set]; exact hkeep hsz (.inl (by unfold arrDataOff; omega))
  · simp only [List.length_set] at hj
    by_cases hjk : j = k
    · subst hjk
      simp only [List.getElem_set_self]
      exact ⟨by simpa using hw, (hhh.of_llvmStore hs).sub (by unfold arrDataOff; omega)
        (by simp only [leBytes_length]; unfold arrDataOff at *; omega), fun i hi => by
          simp only [leBytes_length] at hi
          rw [leBytes_getElem]
          exact llvmStore_int_bytes' (by simp) hw (by unfold arrDataOff; omega) hs hi⟩
    · rw [List.getElem_set_ne (Ne.symm hjk)]
      refine hkeep (hel j hj) ?_
      unfold arrDataOff
      rcases Nat.lt_or_gt_of_ne hjk with h | h
      · left; omega
      · right; omega

section
variable {R : RtCtx} {E : REnc} {I : IntRep} {hI : I.Up} {U : List CEnt} {m m₀ : MemoryState}
  {G : List CEnt} {S : List Nat} {g : CEnt}

/-- **Write in place when the count is one.** In the counted memory `m`, whose held references are
    the array `g.a` and `S`, with count one for the array, the store of the word of a held value
    `vv` at the element `k` in bounds succeeds. In a view of the result, the object at the same
    address `g.a` is related to every encoding of the elements with `k` set to `vv`, and every
    value at a reference of `S` is kept. The count word is still one. -/
theorem arrStore_one (hE : E.OnCtor) (H : CHeapX U m G (g.a :: S))
    (hv : CountView (G.map CEnt.a) m₀ m) (hcl : CClosed G (g.a :: S))
    (hI0 : ∀ m b z, ¬ I.At m b z) (hinv : HeapInv m₀)
    (hX : ∀ v xs, E.arr v = some xs → XVal R v → XVals R xs) (hg : g ∈ G)
    (harr : CArr m g 1) (h1 : refs G (g.a :: S) g.a = 1)
    {va vv : IVal} {xs : List IVal} {k w : Nat} (hva : E.arr va = some xs)
    (ha : RObj (R.withArr E I hI) m₀ va g.a) (hk : k < xs.length) (hwS : w ∈ S)
    (hw : w < 2 ^ 64) (hr : RObj (R.withArr E I hI) m₀ vv w) (hXs : XVals R xs)
    (hXv : XVal R vv) :
    ∃ m' m₀', m.llvmStore (ptrAt (g.a + arrDataOff k)) (wordV w) = .ok m' ∧
      CountView (G.map CEnt.a) m₀' m' ∧ HeapInv m₀' ∧
      (∀ u, E.arr u = some (xs.set k vv) → RObj (R.withArr E I hI) m₀' u g.a) ∧
      KeepsR (R.withArr E I hI) S m₀ m₀' ∧ BytesVal m' g.a 4 1 := by
  obtain ⟨ps, hobj, hxs⟩ := rx_arr_inv hva ((robj_withArr hE va _).mp ha)
  have hkp : k < ps.length := hxs.length ▸ hk
  have hcov := coverX_of_cheapX (R := R) (I := I) H hv hcl hI0
  obtain ⟨o, hoi, hol, hof, hob, hos, holt⟩ := harr.obj
  have hpos := (hcov.obj g hg).1
  -- the words of the array are the words of its entry
  have hpsw := hcov.arrWs g hg ps hobj
  have hin : arrDataOff (k + 1) ≤ g.s := by
    obtain ⟨-, -, -, -, cap, hcap, -, hhh, -⟩ := hobj
    have := hcov.read_in hg (by omega) hhh
    unfold arrDataOff at *; omega
  have ho := Array.mem_of_getElem? hoi
  obtain ⟨m', hs, hother⟩ := arrStore_word (w := w) ho hol hob (by rw [hos]; exact hin)
    (by rw [hos]; exact holt)
  obtain ⟨m₀', hs₀, hip, hinv', hobj'⟩ := arrStore_spec hinv hobj hkp
    (by rw [hv.objects]; exact ho) hol hob (by rw [hos]; exact hin) (by rw [hos]; exact holt) hw
  have hun := unreached_of_count_one H hv hcl hI0 hinv hX hg h1
  have hx : ExtendsX R E I (S ++ g.ws) m₀ m₀' := inplace_extendsX hip hun
  refine ⟨m', m₀', hs, hv.store_int (.inr (.inr (.inr rfl)))
    (by unfold arrDataOff at *; omega) (by unfold arrDataOff at *; omega) hs hs₀, hinv',
    fun u hu => (robj_withArr hE u _).mpr (.arr hu hobj' (rxl_set
      (rxl_frame hx (fun q hq => List.mem_append_right _ (hpsw q hq)) hXs hxs) k
      (hx.vals _ _ (List.mem_append_left _ hwS) hXv ((robj_withArr hE vv _).mp hr)))),
    (hx.sub fun b hb => List.mem_append_left _ hb).keepsR hE,
    harr.count.congr fun j hj => hother _
      (by unfold arrDataOff at hin; omega) (.inl (by unfold arrDataOff; omega))⟩

end

end PureVeir.Proof
