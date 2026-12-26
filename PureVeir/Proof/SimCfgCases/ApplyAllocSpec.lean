module

public import PureVeir.Proof.SimCfgCases.ApplyAlloc
public import PureVeir.Proof.Apply
public import PureVeir.Proof.GenOps
import all Veir.Interpreter.Memory

/-!
# The specification of `pg_apply_1` for every allocator meeting the clause

`apply_partialAt` is the Lean-runtime `apply_partial` (`Apply.lean`) for a new object placed as the
allocation clause states (`AllocAt`: appended, aligned, above the arena, disjoint from the live
objects) in place of VeIR's `MemoryState.alloc`: the copy of the closure and the two stores keep
the live objects' bytes because the new object is disjoint from them. `allocVia_allocAt`: an
allocation through an oracle whose `pg_alloc` meets `AllocSpecN` is placed so.
`pg_apply_1_specO` is `pg_apply_1_spec` for the model allocating through the oracle
(`applyOneFnO`), for every oracle whose `pg_alloc` meets the clause.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

theorem apply_partialAt {R : RtCtx} {m m1 m2 m3 m4 : MemoryState} {f : Lean.Name}
    {us : List IVal} {v : IVal} {c x d : Pointer}
    (hinv : HeapInv m) (hclo : ClosureAt m c.address.toNat (R.cloSym f) (R.arity f) us.length)
    (hfs : RFields R m us (c.address.toNat + cloObjOff 0)) (hx : RObj R m v x.address.toNat)
    (hnf : us.length + 1 < R.arity f) (har : R.arity f < 2 ^ 16)
    (ha : AllocAt m (UInt64.ofNat (cloObjOff us.length + 8)).toNat m1 d)
    (hm : m1.memcpy d c (cloObjOff us.length) = .ok m2)
    (hs3 : m2.llvmStore (ptrAt (d.address.toNat + cloNumFixedOff))
      (.int 16 (.val (BitVec.ofNat 16 (us.length + 1)))) = .ok m3)
    (hs4 : m3.llvmStore (ptrAt (d.address.toNat + cloObjOff us.length)) (.addr (.val x)) = .ok m4) :
    Extends m m4 ∧ HeapInv m4 ∧ RObj R m4 (.pap f (us ++ [v])) d.address.toNat := by
  set_option maxHeartbeats 800000 in
  have hco : ∀ k, cloObjOff k = 24 + 8 * k := fun _ => rfl
  have hsz : cloObjOff us.length + 8 < 2 ^ 64 := by rw [hco]; omega
  have hn : (UInt64.ofNat (cloObjOff us.length + 8)).toNat = cloObjOff us.length + 8 :=
    UInt64.toNat_ofNat_of_lt' hsz
  obtain ⟨he1, hinv1⟩ := extends_allocAt hinv ha
  have hhold1 := allocAt_heapHolds ha
  rw [hn] at hhold1
  have hbyte : ∀ a, m1.byte a = m.byte a := by rw [ha.1]; intro a; rfl
  obtain ⟨hm1, hlt, hdisj, h16, -⟩ := ha
  rw [hn] at hlt hdisj
  generalize hD : d.address.toNat = D at hhold1 hlt hdisj hs3 hs4 h16
  generalize hC : c.address.toNat = C at hclo hfs
  have hc1 := hco us.length
  have hc0 := hco 0
  have hcH := hclo.heapHolds
  -- the closure `c` is a live object of `m`, disjoint from the new object
  have hCD : C + cloObjOff us.length ≤ D ∨ D + (cloObjOff us.length + 8) ≤ C := by
    obtain ⟨o, ho, hl, -, h1, h2, -⟩ := hcH
    rcases hdisj o ho hl with h | h <;> omega
  have hCb : C + cloObjOff us.length < 2 ^ 64 := by
    obtain ⟨o, ho, hl, -, h1, h2, h3⟩ := hcH; omega
  have hfresh : ∀ b, HeapHolds m b 1 →
      (b < D ∨ D + (cloObjOff us.length + 8) ≤ b) ∧ b < 2 ^ 64 := fun b hb => by
    obtain ⟨o, ho, hl, -, h1, h2, h3⟩ := hb
    refine ⟨?_, by omega⟩
    rcases hdisj o ho hl with h | h <;> omega
  -- the copy
  rw [memcpy_eq _ _ _ _ (by rw [hD, hC]; omega)] at hm
  obtain ⟨ho2, hg2, hb2, hcp2⟩ := copyLoop_spec d c _ hm List.nodup_range'
    (fun i hi => by simp [List.mem_range'] at hi; rw [hD, hC]; omega)
    (fun i hi j hj => by simp [List.mem_range'] at hi hj; rw [hD, hC]; omega)
  have he2 : Extends m m2 := he1.of_bytes ho2 hg2 fun b hb => hb2 b (by
    obtain ⟨o, -, -, -, h1, h2, h3⟩ := hb; omega) (fun i hi => by
      have := hfresh b hb; simp [List.mem_range'] at hi; rw [hD]; omega)
  obtain ⟨he3, ho3, hg3, hb3⟩ := store_freshD he2 hs3 (by simp [storeBytes, cloNumFixedOff]; omega)
    (by simp [cloNumFixedOff]; omega) fun b hb => by
      have := hfresh b hb; simp [cloNumFixedOff, storeBytes]; omega
  obtain ⟨he4, ho4, hg4, hb4⟩ := store_freshD he3 hs4 (by simp [storeBytes]; rw [hco]; omega)
    (by rw [hco]; omega) fun b hb => by
      have := hfresh b hb; simp only [storeBytes]; rw [hco]; omega
  have hhold4 : HeapHolds m4 D (cloObjOff us.length + 8) := by
    unfold HeapHolds; rw [ho4, ho3, ho2]; exact hhold1
  have hinv4 : HeapInv m4 := by
    have h2 : HeapInv m2 := by unfold HeapInv GlobalsInRange; rw [ho2, hg2]; exact hinv1
    exact HeapInv.of_llvmStore hs4 (HeapInv.of_llvmStore hs3 h2)
  -- a clean byte of `c` at offset `i` (outside `m_num_fixed`) is at offset `i` of `d`
  have hcopy : ∀ i < cloObjOff us.length, (i < 18 ∨ 20 ≤ i) → ∀ w,
      m.byte (UInt64.ofNat (C + i)) = ⟨w, 0⟩ → m4.byte (UInt64.ofNat (D + i)) = ⟨w, 0⟩ := by
    intro i hi hi' w hw
    rw [hb4 _ (by omega) (.inl (by rw [hco] at hi ⊢; omega)),
      hb3 _ (by omega) (by simp [cloNumFixedOff, storeBytes]; omega)]
    have := hcp2 i (by simp [List.mem_range']; exact hi) w (by rw [hC, hbyte]; exact hw)
    rwa [hD] at this
  obtain ⟨hhd, ⟨fp, hfp, hga⟩, hari, hnfi, -⟩ := hclo
  refine ⟨he4, hinv4, ?_⟩
  rw [RObj]
  refine ⟨⟨⟨hhd.1, hhd.2.1, scalarAt_transfer hhd.2.2.1 (hhold4.sub (by omega) (by rw [hco]; omega))
      fun i hi w hw => hcopy i (by rw [hco]; omega) (by omega) w hw, by omega⟩,
    ⟨fp, scalarAt_transfer hfp (hhold4.sub (by simp [cloFunOff]) (by simp [cloFunOff]; rw [hco]; omega))
      (fun i hi w hw => by
        have := hcopy (cloFunOff + i) (by simp [cloFunOff]; rw [hco]; omega) (by simp [cloFunOff]; omega) w
          (by rw [← Nat.add_assoc]; exact hw)
        rwa [← Nat.add_assoc] at this), he4.globalAt _ _ hga⟩,
    scalarAt_transfer hari (hhold4.sub (by simp [cloArityOff]) (by simp [cloArityOff]; rw [hco]; omega))
      (fun i hi w hw => by
        have := hcopy (cloArityOff + i) (by simp [cloArityOff]; rw [hco]; omega) (by simp [cloArityOff]; omega) w
          (by rw [← Nat.add_assoc]; exact hw)
        rwa [← Nat.add_assoc] at this),
    ⟨by simp; omega, hhold4.sub (by simp [cloNumFixedOff]) (by simp [cloNumFixedOff]; rw [hco]; omega),
      fun j hj => ?_⟩,
    hhold4.sub (Nat.le_refl _) (by simp [hco]; omega)⟩, ?_, by simp; omega⟩
  · -- `m_num_fixed`: the store of `nf + 1`
    simp only [leBytes_length] at hj
    rw [leBytes_getElem, hb4 _ (by simp [cloNumFixedOff]; omega)
      (.inl (by simp [cloNumFixedOff]; rw [hco]; omega)), List.length_append, List.length_singleton]
    exact llvmStore_int_bytes' (by simp) (by omega) (by simp [cloNumFixedOff]; omega) hs3 (by omega)
  · -- the arguments: those of `c`, then `x`
    rw [RFields_iff] at hfs ⊢
    intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_ge k us.length with hk' | hk'
    · obtain ⟨q, hq, hr⟩ := hfs k hk'
      refine ⟨q, scalarAt_transfer hq (hhold4.sub (by simp [hco]; omega) (by simp [hco]; omega))
        (fun i hi w hw => ?_), by
          rw [List.getElem_append_left hk']; exact RObj_mono_ext he4 _ _ hr⟩
      have := hcopy (cloObjOff 0 + 8 * k + i) (by simp [hco]; omega) (by simp [hco]; omega) w
        (by rw [show C + (cloObjOff 0 + 8 * k + i) = C + cloObjOff 0 + 8 * k + i by omega]; exact hw)
      rwa [show D + (cloObjOff 0 + 8 * k + i) = D + cloObjOff 0 + 8 * k + i by omega] at this
    · have hk2 : k = us.length := by omega
      subst hk2
      refine ⟨x.address.toNat, ⟨UInt64.toNat_lt _, hhold4.sub (by simp [hco]; omega) (by simp [hco]; omega),
        fun j hj => ?_⟩, by simpa using RObj_mono_ext he4 _ _ hx⟩
      simp only [leBytes_length] at hj
      rw [leBytes_getElem]
      have := llvmStore_ptr_bytes hs4 hj
      rw [ptrAt_add (by rw [hco]; omega)] at this
      rw [show D + cloObjOff 0 + 8 * us.length + j = D + cloObjOff us.length + j by simp [hco]; omega]
      exact this


/-- **An allocation through an oracle whose `pg_alloc` meets the clause is placed as `AllocAt`
states.** -/
theorem allocVia_allocAt {call : CallOracle} (hA : AllocSpecN (call (sym "pg_alloc"))) {n : Nat}
    (hn : n < 2 ^ 64) {m m1 : MemoryState} {d : Pointer} (h : allocVia call n m = .ok (m1, d)) :
    AllocAt m (UInt64.ofNat n).toNat m1 d := by
  unfold allocVia at h
  obtain ⟨⟨m1', rs⟩, hc, h⟩ := Interp.bind_eq_ok h
  rcases hA n m hn with ⟨op, hf⟩ | ⟨r, hr, m₁, P, hrP, hat⟩
  · rw [hc] at hf; cases hf
  · rw [hc] at hr; cases hr
    simp only [Prod.mk.injEq] at hrP
    obtain ⟨rfl, rfl⟩ := hrP
    simp only [List.toList_toArray] at h
    simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hat

/-- **`pg_apply_1_spec` for the model allocating through the oracle**, for every oracle whose
`pg_alloc` meets the allocation clause. -/
theorem pg_apply_1_specO {R : RtCtx} {P : IProg} {call : CallOracle} {n : Nat}
    {ty16 tyPtr : TypeAttr} {sg : IntegerType.Signedness} {pa : LLVM.PointerType}
    (h16 : ty16.val = .integerType ⟨16, sg⟩) (hptr : tyPtr.val = .llvmPointerType pa)
    {m m' : MemoryState} {f : Lean.Name} {us : List IVal} {v w : IVal} {c x : Pointer}
    {rs : Array RuntimeValue}
    (hinv : HeapInv m) (hc : RObj R m (.pap f us) c.address.toNat)
    (hx : RObj R m v x.address.toNat)
    (hlt : us.length < R.arity f) (har : R.arity f < 2 ^ 16)
    (hP : P.arity? f = some (R.arity f)) (hspec : CloSpec R P call f n)
    (hAl : AllocSpecN (call (sym "pg_alloc")))
    (hrun : applyOneFnO call ty16 tyPtr #[.addr (.val c), .addr (.val x)] m = .ok (m', rs))
    (hsrc : applyVal P (n + 1) (.pap f us) [v] = .ok w) :
    Extends m m' ∧ HeapInv m' ∧ ∃ r, rs = #[.addr (.val r)] ∧ RObj R m' w r.address.toNat := by
  simp only [applyOneFnO] at hrun
  obtain ⟨⟨mb, r⟩, hb, hrun⟩ := Interp.bind_eq_ok hrun
  simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  -- the body runs one call deeper
  have hed := extends_depth m (m.depth + 1)
  have hinvd := heapInv_depth hinv (m.depth + 1)
  generalize hmd : ({ m with depth := m.depth + 1 } : MemoryState) = md at hed hinvd hb
  have hcd := RObj_mono_ext hed _ _ hc
  have hxd := RObj_mono_ext hed _ _ hx
  rw [RObj] at hcd
  obtain ⟨hclo, hfs, -⟩ := hcd
  obtain ⟨-, -, hari, hnfi, -⟩ := hclo
  simp only [applyOneBodyO] at hb
  rw [llvmLoad_i16_of_halfAt hari (by simp [cloArityOff]) h16,
    llvmLoad_i16_of_halfAt hnfi (by simp [cloNumFixedOff]) h16] at hb
  simp only [Interp.bind_ok] at hb
  have hart : (BitVec.ofNat 16 (R.arity f)).toNat = R.arity f := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt har
  have hnft : (BitVec.ofNat 16 us.length).toNat = us.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hart, hnft] at hb
  have hpop := extends_popFrame mb m.depth
  by_cases hcase : us.length + 1 < R.arity f
  · -- partial application
    rw [if_pos hcase] at hb
    obtain ⟨⟨m1, d⟩, ha, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m2, hm, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m3, hs3, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m4, hs4, hb⟩ := Interp.bind_eq_ok hb
    simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hw : w = .pap f (us ++ [v]) := by
      rw [PureVeir.Impure.applyVal_pap_partial P n f us [v] (R.arity f) (by simp) hP
        (by simp; omega)] at hsrc
      cases hsrc; rfl
    subst hw
    have hsz : cloObjOff us.length + 8 < 2 ^ 64 := by simp [cloObjOff]; omega
    have ha' := allocVia_allocAt hAl hsz ha
    obtain ⟨he4, hinv4, hr⟩ := apply_partialAt hinvd (by
      obtain ⟨h1, h2, h3, h4, h5⟩ := (RObj_mono_ext hed _ _ hc).1; exact ⟨h1, h2, h3, h4, h5⟩)
      hfs hxd hcase har ha' hm hs3 hs4
    exact ⟨hed.trans (he4.trans hpop), heapInv_popFrame hinv4 _, d, rfl,
      RObj_mono_ext hpop _ _ hr⟩
  · -- saturated application
    rw [if_neg hcase] at hb
    have hsat : us.length + 1 = R.arity f := by omega
    obtain ⟨⟨m1, arr⟩, ha, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m2, hm, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m3, hs3, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨vf, hl, hb⟩ := Interp.bind_eq_ok hb
    match vf, hl, hb with
    | .addr (.val fp), hl, hb =>
      simp only at hb
      cases hgs : m3.globalAt? fp with
      | none => rw [hgs] at hb; cases hb
      | some s =>
        rw [hgs] at hb
        simp only at hb
        obtain ⟨⟨m4, rs4⟩, hcall, hb⟩ := Interp.bind_eq_ok hb
        simp only at hb
        match hr4 : rs4.toList, hb with
        | [r4], hb =>
          simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          have hsrc' := applyVal_pap_sat hP hsat hsrc
          obtain ⟨he4, hinv4, q, hq, hr⟩ := apply_full hptr hinvd
            (RObj_mono_ext hed _ _ hc).1 hfs hxd hsat har hspec ha hm hs3 hl hgs hcall hsrc'
          subst hq
          simp only [List.toList_toArray] at hr4
          cases hr4
          exact ⟨hed.trans (he4.trans hpop), heapInv_popFrame hinv4 _, q, rfl,
            RObj_mono_ext hpop _ _ hr⟩
        | [], hb => simp at hb
        | _ :: _ :: _, hb => simp at hb
    | .addr .poison, _, hb => simp at hb
    | .int _ _, _, hb => simp at hb


theorem allocVia_noUB {call : CallOracle} (hA : AllocSpecN (call (sym "pg_alloc"))) {n : Nat}
    (hn : n < 2 ^ 64) (m : MemoryState) : NoUB (allocVia call n m) := by
  intro op h
  unfold allocVia at h
  rcases hA n m hn with ⟨op', hf⟩ | ⟨r, hr, -⟩
  · rw [hf] at h; cases h
  · rw [hr] at h
    obtain ⟨m', rs⟩ := r
    simp only [Interp.bind_ok] at h
    split at h <;> cases h

/-- **`pg_apply_1_total` for the model allocating through the oracle**, for every oracle whose
`pg_alloc` meets the allocation clause. -/
theorem pg_apply_1_totalO {R : RtCtx} {P : IProg} {call : CallOracle} {n : Nat}
    {ty16 tyPtr : TypeAttr} {sg : IntegerType.Signedness} {pa : LLVM.PointerType}
    (h16 : ty16.val = .integerType ⟨16, sg⟩) (hptr : tyPtr.val = .llvmPointerType pa)
    {m : MemoryState} {f : Lean.Name} {us : List IVal} {v w : IVal} {c x : Pointer}
    (hinv : HeapInv m) (hc : RObj R m (.pap f us) c.address.toNat)
    (hx : RObj R m v x.address.toNat)
    (hlt : us.length < R.arity f) (har : R.arity f < 2 ^ 16)
    (hP : P.arity? f = some (R.arity f)) (hspec : CloSpecT R P call f n)
    (hAl : AllocSpecN (call (sym "pg_alloc")))
    (hsrc : applyVal P (n + 1) (.pap f us) [v] = .ok w) :
    OkOrFail (applyOneFnO call ty16 tyPtr #[.addr (.val c), .addr (.val x)] m)
      fun (m', rs) => Extends m m' ∧ HeapInv m' ∧
        ∃ r, rs = #[.addr (.val r)] ∧ RObj R m' w r.address.toNat := by
  refine okOrFail_of_noUB ?_ fun ⟨m', rs⟩ hrun =>
    pg_apply_1_specO h16 hptr hinv hc hx hlt har hP hspec.cloSpec hAl hrun hsrc
  -- no UB
  simp only [applyOneFnO]
  refine NoUB.bind ?_ fun _ _ => NoUB.ok _
  have hed := extends_depth m (m.depth + 1)
  have hinvd := heapInv_depth hinv (m.depth + 1)
  generalize ({ m with depth := m.depth + 1 } : MemoryState) = md at hed hinvd
  have hcd := RObj_mono_ext hed _ _ hc
  have hxd := RObj_mono_ext hed _ _ hx
  rw [RObj] at hcd
  obtain ⟨hclo, hfs, -⟩ := hcd
  have hclo' := hclo
  obtain ⟨-, -, hari, hnfi, hcH⟩ := hclo
  have hco : ∀ k, cloObjOff k = 24 + 8 * k := fun _ => rfl
  have hc1 := hco us.length
  have hC0 : c.address.toNat ≠ 0 := hinvd.base_pos hcH (by rw [hco]; omega)
  have hClt := hcH.lt
  simp only [applyOneBodyO]
  rw [llvmLoad_i16_of_halfAt hari (by simp [cloArityOff]) h16,
    llvmLoad_i16_of_halfAt hnfi (by simp [cloNumFixedOff]) h16]
  simp only [Interp.bind_ok]
  have hart : (BitVec.ofNat 16 (R.arity f)).toNat = R.arity f := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt har
  have hnft : (BitVec.ofNat 16 us.length).toNat = us.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [hart, hnft]
  split
  · -- partial application
    rename_i hcase
    have hsz : cloObjOff us.length + 8 < 2 ^ 64 := by rw [hco]; omega
    refine NoUB.bind (allocVia_noUB hAl hsz _) fun ⟨m1, d⟩ ha0 => ?_
    have ha := allocVia_allocAt hAl hsz ha0
    have hn : (UInt64.ofNat (cloObjOff us.length + 8)).toNat = cloObjOff us.length + 8 :=
      UInt64.toNat_ofNat_of_lt' hsz
    have hhold1 := allocAt_heapHolds ha
    rw [hn] at hhold1
    have hdisj := ha.2.2.1
    have hlt1 := ha.2.1
    have hD0 := ha.2.2.2.2
    rw [hn] at hlt1 hdisj
    have hCD : c.address.toNat + cloObjOff us.length ≤ d.address.toNat ∨
        d.address.toNat + (cloObjOff us.length + 8) ≤ c.address.toNat := by
      obtain ⟨o, ho, hl, -, h1, h2, -⟩ := hcH
      rcases hdisj o ho hl with h | h <;> omega
    have hcH1 : HeapHolds m1 c.address.toNat (cloObjOff us.length) := hcH.mono (extends_allocAt hinvd ha).1
    obtain ⟨m2, hm⟩ : ∃ m2, m1.memcpy d c (cloObjOff us.length) = .ok m2 := by
      rw [memcpy_eq _ _ _ _ (by omega)]
      apply copyLoop_ok
      intro i hi
      simp [List.mem_range'] at hi
      exact ⟨(LiveHolds.of_heapHolds hhold1).sub (by omega) (by omega),
        (LiveHolds.of_heapHolds hcH1).sub (by omega) (by omega), by omega, by omega⟩
    have ho2 := (copyLoop_spec d c _ (by rwa [memcpy_eq _ _ _ _ (by omega)] at hm)
      List.nodup_range' (fun i hi => by simp [List.mem_range'] at hi; omega)
      (fun i hi j hj => by simp [List.mem_range'] at hi hj; omega)).1
    rw [hm]
    simp only [Interp.bind_ok]
    have hl2 : LiveHolds m2 d.address.toNat (cloObjOff us.length + 8) :=
      (LiveHolds.of_heapHolds hhold1).congr ho2
    obtain ⟨m3, hs3⟩ := llvmStore_i16_ok (a := d.address.toNat + cloNumFixedOff) (hl2.sub (by simp [cloNumFixedOff]) (by simp [cloNumFixedOff]; omega))
      (by simp [cloNumFixedOff]) (BitVec.ofNat 16 (us.length + 1))
    rw [hs3]
    simp only [Interp.bind_ok]
    obtain ⟨m4, hs4⟩ := llvmStore_ptr_ok (a := d.address.toNat + cloObjOff us.length) ((hl2.congr (MemoryState.llvmStore_objects hs3).1).sub
      (by omega) (by omega)) (by omega) x
    rw [hs4]
    exact NoUB.ok _
  · -- saturated application
    rename_i hcase
    have hsat : us.length + 1 = R.arity f := by omega
    have hc0 := hco 0
    refine NoUB.bind (fun op h => MemoryState.alloc_ne_ub _ _ _ op h) fun ⟨m1, arr⟩ ha => ?_
    have hsz : 8 * R.arity f < 2 ^ 64 := by omega
    have hn : (UInt64.ofNat (8 * R.arity f)).toNat = 8 * R.arity f := UInt64.toNat_ofNat_of_lt' hsz
    obtain ⟨hm1, hlt1, hpast, -, harena⟩ := alloc_ok ha
    rw [hn] at hlt1
    have hlive1 : LiveHolds m1 arr.address.toNat (8 * R.arity f) := by
      rw [hm1]
      exact ⟨_, Array.mem_push_self, rfl, Nat.le_refl _, by simp only [hn]; omega,
        by simp only [hn]; omega⟩
    have hCA : c.address.toNat + cloObjOff us.length < arr.address.toNat := by
      obtain ⟨o, ho, -, -, h1, h2, -⟩ := hcH
      have := hpast o ho; omega
    have hcH1 : HeapHolds m1 c.address.toNat (cloObjOff us.length) := hcH.mono (extends_alloc hinvd ha).1
    have hsrcA : (ptrAt (c.address.toNat + cloObjOff 0)).address.toNat = c.address.toNat + cloObjOff 0 :=
      ptrAt_address (by omega)
    obtain ⟨m2, hm⟩ : ∃ m2, m1.memcpy arr (ptrAt (c.address.toNat + cloObjOff 0)) (8 * us.length) = .ok m2 := by
      rw [memcpy_eq _ _ _ _ (by rw [hsrcA]; omega)]
      apply copyLoop_ok
      intro i hi
      simp [List.mem_range'] at hi
      rw [hsrcA]
      exact ⟨hlive1.sub (by omega) (by omega),
        (LiveHolds.of_heapHolds hcH1).sub (by omega) (by omega), by omega,
        by simp [hco]⟩
    have ho2 := (copyLoop_spec arr _ _ (by rwa [memcpy_eq _ _ _ _ (by rw [hsrcA]; omega)] at hm)
      List.nodup_range' (fun i hi => by simp [List.mem_range'] at hi; rw [hsrcA]; omega)
      (fun i hi j hj => by simp [List.mem_range'] at hi hj; rw [hsrcA]; omega)).1
    rw [hm]
    simp only [Interp.bind_ok]
    obtain ⟨m3, hs3⟩ := llvmStore_ptr_ok (a := arr.address.toNat + 8 * us.length) ((hlive1.congr ho2).sub (by omega) (by omega))
      (by omega) x
    rw [hs3]
    simp only [Interp.bind_ok]
    obtain ⟨he3, hinv3, hargs⟩ := apply_full_pre hinvd hclo' hfs hxd hsat har ha hm hs3
    obtain ⟨-, ⟨fp0, hfp0, hga⟩, -, -, -⟩ := hclo'.mono he3
    rw [llvmLoad_ptr_of_wordAt hfp0 (by simp [cloFunOff]) hptr]
    simp only [Interp.bind_ok, hga]
    have hsrc' := applyVal_pap_sat hP hsat hsrc
    obtain ⟨hnub, hok⟩ := hspec m3 arr (us ++ [v]) w hinv3 (by simp [hsat]) hargs hsrc'
    refine NoUB.bind hnub fun ⟨m4, rs⟩ hcall => ?_
    obtain ⟨-, -, r, rfl, -⟩ := hok m4 rs hcall
    exact NoUB.ok _


end PureVeir.Proof
