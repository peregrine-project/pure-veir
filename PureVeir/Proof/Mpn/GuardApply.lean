module

public import PureVeir.Proof.Mpn.Guard
import all Veir.Interpreter.Memory

/-!
# The models of the application functions on the memories of a run

`pg_apply_1` (`applyOneFnP`), `pg_apply_n` (`applyNFnM`) and the wrappers (`applyWrapM`): under an
oracle that keeps `NLA` and the depth they keep them (`…_nla`), and under two oracles that agree on
the memories with `NLA` they agree there (`…_eqNLA`).
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

/-! ## `pg_apply_1` -/

theorem applyOneBodyP_nla {c : CallOracle} (hc : OracleNLA c) {t16 tp : TypeAttr} {p : Pointer}
    {x : LLVM.Ptr} {m : MemoryState} {r : MemoryState × RuntimeValue} (hm : NLA m)
    (h : RtHandlers.applyOneBodyP c t16 tp p x m = .ok r) : NLA r.1 ∧ r.1.depth = m.depth := by
  unfold RtHandlers.applyOneBodyP at h
  obtain ⟨v1, -, h⟩ := Interp.bind_eq_ok h
  split at h
  rotate_left
  · cases h
  obtain ⟨v2, -, h⟩ := Interp.bind_eq_ok h
  split at h
  rotate_left
  · cases h
  split at h
  · obtain ⟨⟨m1, d⟩, h1, h⟩ := Interp.bind_eq_ok h
    obtain ⟨m2, h2, h⟩ := Interp.bind_eq_ok h
    obtain ⟨m3, h3, h⟩ := Interp.bind_eq_ok h
    obtain ⟨m4, h4, h⟩ := Interp.bind_eq_ok h
    cases h
    obtain ⟨n1, d1⟩ := allocNone_nla hm h1
    obtain ⟨n2, d2⟩ := memcpy_nla n1 h2
    obtain ⟨n3, d3⟩ := llvmStore_nla n2 h3
    obtain ⟨n4, d4⟩ := llvmStore_nla n3 h4
    exact ⟨n4, d4.trans (d3.trans (d2.trans d1))⟩
  · obtain ⟨⟨m1, d⟩, h1, h⟩ := Interp.bind_eq_ok h
    obtain ⟨m2, h2, h⟩ := Interp.bind_eq_ok h
    obtain ⟨m3, h3, h⟩ := Interp.bind_eq_ok h
    obtain ⟨n1, d1⟩ := alloc_nla hm h1
    obtain ⟨n2, d2⟩ := memcpy_nla n1 h2
    obtain ⟨n3, d3⟩ := llvmStore_nla n2 h3
    obtain ⟨v3, -, h⟩ := Interp.bind_eq_ok h
    split at h
    rotate_left
    · cases h
    split at h
    rotate_left
    · cases h
    obtain ⟨⟨m4, rs⟩, h4, h⟩ := Interp.bind_eq_ok h
    obtain ⟨n4, d4⟩ := hc _ _ _ _ h4 n3
    simp only at h
    split at h
    · cases h; exact ⟨n4, d4.trans (d3.trans (d2.trans d1))⟩
    · cases h

theorem applyOneFnP_nla {c : CallOracle} (hc : OracleNLA c) {t16 tp : TypeAttr}
    {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue} (hm : NLA m)
    (h : RtHandlers.applyOneFnP c t16 tp a m = .ok r) : NLA r.1 ∧ r.1.depth = m.depth := by
  unfold RtHandlers.applyOneFnP at h
  split at h
  · obtain ⟨⟨m1, rv⟩, h1, h⟩ := Interp.bind_eq_ok h
    cases h
    obtain ⟨n1, d1⟩ := applyOneBodyP_nla hc hm.depth_succ h1
    exact ⟨popFrame_nla n1 d1, rfl⟩
  · cases h
  · cases h

theorem applyOneFnP_eqNLA {c c' : CallOracle} (hE : EqNLA c c') (t16 tp : TypeAttr)
    (a : Array RuntimeValue) {m : MemoryState} (hm : NLA m) :
    RtHandlers.applyOneFnP c t16 tp a m = RtHandlers.applyOneFnP c' t16 tp a m := by
  unfold RtHandlers.applyOneFnP
  split
  · congr 1
    unfold RtHandlers.applyOneBodyP
    refine bind_congr_ok fun v1 _ => ?_
    split
    · refine bind_congr_ok fun v2 _ => ?_
      split
      · split
        · rfl
        · refine bind_congr_ok fun ⟨m1, d⟩ h1 => bind_congr_ok fun m2 h2 =>
            bind_congr_ok fun m3 h3 => bind_congr_ok fun v3 _ => ?_
          have n3 := (llvmStore_nla (memcpy_nla (alloc_nla hm.depth_succ h1).1 h2).1 h3).1
          split
          · split
            · rw [hE _ _ _ n3]
            · rfl
          · rfl
      · rfl
    · rfl
  · rfl
  · rfl

/-! ## `pg_apply_n` and the wrappers -/

/-- `applyNBody` from the frame array on, `s` the memory and the rest array. -/
def nTail (call : CallOracle) (tyPtr : TypeAttr) (c args : Pointer) (ar nf n : Nat)
    (s : MemoryState × Option Pointer) : Interp (MemoryState × RuntimeValue) := do
  let (m, arr) ← s.1.alloc (UInt64.ofNat (8 * ar)) (some s.1.depth)
  let m ← mcopy m arr (ptrAt (c.address.toNat + cloObjOff 0)) (8 * nf)
  let m ← mcopy m (ptrAt (arr.address.toNat + 8 * nf)) args (8 * (ar - nf))
  let .addr (.val fp) ← m.llvmLoad (ptrAt (c.address.toNat + cloFunOff)) tyPtr | .ub none
  let some g := m.globalAt? fp | .ub none
  let (m, rs) ← call g #[.addr (.val arr)] m
  let [r] := rs.toList | .fail none
  match s.2 with
  | none => return (m, r)
  | some rest =>
    let .addr (.val q) := r | .fail none
    let (m, rs) ← call (sym "pg_apply_n")
      #[.addr (.val q), .int 64 (.val (BitVec.ofNat 64 (n - (ar - nf)))), .addr (.val rest)] m
    let [r] := rs.toList | .fail none
    return (m, r)

theorem nTail_nla {c : CallOracle} (hc : OracleNLA c) {tp : TypeAttr} {p x : Pointer} {ar nf n : Nat}
    {s : MemoryState × Option Pointer} {r : MemoryState × RuntimeValue} (hm : NLA s.1)
    (h : nTail c tp p x ar nf n s = .ok r) : NLA r.1 ∧ r.1.depth = s.1.depth := by
  unfold nTail at h
  obtain ⟨⟨m1, d⟩, h1, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m2, h2, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m3, h3, h⟩ := Interp.bind_eq_ok h
  obtain ⟨n1, d1⟩ := alloc_nla hm h1
  obtain ⟨n2, d2⟩ := mcopy_nla n1 h2
  obtain ⟨n3, d3⟩ := mcopy_nla n2 h3
  have d3' := d3.trans (d2.trans d1)
  obtain ⟨v3, -, h⟩ := Interp.bind_eq_ok h
  split at h
  rotate_left
  · cases h
  split at h
  rotate_left
  · cases h
  obtain ⟨⟨m4, rs⟩, h4, h⟩ := Interp.bind_eq_ok h
  obtain ⟨n4, d4⟩ := hc _ _ _ _ h4 n3
  simp only at h
  split at h
  rotate_left
  · cases h
  split at h
  · cases h; exact ⟨n4, d4.trans d3'⟩
  · split at h
    rotate_left
    · cases h
    obtain ⟨⟨m5, rs5⟩, h5, h⟩ := Interp.bind_eq_ok h
    obtain ⟨n5, d5⟩ := hc _ _ _ _ h5 n4
    simp only at h
    split at h
    · cases h; exact ⟨n5, d5.trans (d4.trans d3')⟩
    · cases h

theorem nTail_eqNLA {c c' : CallOracle} (hE : EqNLA c c') (hc : OracleNLA c) (tp : TypeAttr)
    (p x : Pointer) (ar nf n : Nat) {s : MemoryState × Option Pointer} (hm : NLA s.1) :
    nTail c tp p x ar nf n s = nTail c' tp p x ar nf n s := by
  unfold nTail
  refine bind_congr_ok fun ⟨m1, d⟩ h1 => bind_congr_ok fun m2 h2 => bind_congr_ok fun m3 h3 =>
    bind_congr_ok fun v3 _ => ?_
  have n3 := (mcopy_nla (mcopy_nla (alloc_nla hm h1).1 h2).1 h3).1
  split
  · split
    · rw [← hE _ _ _ n3]
      refine bind_congr_ok fun ⟨m4, rs⟩ h4 => ?_
      have n4 := (hc _ _ _ _ h4 n3).1
      dsimp only
      split
      · split
        · rfl
        · split
          · rw [hE _ _ _ n4]
          · rfl
      · rfl
    · rfl
  · rfl

theorem applyNBody_nla {c : CallOracle} (hc : OracleNLA c) {t16 tp : TypeAttr} {p : Pointer} {n : Nat}
    {x : Pointer} {m : MemoryState} {r : MemoryState × RuntimeValue} (hm : NLA m)
    (h : applyNBody c t16 tp p n x m = .ok r) : NLA r.1 ∧ r.1.depth = m.depth := by
  unfold applyNBody at h
  obtain ⟨v1, -, h⟩ := Interp.bind_eq_ok h
  split at h
  rotate_left
  · cases h
  obtain ⟨v2, -, h⟩ := Interp.bind_eq_ok h
  split at h
  rotate_left
  · cases h
  split at h
  · cases h
  dsimp only at h
  split at h
  · obtain ⟨⟨m1, d⟩, h1, h⟩ := Interp.bind_eq_ok h
    obtain ⟨m2, h2, h⟩ := Interp.bind_eq_ok h
    obtain ⟨m3, h3, h⟩ := Interp.bind_eq_ok h
    obtain ⟨m4, h4, h⟩ := Interp.bind_eq_ok h
    cases h
    obtain ⟨n1, d1⟩ := allocNone_nla hm h1
    obtain ⟨n2, d2⟩ := memcpy_nla n1 h2
    obtain ⟨n3, d3⟩ := llvmStore_nla n2 h3
    obtain ⟨n4, d4⟩ := mcopy_nla n3 h4
    exact ⟨n4, d4.trans (d3.trans (d2.trans d1))⟩
  · split at h
    · obtain ⟨⟨m1, d⟩, h1, h⟩ := Interp.bind_eq_ok h
      obtain ⟨m2, h2, h⟩ := Interp.bind_eq_ok h
      obtain ⟨n1, d1⟩ := allocNone_nla hm h1
      obtain ⟨n2, d2⟩ := mcopy_nla n1 h2
      obtain ⟨n3, d3⟩ := nTail_nla (s := (m2, some d)) hc n2 h
      exact ⟨n3, d3.trans (d2.trans d1)⟩
    · exact nTail_nla (n := n) (s := (m, none)) hc hm h

theorem applyNFnM_nla {c : CallOracle} (hc : OracleNLA c) {t16 tp : TypeAttr}
    {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue} (hm : NLA m)
    (h : applyNFnM c t16 tp a m = .ok r) : NLA r.1 ∧ r.1.depth = m.depth := by
  unfold applyNFnM at h
  split at h
  · obtain ⟨⟨m1, rv⟩, h1, h⟩ := Interp.bind_eq_ok h
    cases h
    obtain ⟨n1, d1⟩ := applyNBody_nla hc hm.depth_succ h1
    exact ⟨popFrame_nla n1 d1, rfl⟩
  · cases h

theorem applyNBody_eqNLA {c c' : CallOracle} (hE : EqNLA c c') (hc : OracleNLA c) (t16 tp : TypeAttr)
    (p : Pointer) (n : Nat) (x : Pointer) {m : MemoryState} (hm : NLA m) :
    applyNBody c t16 tp p n x m = applyNBody c' t16 tp p n x m := by
  unfold applyNBody
  refine bind_congr_ok fun v1 _ => ?_
  split
  · refine bind_congr_ok fun v2 _ => ?_
    split
    · split
      · rfl
      dsimp only
      split
      · rfl
      · split
        · refine bind_congr_ok fun ⟨m1, d⟩ h1 => bind_congr_ok fun m2 h2 => ?_
          exact nTail_eqNLA (s := (m2, some d)) hE hc _ _ _ _ _ _
            (mcopy_nla (allocNone_nla hm h1).1 h2).1
        · exact nTail_eqNLA (s := (m, none)) hE hc _ _ _ _ _ n hm
    · rfl
  · rfl

theorem applyNFnM_eqNLA {c c' : CallOracle} (hE : EqNLA c c') (hc : OracleNLA c) (t16 tp : TypeAttr)
    (a : Array RuntimeValue) {m : MemoryState} (hm : NLA m) :
    applyNFnM c t16 tp a m = applyNFnM c' t16 tp a m := by
  unfold applyNFnM
  split
  · rw [applyNBody_eqNLA hE hc _ _ _ _ _ hm.depth_succ]
  · rfl

theorem applyWrapM_nla {c : CallOracle} (hc : OracleNLA c) {j : Nat}
    {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue} (hm : NLA m)
    (h : applyWrapM c j a m = .ok r) : NLA r.1 ∧ r.1.depth = m.depth := by
  unfold applyWrapM at h
  split at h
  · split at h
    · split at h
      · obtain ⟨⟨m1, arr⟩, h1, h⟩ := Interp.bind_eq_ok h
        obtain ⟨m2, h2, h⟩ := Interp.bind_eq_ok h
        obtain ⟨⟨m3, rs⟩, h3, h⟩ := Interp.bind_eq_ok h
        obtain ⟨n1, d1⟩ := alloc_nla hm.depth_succ h1
        obtain ⟨n2, d2⟩ := storeWords_nla _ n1 h2
        obtain ⟨n3, d3⟩ := hc _ _ _ _ h3 n2
        simp only at h
        split at h
        · cases h; exact ⟨popFrame_nla n3 (d3.trans (d2.trans d1)), rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem applyWrapM_eqNLA {c c' : CallOracle} (hE : EqNLA c c') (j : Nat)
    (a : Array RuntimeValue) {m : MemoryState} (hm : NLA m) :
    applyWrapM c j a m = applyWrapM c' j a m := by
  unfold applyWrapM
  split
  · split
    · split
      · refine bind_congr_ok fun ⟨m1, arr⟩ h1 => bind_congr_ok fun m2 h2 => ?_
        have n2 := (storeWords_nla _ (alloc_nla hm.depth_succ h1).1 h2).1
        rw [hE _ _ _ n2]
      · rfl
    · rfl
  · rfl

end PureVeir.Proof.Mpn
