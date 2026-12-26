module

public import PureVeir.Proof.Arena.Gap.KnotL
public import PureVeir.Proof.InlineDec.Knot
public import PureVeir.Proof.RouteRR.AllocFn
import all Veir.Interpreter.Memory

/-!
# The inline paths with the arena

The emitter splits the calls of `pg_dec` and, with the runtime `pg_rt_ra.c`, the calls of `pg_alloc`
(`inlineAlloc (inlineDec f)`). `inlFnsA`: the table with both. `knotA_inl`: the knot `knotA` over it refines the
knot over the functions without inline paths, on memories with `NLA` (`inlineAllocDec_refines` at every level).
`knotAN`: the knot with the emitter's `pg_dec` (`decFnNLit`). `knotAN_okOrFail`: a specification of `knotA` holds
of `knotAN` over the functions with both inline paths.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof.Ren PureVeir.Proof.RcMain

variable {T : MTy → TypeAttr}

/-! ## The arena's functions keep the depth and `NLA` -/

theorem store_nla {m m' : MemoryState} {p : Pointer} {v : RuntimeValue} (h : m.llvmStore p v = .ok m')
    (hm : NLA m) : NLA m' ∧ m'.depth = m.depth := by
  obtain ⟨ho, -, -, hd⟩ := MemoryState.llvmStore_objects h
  exact ⟨hm.of_objects ho hd, hd⟩

theorem raFree_nla {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : raFree T a m = .ok r) (hm : NLA m) : NLA r.1 ∧ r.1.depth = m.depth := by
  unfold raFree at h
  split at h
  · obtain ⟨s, -, h⟩ := Interp.bind_eq_ok h
    split at h
    · split at h
      · cases h; exact ⟨hm, rfl⟩
      · obtain ⟨h1, -, h⟩ := Interp.bind_eq_ok h
        obtain ⟨m1, h2, h⟩ := Interp.bind_eq_ok h
        obtain ⟨m2, h3, h⟩ := Interp.bind_eq_ok h
        cases h
        obtain ⟨n1, d1⟩ := store_nla h2 hm
        obtain ⟨n2, d2⟩ := store_nla h3 n1
        exact ⟨n2, d2.trans d1⟩
    · cases h
    · cases h
  · cases h
  · cases h

theorem raPop_nla {hp : LLVM.Ptr} {fq : Pointer} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : raPop T hp fq m = .ok r) (hm : NLA m) : NLA r.1 ∧ r.1.depth = m.depth := by
  unfold raPop at h
  split at h
  · cases h
  · obtain ⟨v, -, h⟩ := Interp.bind_eq_ok h
    obtain ⟨m1, h1, h⟩ := Interp.bind_eq_ok h
    cases h
    exact store_nla h1 hm

theorem raBump_nla {n : Nat} {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : raBump T slowFail n a m = .ok r) (hm : NLA m) : NLA r.1 ∧ r.1.depth = m.depth := by
  unfold raBump at h
  split at h
  · cases h
  obtain ⟨p, -, h⟩ := Interp.bind_eq_ok h
  split at h
  · cases h
  obtain ⟨e, -, h⟩ := Interp.bind_eq_ok h
  split at h
  · dsimp only at h
    split at h
    · cases h
    split at h
    · obtain ⟨m1, h1, h⟩ := Interp.bind_eq_ok h
      cases h
      exact store_nla h1 hm
    · cases h
  · cases h

theorem raAlloc_nla {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : raAlloc T slowFail a m = .ok r) (hm : NLA m) : NLA r.1 ∧ r.1.depth = m.depth := by
  unfold raAlloc at h
  split at h
  · split at h
    · unfold raFast at h
      split at h
      · cases h
      · obtain ⟨v, -, h⟩ := Interp.bind_eq_ok h
        split at h
        · split at h
          · cases h
          · split at h
            · exact raBump_nla h hm
            · exact raPop_nla h hm
        · cases h
    · cases h
  · cases h

variable {fi : Nat}

theorem chainA_nla {E : CallOracle} (hE : OracleNLA E) :
    ∀ k, OracleNLA (chainF (rcG (raAlloc T slowFail) (raFree T) T fi E) k)
  | 0 => fun _ _ _ _ h => by cases h
  | k + 1 => by
    intro s a m r h hm
    have ih := chainA_nla hE k
    change rcG _ _ T fi E (chainF (rcG (raAlloc T slowFail) (raFree T) T fi E) k) s a m = .ok r at h
    unfold rcG at h
    split at h
    · exact runFuncCFG_nla ih h hm
    split at h
    · exact runFuncCFG_nla ih h hm
    split at h
    · exact raFree_nla h hm
    split at h
    · exact raAlloc_nla h hm
    · exact hE _ _ _ _ h hm

theorem limA_nla {E : CallOracle} (hE : OracleNLA E) :
    OracleNLA (limF (rcG (raAlloc T slowFail) (raFree T) T fi E)) := by
  intro s a m r h hm
  unfold limF at h
  split at h
  · exact chainA_nla hE _ s a m r h hm
  · cases h

/-- Every level of the arena's knot keeps the depth and `NLA`. -/
theorem knotA_nla [OvfRt] (fns : List (ByteArray × Nat × MFunc)) : ∀ n, OracleNLA (knotA T fi fns n)
  | 0 => limA_nla fun _ _ _ _ h => by cases h
  | n + 1 => limA_nla fun s a m r h hm => by
    unfold tabE at h
    split at h
    · exact runFuncCFG_nla (knotA_nla fns n) h hm
    · split at h
      · exact arMul_nla h hm
      · cases h

/-! ## The runtime's functions do not depend on the table -/

theorem chainA_rt (E E' : CallOracle) :
    ∀ k s, RtSym s → chainF (rcG (raAlloc T slowFail) (raFree T) T fi E) k s =
      chainF (rcG (raAlloc T slowFail) (raFree T) T fi E') k s
  | 0, _, _ => rfl
  | k + 1, s, hs => by
    funext a m
    have ih := chainA_rt E E' k
    show rcG _ _ T fi E (chainF (rcG (raAlloc T slowFail) (raFree T) T fi E) k) s a m =
      rcG _ _ T fi E' (chainF (rcG (raAlloc T slowFail) (raFree T) T fi E') k) s a m
    rcases hs with rfl | rfl | rfl | rfl
    · rw [rcG_inc, rcG_inc]; exact runFuncCFG_congr ih callsIn_incFnLit _ _ _
    · rw [rcG_dec, rcG_dec]; exact runFuncCFG_congr ih callsIn_decFnLit _ _ _
    · rw [rcG_free, rcG_free]
    · rw [rcG_alloc, rcG_alloc]

theorem limA_rt (E E' : CallOracle) {s : ByteArray} (hs : RtSym s) (a : Array RuntimeValue) (m : MemoryState) :
    limF (rcG (raAlloc T slowFail) (raFree T) T fi E) s a m =
      limF (rcG (raAlloc T slowFail) (raFree T) T fi E') s a m := by
  have hc := fun n => congrFun (congrFun (chainA_rt (T := T) (fi := fi) E E' n s hs) a) m
  by_cases hex : ∃ n, chainF (rcG (raAlloc T slowFail) (raFree T) T fi E) n s a m ≠ .fail none
  · obtain ⟨n, hn⟩ := hex
    have hn' := hn
    rw [hc n] at hn'
    rw [limF_eq rcG_mono hn, limF_eq rcG_mono hn', hc n]
  · have hex' : ¬ ∃ n, chainF (rcG (raAlloc T slowFail) (raFree T) T fi E') n s a m ≠ .fail none :=
      fun ⟨n, hn⟩ => hex ⟨n, by rw [hc n]; exact hn⟩
    unfold limF
    rw [dif_neg hex, dif_neg hex']

/-! ## The inline paths -/

/-- The functions with the inline paths of `pg_dec` and `pg_alloc`. -/
def inlFnsA (fns : List (ByteArray × Nat × MFunc)) : List (ByteArray × Nat × MFunc) :=
  fns.map fun q => (q.1, q.2.1, inlineAlloc (inlineDec q.2.2))

theorem find_inlFnsA (fns : List (ByteArray × Nat × MFunc)) (s : ByteArray) :
    (inlFnsA fns).find? (fun q => q.1 == s) =
      (fns.find? (fun q => q.1 == s)).map fun q => (q.1, q.2.1, inlineAlloc (inlineDec q.2.2)) := by
  simp only [inlFnsA, List.find?_map]
  rfl

/-- **The arena's knot over the functions with both inline paths refines the knot over the functions without
    them**, on memories with `NLA`. -/
theorem knotA_inl [OvfRt] (fns : List (ByteArray × Nat × MFunc)) (hD : ∀ q ∈ fns, inlOK q.2.2 = true)
    (hA : ∀ q ∈ fns, allocInlOK (inlineDec q.2.2) = true) :
    ∀ n, OracleRef (knotA T fi (inlFnsA fns) n) (knotA T fi fns n)
  | 0 => fun s a m _ => RefR.refl _
  | n + 1 => by
    intro s a m hm
    by_cases hs : RtSym s
    · show RefR Eq (limF (rcG _ _ T fi _) s a m) (limF (rcG _ _ T fi _) s a m)
      rw [limA_rt _ (tabE T arMul (fun _ g => g) fns (knotA T fi fns n)) hs]
      exact RefR.refl _
    · have hs1 : s ≠ sym "pg_inc" := fun h => hs (.inl h)
      have hs2 : s ≠ sym "pg_dec" := fun h => hs (.inr (.inl h))
      have hs3 : s ≠ sym "pg_free" := fun h => hs (.inr (.inr (.inl h)))
      have hs4 : s ≠ sym "pg_alloc" := fun h => hs (.inr (.inr (.inr h)))
      have e1 : knotA T fi (inlFnsA fns) (n + 1) s a m =
          tabE T arMul (fun _ g => g) (inlFnsA fns) (knotA T fi (inlFnsA fns) n) s a m :=
        knotG_ext (n + 1) hs1 hs2 hs3 hs4 a m
      have e2 : knotA T fi fns (n + 1) s a m = tabE T arMul (fun _ g => g) fns (knotA T fi fns n) s a m :=
        knotG_ext (n + 1) hs1 hs2 hs3 hs4 a m
      rw [e1, e2]
      simp only [tabE, find_inlFnsA]
      cases hq : fns.find? (fun q => q.1 == s) with
      | none => exact RefR.refl _
      | some q =>
        simp only [Option.map_some]
        have hqm : q ∈ fns := List.mem_of_find?_eq_some hq
        have hrt := knotG_rt (T := T) (al := raAlloc T slowFail) (fr := raFree T) (mu := arMul) (fun _ g => g) fi fns n
        exact RefR.trans_eq (runFuncCFG_refR (knotA_inl fns hD hA n) (knotA_nla fns n) q.2.1 _ a hm)
          (inlineAllocDec_refines (hD q hqm) (hA q hqm) fi hrt.2.1 (knotA_nla fns n) (slow := slowFail)
            hrt.2.2.2 q.2.1 a hm)

/-- **The arena's knot with the emitter's `pg_dec`.** -/
noncomputable def knotAN [OvfRt] (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) (n : Nat) :
    CallOracle := knotGN (raAlloc T slowFail) (raFree T) arMul (fun _ g => g) T fi fns n

theorem knotAN_okOrFail [OvfRt] {fns : List (ByteArray × Nat × MFunc)} (hD : ∀ q ∈ fns, inlOK q.2.2 = true)
    (hA : ∀ q ∈ fns, allocInlOK (inlineDec q.2.2) = true) (hno : NoBig fns) {n : Nat} {s : ByteArray}
    {a : Array RuntimeValue} {m : MemoryState} (hm : NLA m) {Q : MemoryState × Array RuntimeValue → Prop}
    (h : OkOrFail (knotA T fi fns n s a m) Q) : OkOrFail (knotAN T fi (inlFnsA fns) n s a m) Q := by
  have hno' : NoBig (inlFnsA fns) := by
    intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact hno q' hq'
  exact (knotGN_ref (fun _ _ _ h a m => h a m) fi _ hno' n s a m).okOrFail
    ((knotA_inl fns hD hA n s a m hm).okOrFail h)

end PureVeir.Proof.Arena
