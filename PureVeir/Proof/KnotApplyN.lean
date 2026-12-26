module

public import PureVeir.Proof.ApplyN
public import PureVeir.Proof.SimApplyN
import all Veir.Interpreter.Memory

/-!
# `ApplyNSpec` from the models of `pg_apply_w<k>` and `pg_apply_n`

`applyWrap_total`: the model of the wrapper `pg_apply_w<k>` (`applyWrapM`), whose oracle at
`@"pg_apply_n"` satisfies `ApplyNCoreSpec` at fuel `k`, fails or returns a pointer realising
`applyVal P (k + 1) v vs`. `applyNSpec_of_models`: an oracle that runs `applyWrapM` at the wrappers
satisfies `ApplyNSpec` (the hypothesis of `sim_fvarN`), and `applyNSpec_of_knot` combines it with
`pg_apply_n_total` for an oracle that runs `applyNFnM` at `@"pg_apply_n"`, by induction on the fuel:
the knot of the theorems.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

theorem RObjs.ptrs_getElem {R : RtCtx} {m : MemoryState} {vs : List IVal} {xs : List Pointer}
    (h : RObjs R m vs xs) : ∀ k (h1 : k < vs.length) (h2 : k < xs.length),
      RObj R m vs[k] xs[k].address.toNat :=
  RObjs.getElem h

theorem RObjs.mono {R : RtCtx} {m m' : MemoryState} (he : Extends m m') :
    ∀ {vs : List IVal} {xs : List Pointer}, RObjs R m vs xs → RObjs R m' vs xs
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨RObj_mono_ext he _ _ h.1, RObjs.mono he h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- The wrapper `pg_apply_w<|vs|>` on a closure realising `v` and pointers realising `vs`. -/
theorem applyWrap_total {R : RtCtx} {P : IProg} {call : CallOracle} {k : Nat}
    (hcore : ApplyNCoreSpec R P call k) {m : MemoryState} {v : IVal} {vs : List IVal} {w : IVal}
    {c : Pointer} {xs : List Pointer} (hinv : HeapInv m) (hc : RObj R m v c.address.toNat)
    (hxs : RObjs R m vs xs) (hne : vs ≠ []) (hsrc : applyVal P (k + 1) v vs = .ok w) :
    OkOrFail (applyWrapM call vs.length (applyNArgs c xs) m)
      fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 .obj w rv := by
  have hlen : xs.length = vs.length := hxs.length.symm
  unfold applyWrapM applyNArgs
  simp only [List.toList_toArray, List.map_cons, ptrsOf_map]
  by_cases hsz : 8 * vs.length < 2 ^ 64
  · rw [if_pos ⟨hlen, hsz⟩]
    have hed := extends_depth m (m.depth + 1)
    have hinvd := heapInv_depth hinv (m.depth + 1)
    refine okOrFail_bind (okOrFail_alloc _ _ _) fun ⟨m1, arr⟩ ha => ?_
    simp only
    obtain ⟨hm1, hlt, -, -, -⟩ := alloc_ok ha
    have hn : (UInt64.ofNat (8 * vs.length)).toNat = 8 * vs.length := UInt64.toNat_ofNat_of_lt' hsz
    have hpos : 0 < vs.length := by
      cases vs with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    have hlive1 : LiveHolds m1 arr.address.toNat (8 * xs.length) := by
      rw [hm1, hlen]
      exact ⟨_, Array.mem_push_self, rfl, Nat.le_refl _, by simp only [hn]; omega,
        by rw [hn] at hlt; simp only [hn]; omega⟩
    have hA0 : arr.address.toNat ≠ 0 := by
      have := (extends_alloc hinvd ha).2.2 _ (by rw [hm1]; exact Array.mem_push_self)
      simp only [hn] at this
      have := this.2 (by omega)
      omega
    obtain ⟨m2, hs⟩ := storeWords_ok xs m1 arr.address.toNat hlive1 hA0
    rw [hs]
    simp only [Interp.bind_ok]
    obtain ⟨he2, hinv2, hargs2⟩ := wrap_array hinvd (fun j h1 h2 => RObj_mono_ext hed _ _
      (hxs.getElem j h1 h2)) hlen hsz ha hs
    refine okOrFail_bind (hcore m2 v vs w c arr hinv2 (RObj_mono_ext (hed.trans he2) _ _ hc)
      hargs2 hne hsrc) fun ⟨m3, rs⟩ ⟨he3, hinv3, q, hrs, hq⟩ => ?_
    simp only at hrs
    subst hrs
    exact okOrFail_ok ⟨((hed.trans he2).trans he3).trans (extends_popFrame _ _),
      heapInv_popFrame hinv3 _, .addr (.val q), rfl, RObj_mono_ext (extends_popFrame _ _) _ _ hq⟩
  · rw [if_neg (fun h => hsz h.2)]
    exact .inl ⟨none, rfl⟩

/-- `ApplyNSpec` from the models: the oracle runs `applyWrapM` at every wrapper, and its oracle
    satisfies `ApplyNCoreSpec` at fuel `k`. -/
theorem applyNSpec_of_models {R : RtCtx} {P : IProg} {call call' : CallOracle} {k : Nat}
    (hlink : ∀ j args m, 0 < j → call' (sym (applyWrapName j)) args m = applyWrapM call j args m)
    (hcore : ApplyNCoreSpec R P call k) : ApplyNSpec R P call' k := by
  intro m v vs w c xs hinv hc hxs hne _ hsrc
  have hpos : 0 < vs.length := by
    cases vs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  rw [hlink _ _ _ hpos]
  exact applyWrap_total hcore hinv hc hxs hne hsrc

end PureVeir.Proof
