module

public import PureVeir.Proof.RcBig.ModRt
public import PureVeir.Proof.RcBig.NoGuard
public import PureVeir.Proof.RcBig.MpnG.Runtime
import all Veir.Interpreter.Memory

/-!
# VeIR's number runtime in the counted knot, and the result of a run

* `goodRt_guard`, `modRt_models`, `modRt_good`: the arithmetic of the runtime of VeIR functions
  (`moduleFull M T F`), and that it only adds objects.
* `knotBig`: the counted knot with this runtime.
* `RunBig`: the result, with `RunBig.box` below `2^63` and `RunBig.limbs` from `2^63`.

The run theorems are in `RunBig.lean`; `RcFree/JointLink.lean` proves them.
-/

@[expose] public section

namespace PureVeir.Proof.RcBig.RcLink

open PureVeir.Proof.RcLink PureVeir.Proof.Mpn
open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcBig.RcMain

/-! ## The results of a runtime with `GoodRt` -/

theorem argPtr_addr (p : Pointer) : argPtr p.address.toNat = .addr (.val p) := by
  simp [argPtr, ptrAt_self]

theorem rtGood_of_ret {A : Nat → Prop} {m : MemoryState} {n : Nat} {a : Array RuntimeValue}
    {r : MemoryState × Array RuntimeValue} (h : MpnG.RetNumA A m n r)
    (hA : ∀ p : Pointer, A p.address.toNat → RuntimeValue.addr (.val p) ∈ a) : RtGood a m r := by
  obtain ⟨h1, x, hx, hr, -, h2⟩ := h
  refine ⟨h1.grow, fun p hp => ?_⟩
  rw [hr] at hp
  have hxp : x = p.address.toNat := by
    have h3 : ptrAt x = p := by simpa [argPtr] using hp
    rw [← h3]; exact (UInt64.toNat_ofNat_of_lt' hx).symm
  subst hxp
  exact h2.imp id (.imp (hA p) id)

theorem ok_of {x : Interp (MemoryState × Array RuntimeValue)} {Q : MemoryState × Array RuntimeValue → Prop}
    {r : MemoryState × Array RuntimeValue} (h : OkOrFail x Q) (hr : x = .ok r) : Q r := by
  rcases h with ⟨e, he⟩ | ⟨r', he, hq⟩
  · rw [hr] at he; cases he
  · rw [hr] at he; cases he; exact hq

/-- **A runtime with `GoodRt` only adds objects on valid arguments**, with the guard of `NLA`. -/
theorem goodRt_guard {E : CallOracle} (h : MpnG.GoodRt E) : RtGoodN limbRep (guardOracle E) := by
  have key : ∀ {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
      {r : MemoryState × Array RuntimeValue}, guardOracle E s a m = .ok r → NLA m ∧ E s a m = .ok r := by
    intro s a m r hr
    refine ⟨?_, guardOracle_le E _ _ _ _ hr⟩
    by_cases hn : NLA m
    · exact hn
    · rw [guardOracle, guardExt_not hn] at hr; cases hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs m p q a b hinv ha hb hab r hr
    obtain ⟨hn, hr⟩ := key hr
    have f2 : ∀ {P : Nat → Nat → Prop} {op : Nat → Nat → Nat}, MpnG.GoodFn2 (E (sym s)) P op → P a b →
        RtGood #[.addr (.val p), .addr (.val q)] m r := fun hf hP => by
      have h1 := hf m _ _ a b hinv hn p.address.toNat_lt q.address.toNat_lt ha hb hP
      rw [argPtr_addr, argPtr_addr] at h1
      refine rtGood_of_ret (ok_of h1 hr) fun x hx => ?_
      rcases hx with hx | hx
      · have : x = p := by cases x; cases p; simp only [Pointer.mk.injEq]; exact UInt64.toNat_inj.mp hx
        simp [this]
      · have : x = q := by cases x; cases q; simp only [Pointer.mk.injEq]; exact UInt64.toNat_inj.mp hx
        simp [this]
    have fc : ∀ {rel : Nat → Nat → Bool}, NatCmp2N limbRep (E (sym s)) rel → (2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b) →
        RtGood #[.addr (.val p), .addr (.val q)] m r := fun hf hP => by
      obtain ⟨h1, h2⟩ := ok_of (hf m p q a b hinv hn ha hb hP) hr
      exact ⟨h1 ▸ Grow.refl _, fun x hx => by rw [h2] at hx; simp at hx⟩
    simp only [twoNames, List.mem_cons, List.not_mem_nil, or_false] at hs
    repeat' first | (rcases hs with rfl | hs) | subst hs
    · exact f2 h.add (hab.resolve_right (by decide))
    · exact f2 h.sub (hab.resolve_right (by decide))
    · exact f2 (h.mul.good fun _ _ => True) trivial
    · exact f2 h.div trivial
    · exact f2 h.mod trivial
    · exact fc h.eq (hab.resolve_right (by decide))
    · exact fc h.lt (hab.resolve_right (by decide))
    · exact fc h.le (hab.resolve_right (by decide))
    · exact f2 (h.pow.good fun _ _ => True) trivial
    · exact f2 (h.shiftl.good fun _ _ => True) trivial
    · exact f2 (h.shiftr.good fun _ _ => True) trivial
    · exact f2 (h.bit .land) (hab.resolve_right (by decide))
    · exact f2 (h.bit .lor) (hab.resolve_right (by decide))
    · exact f2 (h.bit .xor) (hab.resolve_right (by decide))
    · exact f2 h.gcd trivial
  · intro m x hinv hx r hr
    obtain ⟨hn, hr⟩ := key hr
    exact rtGood_of_ret (ok_of (h.word m x hinv hn hx) hr) fun _ h => h.elim
  · intro m x y hinv r hr
    obtain ⟨hn, hr⟩ := key hr
    exact rtGood_of_ret (ok_of (h.ovf m x y hinv hn) hr) fun _ h => h.elim
  · intro m p a hinv ha r hr
    obtain ⟨hn, hr⟩ := key hr
    obtain ⟨h1, h2, h3⟩ := ok_of (h.log2 m p a hinv hn ha) hr
    refine ⟨h1 ▸ Grow.refl _, fun x hx => .inl ?_⟩
    rw [h3] at hx
    simp only [argPtr, List.mem_cons, RuntimeValue.addr.injEq, List.not_mem_nil, or_false] at hx
    cases hx
    rw [ptrAt_address (boxWord_lt h2)]; simp only [boxWord]; omega

/-! ## The runtime of a module -/

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}

theorem moduleKernels_nla (hKn : KernelNLA (interpretSym M)) : KernelNLA (moduleKernels M T) :=
  fun n hn a m r h hm => hKn n hn a m r (checkRes_iff.mp h).1 hm

theorem modRt_models (hT : TOK T) (hK : KernelRuns (interpretSym M)) (hKn : KernelNLA (interpretSym M))
    (F : Nat) : RtModels limbRep (guardOracle (moduleFull M T F)) :=
  (moduleFull_spec (ps := []) hT.int hT.ptr hK hKn (fun h => by obtain ⟨g, h, -⟩ := h; cases h) F).models

theorem modRt_good (hT : TOK T) (hK : KernelRuns (interpretSym M)) (hKn : KernelNLA (interpretSym M))
    (F : Nat) : RtGoodN limbRep (guardOracle (moduleFull M T F)) :=
  goodRt_guard (MpnG.fullRuntime_good (checkedRun_ok T) hT.int hT.ptr F (hK.check fun _ => rfl)
    (moduleKernels_nla hKn))

theorem moduleFull_nla (hKn : KernelNLA (interpretSym M)) (F : Nat) : OracleNLA (moduleFull M T F) :=
  fullRuntime_nla (checkedRun_ok T) T F (moduleKernels_nla hKn)

/-! ## The knot and the result -/

/-- The counted knot with the runtime of the module `M`: `moduleFull M T F` at the entry points that take
    two numbers or one machine word (`binRt`). -/
noncomputable abbrev knotBig (M : ModuleEnv vctx) (T : MTy → TypeAttr) (F fi : Nat)
    (fns : List (ByteArray × Nat × MFunc)) (n : Nat) : CallOracle :=
  @knotRC (limbMode (moduleFull M T F)) T fi fns n

/-- The representation of VeIR's runtime: limb objects with count 0. -/
@[reducible] def bigMode : NumMode := ⟨limbRep, True, fun _ _ _ => .fail none⟩

/-- The result: the number `k`, a box when `k < 2^63` and otherwise a number object with the limbs of
    `k`; the counted heap has no other reference from outside. -/
abbrev RunBig (k : Nat) (r : MemoryState × Array RuntimeValue) : Prop := @RunNumN bigMode limbRep k r

theorem RunBig.box {k : Nat} {r : MemoryState × Array RuntimeValue} (h : RunBig k r) (hk : k < 2 ^ 63) :
    r.2 = #[.addr (.val ⟨UInt64.ofNat (2 * k + 1)⟩)] := @RunNumN.box bigMode _ _ _ h hk

/-- A number of `2^63` or more is an object whose limbs, in normal form, have the value `k`. -/
theorem RunBig.limbs {k : Nat} {r : MemoryState × Array RuntimeValue} (h : RunBig k r)
    (hk : 2 ^ 63 ≤ k) : ∃ p d ls, r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
      LimbObj r.1 p d ls ∧ Norm ls ∧ lval ls = k := by
  obtain ⟨p, hp, hr, hn, -⟩ := h
  rcases hn with ⟨h, -⟩ | ⟨-, -, d, ls, h1, h2, h3⟩
  · omega
  · exact ⟨p, d, ls, hr, hp, h1, h2, h3⟩

end PureVeir.Proof.RcBig.RcLink
