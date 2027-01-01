module

public import PureVeir.Proof.Prim.StubCnt
public import PureVeir.Proof.RcFree.Prim

/-!
# The stub of a kernel meets the call rule of the counted route

`StubSig.args` declares each argument of a kernel: a word, a count or an array. `primSpecC_stub`: for every
signature, a stub over a kernel with the contract `StubSig.KernelSpec` meets the conditions of
`RcMain.Free.PrimSpecC`, the contract with which the counted route calls a primitive. The array arguments are
borrowed: the caller keeps its references. An array result is a new object with one reference; a word result
leaves the counted heap as it is. There is no case for a number of arguments.

The stub needs `NLA` of the memory at the call (no live object of a frame that has ended) and keeps it.
`PrimSpecC` has no such premise, so the statement is `PrimSpecN`: `PrimSpecC` with `NLA` before and after.
-/

@[expose] public section

namespace PureVeir.Proof.Prim

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.Mpn (argPtr argWord guardOracle)
open PureVeir.Proof.RcMain.Free (NumM LiveB RankM ResHeap)

variable {T : MTy → TypeAttr} {call c : CallOracle} {S : StubSig} {name k : String}
  {dom : StubArgs S.args → Prop} {f : StubArgs S.args → S.res.repr.α}

variable [NumM] [LiveB]

/-- `RcMain.Free.PrimSpecC` at the memories with `NLA`, which the call keeps. -/
def PrimSpecN (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (ps : List RTy) (rt : RTy) : Prop :=
  ∀ (U G : List CEnt) (Tk D : List Nat) (m m₀ : MemoryState) (vs : List IVal) (args : List RuntimeValue)
    (w : IVal), NLA m → CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → RcMain.Free.CHeap U m G Tk →
    CClosed G Tk → (rt = .obj → RcMain.Free.total G Tk + 1 < 2 ^ 32) → RvListT R m₀ ps vs args →
    (∀ p : Pointer, .addr (.val p) ∈ args →
      p.address.toNat % 2 = 1 ∨ p.address.toNat ∈ Tk ++ G.flatMap CEnt.ws) →
    (∃ n, callDecl Pg n f vs = .ok w) →
    OkOrFail (call (sym (mangle (nameStr f))) args.toArray m)
      fun r => NLA r.1 ∧ ∃ U' D' m₀' G' rv, r.2 = #[rv] ∧ CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧
        HeapInv m₀' ∧ Extends m₀ m₀' ∧ Rv R m₀' rt w rv ∧ (∀ g ∈ G, g ∈ G') ∧
        ResHeap U' r.1 G' Tk (RcMain.Free.total G Tk) rt rv

/-- An array argument is not a box. -/
theorem args_even {R : RtCtx} [NoKinds R] {m : MemoryState} : ∀ {ts : List WTy} {x : StubArgs ts}
    {args : List RuntimeValue}, (∀ t ∈ ts, t.isArr = true → 0 < t.len) →
    (∀ nm n, WTy.arr nm n ∈ ts → ∀ k, k < n → R.width nm (8 * k) = 8) →
    RvListT R m ((ts.map WTy.repr).map (·.rt)) (Args.vals _ x) args →
    ∀ p : Pointer, .addr (.val p) ∈ args → p.address.toNat % 2 = 0
  | [], _, [], _, _, _, _, hp => by cases hp
  | [], _, _ :: _, _, _, h, _, _ => absurd (show 0 = _ + 1 from h.1) (by omega)
  | _ :: _, _, [], _, _, h, _, _ => absurd (show _ + 1 = 0 from h.1) (by omega)
  | t :: ts, x, v :: vs, hl, hw, h, p, hp => by
    have h : RvListT R m (t.repr.rt :: (ts.map WTy.repr).map (·.rt))
      (t.repr.val x.1 :: Args.vals (ts.map WTy.repr) x.2) (v :: vs) := h
    obtain ⟨h1, h2, h3⟩ := h
    rcases List.mem_cons.mp hp with rfl | hp
    · have h0 := h3 0 (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)
      simp only [List.getElem_cons_zero] at h0
      cases t with
      | word => exact absurd (rv_word.mp h0) (by simp [argWord])
      | count _ => exact absurd (rv_word.mp h0) (by simp [argWord])
      | arr nm n =>
        exact ((robj_arr (hl _ List.mem_cons_self rfl) (hw nm n List.mem_cons_self) x.1).mp h0).1.2.2.2
    · exact args_even (fun t ht => hl t (List.mem_cons_of_mem _ ht))
        (fun nm n hm => hw nm n (List.mem_cons_of_mem _ hm))
        ⟨by simpa using h1, by simpa using h2, fun j a b c =>
          h3 (j + 1) (Nat.succ_lt_succ a) (Nat.succ_lt_succ b) (Nat.succ_lt_succ c)⟩ p hp

theorem arr_lt {R : RtCtx} [NoKinds R] {m : MemoryState} {a : Nat} : ∀ {t : WTy} {y : t.repr.α},
    t.isArr = true → 0 < t.len → (∀ nm n, t = .arr nm n → ∀ k, k < n → R.width nm (8 * k) = 8) →
    RObj R m (t.repr.val y) a → a < 2 ^ 64
  | .word, _, h, _, _, _ => by cases h
  | .count _, _, h, _, _, _ => by cases h
  | .arr nm n, y, _, hl, hwd, h => by
    have := ((robj_arr hl (hwd nm n rfl) y).mp h).2.lt
    omega

theorem rt_of_word : ∀ {t : WTy}, t.isArr = false → t.repr.rt = .u 64
  | .word, _ => rfl
  | .count _, _ => rfl
  | .arr _ _, h => by cases h

/-- **The stub of a kernel meets the call rule of the counted route**, for every signature.

* `hc`: the oracle `c` answers the name of `g` with the stub, at some fuel;
* `hsem`: the λpure function `g` has the meaning `f` on the arguments that the kernel gets, in its domain. -/
theorem primSpecC_stub {R : RtCtx} [NoKinds R] {Pg : IProg} {g : Name} (hS : S.okB = true) (hrc : S.rc = true)
    (hw : S.Widths R) (hT : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hfr : ∀ a m, call (sym "pg_free") a m = pgFreeModel a m)
    (hk : S.KernelSpec k dom f (guardOracle call))
    (hc : ∀ a m, ∃ F, c (sym (mangle (nameStr g))) a m = runFuncCFG T call F (S.fn name k) a m)
    (hsem : ∀ n vs w, callDecl Pg n g vs = .ok w → ∃ x : StubArgs S.args, vs = Args.vals _ x ∧
      dom (clampArgs S.args x) ∧ w = S.res.repr.val (f (clampArgs S.args x))) :
    PrimSpecN R Pg c g ((S.args.map WTy.repr).map (·.rt)) S.res.repr.rt := by
  intro U G Tk D m m₀ vs args w hn hv hinv hch hcl _ hargs hheld ⟨n, hcall⟩
  obtain ⟨x, rfl, hd, rfl⟩ := hsem n vs w hcall
  have hl : ∀ t ∈ S.args, t.isArr = true → 0 < t.len := fun t ht h => (StubSig.okB_args hS ht h).1
  have hwa : ∀ nm n, WTy.arr nm n ∈ S.args → ∀ k, k < n → R.width nm (8 * k) = 8 :=
    fun nm n h => hw nm n (.inl h)
  have hH : Held G Tk args := fun p hp =>
    (hheld p hp).resolve_left (by have := args_even hl hwa hargs p hp; omega)
  have ha := argsAt_of_held hv hch hcl hl hwa hargs hH
  obtain ⟨F, hF⟩ := hc args.toArray m
  rw [hF]
  cases harr : S.res.isArr with
  | true =>
    refine (stub_counted hS hrc harr hw hT hal hfr hk hn hinv hv hch hcl hd ha F).mono ?_
    rintro ⟨m', rs⟩ ⟨-, h1, p, D', m₀', h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨h1, _, D', m₀', arrEnt p m.objects.size S.res.len :: G, argPtr p, h2, h3, h4, h5, ?_, fun g hg => List.mem_cons_of_mem _ hg, ?_⟩
    · rw [rt_of_arr harr]
      exact (argPtr_rv (arr_lt harr (S.okB_res hS harr).1 (fun nm n he => hw nm n (.inr he)) h9)).mpr h9
    · rw [rt_of_arr harr]
      exact ⟨p, arr_lt harr (S.okB_res hS harr).1 (fun nm n he => hw nm n (.inr he)) h9, rfl, h6, h7, h8⟩
  | false =>
    refine (stub_counted_word (R := R) hS hrc harr hT hal hfr hk hn hinv hv hch hd ha F).mono ?_
    rintro ⟨m', rs⟩ ⟨-, h1, rv, D', m₀', h2, h3, h4, h5, h6, h7⟩
    refine ⟨h1, U, D', m₀', G, rv, h2, h4, h5, h6, h3, fun g hg => hg, ?_⟩
    rw [rt_of_word harr]
    exact ⟨h7, hcl, rfl⟩

end PureVeir.Proof.Prim
