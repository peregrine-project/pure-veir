module

public import PureVeir.Proof.RcFree.Prim
public import PureVeir.Proof.RcFree.KnotDef
public import PureVeir.Proof.RcBig.NumTag
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all PureVeir.Compiler.Mlir
import all Lean.Compiler.LCNF.Basic

/-!
# The builtins in the counted knot, with counted numbers

`primSpecC_knot`: `PrimSpecC` (`Prim.lean`) for the emitted `Nat` builtins at every level of `knotRC`, for
the representation `cntRep`. The hypothesis on the runtime is its contract `RtCnt cntRep NumRt.rt`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open PureVeir.Proof.RcBig (enterF)
open PureVeir.Proof.RcBig.RcMain (primRes_args rvList_nums)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable [NumM] [NumRt]

/-- The knot answers an entry point of the contract with `NumRt.rt`, or fails (level 0). -/
theorem knotRC_cntNames {T : MTy → TypeAttr} {fi : Nat} {fns : List (ByteArray × Nat × MFunc)}
    (hrt : ∀ s ∈ cntNames, fns.find? (fun q => q.1 == sym s) = none) (n : Nat) {s : String}
    (hs : s ∈ cntNames) (a : Array RuntimeValue) (m : MemoryState) :
    (∃ op, knotRC T fi fns n (sym s) a m = .fail op) ∨
      knotRC T fi fns n (sym s) a m = NumRt.rt (sym s) a m := by
  have hne : ∀ t : String, t ∉ cntNames → sym s ≠ sym t := fun t ht h => ht (sym_inj h ▸ hs)
  have h1 := hne "pg_inc" (by simp [cntNames])
  have h2 := hne "pg_dec" (by simp [cntNames])
  have h3 := hne "pg_free" (by simp [cntNames])
  have h4 := hne "pg_alloc" (by simp [cntNames])
  have h5 := hne "pg_free_big" (by simp [cntNames])
  cases n with
  | zero => exact .inl ⟨_, knotRC_zero_fn h1 h2 h3 h4 (fun _ => h5) a m⟩
  | succ n =>
    refine .inr ?_
    show rcLim T fi [] _ (sym s) a m = _
    rw [rcLim_other h1 h2 h3 h4]
    simp only [hrt s hs, restRt, if_neg (fun h : NumM.old = false ∧ sym s = sym "pg_free_big" => h5 h.2)]

/-- **The builtins at every level of the counted knot**: a builtin of `natPrimsC` whose emitted
    function is in the knot's table meets `PrimSpecC`. -/
theorem primSpecC_knot [LiveB] {R : RtCtx} (hR : R.nat = cntRep) (hC : RtCnt cntRep NumRt.rt)
    {T : MTy → TypeAttr} {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {Pg : IProg} (hb : NoBig fns)
    (hrt : ∀ s ∈ cntNames, fns.find? (fun q => q.1 == sym s) = none) {f : Name}
    (hf : f ∈ natPrimsC) (hp : Pg.prim? f = impurePrims false f) {fuel : Nat}
    (hfn : ∀ fn, primLit f = some fn →
      fns.find? (fun q => q.1 == sym (mangle (nameStr f))) =
        some (sym (mangle (nameStr f)), fuel, fn))
    (hsy : mangle (nameStr f) ∉ ["pg_inc", "pg_dec", "pg_free", "pg_alloc"])
    {ps : List RTy} {rt : RTy} (hs : PrimSig Pg f ps rt) (n : Nat) :
    PrimSpecC R Pg (knotRC T fi fns n) f ps rt := by
  intro U G Tk D m m₀ vs args w hv hinv hch hcl hbd hrl href hcall
  obtain ⟨k, hcall⟩ := hcall
  have hres := callDecl_prim hs.1 hp hcall
  have hne : ∀ t ∈ ["pg_inc", "pg_dec", "pg_free", "pg_alloc"],
      sym (mangle (nameStr f)) ≠ sym t := fun t ht h => hsy (sym_inj h ▸ ht)
  have h1 := hne "pg_inc" (by simp)
  have h2 := hne "pg_dec" (by simp)
  have h3 := hne "pg_free" (by simp)
  have h4 := hne "pg_alloc" (by simp)
  obtain ⟨fn, hl, hspec⟩ := builtinRun_lit (R := R) T hf hs.2.2
  have h5 := hb.ne (hfn fn hl)
  cases n with
  | zero => exact .inl ⟨none, knotRC_zero_fn h1 h2 h3 h4 h5 _ m⟩
  | succ n =>
    rw [knotRC_succ_fn h1 h2 h3 h4 (hfn fn hl)]
    obtain ⟨ns, rfl, rfl⟩ := primRes_args hf hs.2.2 hres
    obtain ⟨hnum, hmv⟩ := rvList_nums hrl
    rw [hR] at hnum hmv
    have hnum' : ∀ x : Pointer, .addr (.val x) ∈ args → ∃ a, NatObj cntRep m₀ x.address.toNat a := fun x hx => by
      obtain ⟨p, a, e, h⟩ := hnum _ hx
      cases e; exact ⟨a, h⟩
    have hG : ∀ x : Nat, (x % 2 = 1 ∨ x ∈ Tk ++ G.flatMap CEnt.ws) → x % 2 = 1 ∨ x ∈ G.map CEnt.a :=
      fun x hx => hx.elim .inl (hcl x)
    have hrl' := hmv m fun p a hp h => hch.natObj hv (hG _ (href p hp)) h
    refine (hspec _ (hR ▸ hC.of_failOr fun s hs a m => knotRC_cntNames hrt n hs a m) fuel m _ _ w
      (hv.heapInv hinv) hrl' (fun x hx => by
        obtain ⟨a, ha⟩ := hnum' x hx
        exact hch.numArg hcl hv hbd (href x hx) ha) (fun x y hx hy => by
        by_cases hxy : x = y
        · exact .inr (.inr (.inl hxy))
        · obtain ⟨a, ha⟩ := hnum' x hx
          obtain ⟨b, hb⟩ := hnum' y hy
          exact hch.numSep hcl hv (href x hx) (href y hy) ha hb) hres).mono ?_
    rintro r ⟨m', hr1, hcm, rv, hr2, hrv⟩
    have hchE : CHeap U (enterF m) G Tk := hch.frame (F := []) (DFrame.depth [] m _) (by simp) (by simp)
    have hvE : CountViewD (U.map CEnt.a) D m₀ (enterF m) := hv.depth _
    have hpop : ∀ {U' G' : List CEnt} {T' : List Nat}, CHeap U' m' G' T' → CHeap U' r.1 G' T' := fun h => by
      rw [hr1]; exact h.frame (F := []) (DFrame.popFrame [] m' _) (by simp) (by simp)
    obtain ⟨c, rfl⟩ := primRes_num hf hres
    cases rt with
    | obj =>
      match rv, hrv with
      | .addr (.val x), hrv =>
        have hrv' : NatObj cntRep m' x.address.toNat c := by
          rw [← hR]; simpa only [Rv, RObj] using hrv
        obtain ⟨U', D', m₀', G', hv', hinv₀', hext, hch', hcl', htot, hGG, hn'⟩ :=
          hchE.rtResult hcl hvE hinv (hbd rfl) hcm hr2 hrv' fun y hy => by
            have hy' : .addr (.val y) ∈ args := by simpa using hy
            exact ⟨href y hy', hnum' y hy'⟩
        refine ⟨U', D', m₀'.popFrame m.depth, G', _, hr2, by rw [hr1]; exact hv'.popFrame _,
          heapInv_popFrame hinv₀' _, hext.trans (extends_popFrame _ _), ?_, hGG,
          x.address.toNat, x.address.toNat_lt, by simp, hpop hch', hcl', htot⟩
        simp only [Rv, RObj]
        rw [hR]
        exact hn'.mono (extends_popFrame _ _)
    | u wd =>
      match rv, hrv with
      | .int bw (.val z), hrv =>
        obtain ⟨hinv', hq | ⟨y, hy, -⟩ | ⟨y, e, hy, -⟩⟩ := hcm
        · obtain ⟨hq, -⟩ := hq
          obtain ⟨m₀', D', hv', hinv₀', hext⟩ := hvE.grow hinv hinv' (hchE.ulim (hvE.heapInv hinv)) hq.grow
          exact ⟨U, D', m₀'.popFrame m.depth, G, _, hr2, by rw [hr1]; exact hv'.popFrame _,
            heapInv_popFrame hinv₀' _, hext.trans (extends_popFrame _ _), hrv, fun _ h => h,
            hpop (hchE.quiet hq), hcl, rfl⟩
        · rw [hr2] at hy; simp at hy
        · rw [hr2] at hy; simp at hy

end PureVeir.Proof.RcMain.Free
