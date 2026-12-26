module

public import PureVeir.Proof.KnotPrim
public import PureVeir.Proof.PrimTable
public import PureVeir.Proof.RcMain.KnotP
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all PureVeir.Compiler.Mlir
import all Lean.Compiler.LCNF.Basic

/-!
# The builtins in the counted knot

`PrimSpecC` (`PrimRule.lean`) for the emitted `Nat` builtins at every level of `knotRC`
(`primSpecC_knot`), from the run lemmas of `PrimSpec.lean`, `PrimArith.lean`, `PrimCall.lean`.
Every number is a box (`R.nat = NatRep.none`), and the knot's table has no function for the runtime
entry points `rtNames` (a premise). The knot answers `lean_nat_overflow_mul` by `ovfRt` (the linked
function where it returns the box of a product below `2^63` and leaves only dead objects) and fails at
the others: a sum or product of `2^63` or more, and every call of `Nat.pow`, `Nat.shiftLeft`, `Nat.gcd` and
`Nat.log2`. The specification allows the failure (`OkOrFail`), so **on these four it says nothing about a run that
succeeds in Lean**.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The oracle at the runtime entry points: `lean_nat_overflow_mul` fails or has a good result
    (`OvfRes`), the others fail. -/
def RtBox (E : CallOracle) : Prop :=
  (∀ s ∈ rtNames, s ≠ "lean_nat_overflow_mul" → ∀ a m, ∃ e, E (sym s) a m = .fail e) ∧
    ∀ a m, OkOrFail (E (sym "lean_nat_overflow_mul") a m) (OvfRes a m)

/-- The specification of an emitted builtin function under the counted heap. -/
def PrimFnC (R : RtCtx) (T : MTy → TypeAttr) (f : Name) (ps : List RTy) (rt : RTy) (fn : MFunc) :
    Prop :=
  ∀ (call : CallOracle), RtBox call → ∀ (k : Nat) (m m₀ : MemoryState) (vs : List IVal)
    (args : List RuntimeValue) (w : IVal), RvListT R m₀ ps vs args → primRes f vs = some w →
    OkOrFail (runFuncCFG T call k fn args.toArray m)
      fun r => (∃ m', r.1 = m'.popFrame m.depth ∧ DeadOnly (enterM m) m') ∧
        ∃ rv, r.2 = #[rv] ∧ ImmRv R m₀ rt w rv

/-- A builtin that only enters and leaves a frame. -/
theorem deadOnly_frame {m m₁ : MemoryState}
    (h : m₁ = ({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth) :
    ∃ m', m₁ = m'.popFrame m.depth ∧ DeadOnly (enterM m) m' :=
  ⟨_, h, .refl _⟩

/-- Two related numbers are two boxes when every number is a box. -/
theorem two_box {R : RtCtx} (hnat : R.nat = NatRep.none) {m : MemoryState} {a b : Nat}
    {args : List RuntimeValue} (h : RvListT R m [.obj, .obj] [.num a, .num b] args) :
    ∃ p q : Pointer, args = [.addr (.val p), .addr (.val q)] ∧
      p.address.toNat = 2 * a + 1 ∧ q.address.toNat = 2 * b + 1 ∧ a < 2 ^ 63 ∧ b < 2 ^ 63 := by
  obtain ⟨p, q, rfl, hp, hq⟩ := rvList_num2 h
  rw [hnat] at hp hq
  rcases hp with ⟨ha, hp⟩ | ⟨-, hp⟩
  · rcases hq with ⟨hb, hq⟩ | ⟨-, hq⟩
    · exact ⟨p, q, rfl, hp, hq, ha, hb⟩
    · exact hq.elim
  · exact hp.elim

/-- A pointer to an odd address is the box of its number. -/
theorem immRv_box {R : RtCtx} {m₀ : MemoryState} {p : Pointer} {c : Nat}
    (hp : p.address.toNat = 2 * c + 1) : ImmRv R m₀ .obj (.num c) (.addr (.val p)) := by
  have h64 := p.address.toNat_lt
  refine ⟨c, by omega, rfl, ?_⟩
  obtain ⟨a⟩ := p
  have : a = UInt64.ofNat (boxWord c) := by
    rw [show boxWord c = a.toNat from hp.symm, UInt64.ofNat_toNat]
  rw [this]; rfl

/-- A failed call fails the run that continues with its result. -/
theorem bind_fail {Q : MemoryState × Array RuntimeValue → Prop} {call : CallOracle} {s : ByteArray}
    {a : Array RuntimeValue} {m : MemoryState}
    {g : MemoryState × Array RuntimeValue → Interp (MemoryState × Array RuntimeValue)}
    (h : ∃ e, call s a m = .fail e) : OkOrFail (call s a m >>= g) Q := by
  obtain ⟨e, h⟩ := h; rw [h]; exact .inl ⟨e, rfl⟩

theorem cmpC {R : RtCtx} (hnat : R.nat = NatRep.none) (T : MTy → TypeAttr) {g : Name}
    (name : String) {pred : Nat} {pr : LLVM.IntPred} (hpr : LLVM.IntPred.fromNat pred = some pr)
    (gs : String) (hg : impurePrims false g = (Mono.monoNatPrims false g).map ofMono)
    {f : Nat → Nat → Val} (hf : natPrims false g = some (nat2 f))
    (hsem : ∀ a b w, a < 2 ^ 63 → b < 2 ^ 63 → ofMono? (match f a b with
      | .ctor ``Decidable.intro [_, b, _] => b
      | v => v) = some w →
      w = .num (if LLVM.IntPred.eval pr (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) then 1 else 0)) :
    PrimFnC R T g [.obj, .obj] (.u 8) (cmpFn name pred gs) := by
  intro call _ k m m₀ vs args w hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims hg hf hres
  obtain ⟨p, q, rfl, hp, hq, ha, hb⟩ := two_box hnat hrl
  have hw' := hsem a b w ha hb hw
  match k with
  | 0 => exact .inl (runFuncCFG_zero T call _ _ m)
  | 1 => exact .inl (run_cmp1 T call name pred pr hpr m hp hq gs)
  | k + 2 =>
    refine .inr ⟨_, run_cmp T call (k + 2) (by omega) name pred pr hpr gs m hp hq, deadOnly_frame rfl, _, rfl, ?_⟩
    subst hw'
    refine ⟨⟨_, rfl⟩, ?_⟩
    cases LLVM.IntPred.eval pr (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) <;> simp [Rv]

theorem addC {R : RtCtx} (hnat : R.nat = NatRep.none) (T : MTy → TypeAttr) (name : String) :
    PrimFnC R T ``Nat.add [.obj, .obj] .obj (addFn name) := by
  intro call hrt k m m₀ vs args w hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims impurePrims_add rfl hres
  obtain ⟨p, q, rfl, hp, hq, ha, hb⟩ := two_box hnat hrl
  have hw' := ofMono_nat hw
  by_cases hk : k < 3
  · exact .inl (run_add_low T call k hk _ m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  by_cases hs : a + b < 2 ^ 63
  case neg =>
    show OkOrFail (runFuncCFG T call (k + 3) _ #[.addr (.val p), .addr (.val q)] m) _
    rw [run_add_ovf T call k _ m hp hq ha hb (by omega)]
    exact bind_fail (hrt.1 _ (by simp [rtNames, rtExterns]) (by decide) _ _)
  cases k with
  | zero => exact .inl (run_add_three T call _ m hp hq hs)
  | succ k =>
    obtain ⟨e, he, hok⟩ := run_add T call k name m hp hq ha hb hs
    show OkOrFail (runFuncCFG T call (k + 4) _ #[.addr (.val p), .addr (.val q)] m) _
    rw [he, hw']
    exact hok.imp id fun ⟨r, hr, hm, p', hrs, hp'⟩ => ⟨r, hr, deadOnly_frame hm, _, hrs, immRv_box hp'⟩

theorem subC {R : RtCtx} (hnat : R.nat = NatRep.none) (T : MTy → TypeAttr) (name : String) :
    PrimFnC R T ``Nat.sub [.obj, .obj] .obj (subFn name) := by
  intro call _ k m m₀ vs args w hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims impurePrims_sub rfl hres
  obtain ⟨p, q, rfl, hp, hq, ha, hb⟩ := two_box hnat hrl
  have hw' := ofMono_nat hw
  by_cases hk : k < 4
  · exact .inl (run_sub_low T call k hk _ m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  obtain ⟨e, he, hok⟩ := run_sub T call k name m hp hq ha hb
  show OkOrFail (runFuncCFG T call (k + 4) _ #[.addr (.val p), .addr (.val q)] m) _
  rw [he, hw']
  exact hok.imp id fun ⟨r, hr, hm, p', hrs, hp'⟩ => ⟨r, hr, deadOnly_frame hm, _, hrs, immRv_box hp'⟩

theorem mulC {R : RtCtx} (hnat : R.nat = NatRep.none) (T : MTy → TypeAttr) (name : String) :
    PrimFnC R T ``Nat.mul [.obj, .obj] .obj (mulFn name) := by
  intro call hrt k m m₀ vs args w hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims impurePrims_mul rfl hres
  obtain ⟨p, q, rfl, hp, hq, ha, hb⟩ := two_box hnat hrl
  have hw' := ofMono_nat hw
  by_cases hk : k < 3
  · exact .inl (run_mul_low T call k hk _ m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  by_cases hs : a ||| b < 2 ^ 31
  case neg =>
    show OkOrFail (runFuncCFG T call (k + 3) _ #[.addr (.val p), .addr (.val q)] m) _
    rw [run_mul_ovf T call k _ m hp hq ha hb hs]
    rcases hrt.2 #[.int 64 (.val (BitVec.ofNat 64 a)), .int 64 (.val (BitVec.ofNat 64 b))]
      { m with depth := m.depth + 1 } with hf | ⟨r, hr, hg⟩
    · exact bind_fail hf
    have hx : ∀ n, n < 2 ^ 63 → (BitVec.ofNat 64 n).toNat = n := fun n hn => by
      simp only [BitVec.toNat_ofNat]; omega
    obtain ⟨x, y, hxy, hs', hres⟩ := hg.res
    simp only [Array.mk.injEq, List.cons.injEq, RuntimeValue.int.injEq, heq_eq_eq, true_and,
      and_true, Data.LLVM.Int.val.injEq] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    rw [hx a ha, hx b hb] at hs' hres
    have hd := hg.mem
    obtain ⟨m', rs⟩ := r
    cases hres
    rw [hr, hw']
    exact .inr ⟨_, rfl, ⟨m', rfl, hd⟩, _, rfl, _, hs', rfl, rfl⟩
  cases k with
  | zero => exact .inl (run_mul_three T call _ m hp hq ha hb hs)
  | succ k =>
    obtain ⟨e, he, hok⟩ := run_mul T call k name m hp hq ha hb hs
    show OkOrFail (runFuncCFG T call (k + 4) _ #[.addr (.val p), .addr (.val q)] m) _
    rw [he, hw']
    exact hok.imp id fun ⟨r, hr, hm, p', hrs, hp'⟩ => ⟨r, hr, deadOnly_frame hm, _, hrs, immRv_box hp'⟩

theorem divmodC {R : RtCtx} (hnat : R.nat = NatRep.none) (T : MTy → TypeAttr) (name : String)
    (g : Name) (isDiv : Bool) (hg : impurePrims false g = (Mono.monoNatPrims false g).map ofMono)
    (hf : natPrims false g = some (nat2 fun a b => .nat (if isDiv then a / b else a % b))) :
    PrimFnC R T g [.obj, .obj] .obj
      (divFn name (if isDiv then "udiv" else "urem") (if isDiv then "c11" else "v9")
        (if isDiv then "lean_nat_big_div" else "lean_nat_big_mod")) := by
  intro call _ k m m₀ vs args w hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims hg hf hres
  obtain ⟨p, q, rfl, hp, hq, ha, hb⟩ := two_box hnat hrl
  have hw' := ofMono_nat hw
  by_cases hk : k < 4
  · exact .inl (run_div_low T call k hk _ isDiv m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  obtain ⟨e, he, hok⟩ := run_div T call k name isDiv m hp hq ha hb
  show OkOrFail (runFuncCFG T call (k + 4) _ #[.addr (.val p), .addr (.val q)] m) _
  rw [he, hw']
  exact hok.imp id fun ⟨r, hr, hm, p', hrs, hp'⟩ => ⟨r, hr, deadOnly_frame hm, _, hrs, immRv_box hp'⟩

theorem shrC {R : RtCtx} (hnat : R.nat = NatRep.none) (T : MTy → TypeAttr) (name : String) :
    PrimFnC R T ``Nat.shiftRight [.obj, .obj] .obj (shrFn name) := by
  intro call _ k m m₀ vs args w hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims impurePrims_shiftRight rfl hres
  obtain ⟨p, q, rfl, hp, hq, ha, hb⟩ := two_box hnat hrl
  have hw' := ofMono_nat hw
  by_cases hk : k < 4
  · exact .inl (run_shr_low T call k hk _ m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  obtain ⟨e, he, hok⟩ := run_shr T call k name m hp hq ha hb
  show OkOrFail (runFuncCFG T call (k + 4) _ #[.addr (.val p), .addr (.val q)] m) _
  rw [he, hw']
  exact hok.imp id fun ⟨r, hr, hm, p', hrs, hp'⟩ => ⟨r, hr, deadOnly_frame hm, _, hrs, immRv_box hp'⟩

/-- The builtins of the table `BitOp`. -/
theorem bitC {R : RtCtx} (hnat : R.nat = NatRep.none) (T : MTy → TypeAttr) (o : BitOp) (name : String) :
    PrimFnC R T o.prim [.obj, .obj] .obj (bitFn name o.word o.big) := by
  intro call _ k m m₀ vs args w hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims o.prim_impure o.prim_nat hres
  obtain ⟨p, q, rfl, hp, hq, ha, hb⟩ := two_box hnat hrl
  have hw' := ofMono_nat hw
  by_cases hk : k < 3
  · exact .inl (run_bit_low T call k hk _ _ o.hop m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  obtain ⟨p', he, hp'⟩ := run_bit T call k name _ o.hop m hp hq ha hb (o.sem_lt ha hb)
  rw [hw']
  exact .inr ⟨_, he, deadOnly_frame rfl, _, rfl, immRv_box hp'⟩

/-- A builtin that is one call of a runtime entry point other than `lean_nat_overflow_mul`: the knot
    has no such function, so the call fails. -/
theorem callFnC {R : RtCtx} (hnat : R.nat = NatRep.none) (T : MTy → TypeAttr) (name gs : String)
    (g : Name) (hgs : gs ∈ rtNames) (hgm : gs ≠ "lean_nat_overflow_mul") (op : Nat → Nat → Nat)
    (hg : impurePrims false g = (Mono.monoNatPrims false g).map ofMono)
    (hf : natPrims false g = some (nat2 fun a b => .nat (op a b))) :
    PrimFnC R T g [.obj, .obj] .obj (callFn name gs) := by
  intro call hrt k m m₀ vs args w hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims hg hf hres
  obtain ⟨p, q, rfl, hp, hq, ha, hb⟩ := two_box hnat hrl
  cases k with
  | zero => exact .inl (runFuncCFG_zero T call _ _ m)
  | succ k =>
    show OkOrFail (runFuncCFG T call (k + 1) _ #[.addr (.val p), .addr (.val q)] m) _
    rw [run_call]
    exact bind_fail (hrt.1 _ hgs hgm _ _)

/-- One related number is one pointer. -/
theorem rvList_num1 {R : RtCtx} {m : MemoryState} {a : Nat} {args : List RuntimeValue}
    (h : RvListT R m [.obj] [.num a] args) :
    ∃ p : Pointer, args = [.addr (.val p)] ∧ NatObj R.nat m p.address.toNat a := by
  obtain ⟨hl, -, hr⟩ := h
  match args, hl with
  | [r0], _ =>
    obtain ⟨p, rfl, hp⟩ := rv_obj_num (hr 0 (by simp) (by simp) (by simp))
    exact ⟨p, rfl, hp⟩

/-- As `callFnC`, for a builtin on one number. -/
theorem callFn1C (R : RtCtx) (T : MTy → TypeAttr) (name gs : String) (hgs : gs ∈ rtNames)
    (hgm : gs ≠ "lean_nat_overflow_mul") : PrimFnC R T ``Nat.log2 [.obj] .obj (call1Fn name gs) := by
  intro call hrt k m m₀ vs args w hrl hres
  obtain ⟨a, rfl, rfl⟩ := primRes_log2 hres
  obtain ⟨p, rfl, -⟩ := rvList_num1 hrl
  cases k with
  | zero => exact .inl (runFuncCFG_zero T call _ _ m)
  | succ k =>
    show OkOrFail (runFuncCFG T call (k + 1) _ #[.addr (.val p)] m) _
    rw [run_call1]
    exact bind_fail (hrt.1 _ hgs hgm _ _)

/-- The builtins with a specification under the counted heap. A new entry needs its proof in the lemmas that give one
    goal per entry: `primFnC_lit` (every number a box), `Free.builtinRun_lit` and `RcRet.builtinRun` (numbers of any
    size), and their variants. The other lemmas on the list hold for an added builtin on two numbers without change. -/
def natPrimsC : List Name :=
  [``Nat.decEq, ``Nat.beq, ``Nat.decLt, ``Nat.blt, ``Nat.decLe, ``Nat.ble, ``Nat.add, ``Nat.sub,
   ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.pow, ``Nat.shiftLeft, ``Nat.shiftRight,
   ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.gcd, ``Nat.log2]

/-- **The emitted function of each builtin of `natPrimsC` meets `PrimFnC`** at its signature. -/
theorem primFnC_lit {R : RtCtx} (hnat : R.nat = NatRep.none) (T : MTy → TypeAttr) {f : Name}
    (hf : f ∈ natPrimsC) {ps : List RTy} {rt : RTy} (hs : builtinSig f = some (ps, rt)) :
    ∃ fn, primLit f = some fn ∧ PrimFnC R T f ps rt fn := by
  revert f
  simp only [natPrimsC, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;>
    (intro hs; simp only [builtinSig, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs)
  · exact ⟨_, rfl, cmpC hnat T _ (pr := .eq) rfl _ impurePrims_decEq rfl fun a b w ha hb h => by
      rw [eval_eq_ofNat ha hb]
      by_cases hab : a = b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, cmpC hnat T _ (pr := .eq) rfl _ impurePrims_beq rfl fun a b w ha hb h => by
      rw [eval_eq_ofNat ha hb]
      by_cases hab : a = b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, cmpC hnat T _ (pr := .ult) rfl _ impurePrims_decLt rfl fun a b w ha hb h => by
      rw [eval_ult_ofNat ha hb]
      by_cases hab : a < b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, cmpC hnat T _ (pr := .ult) rfl _ impurePrims_blt rfl fun a b w ha hb h => by
      rw [eval_ult_ofNat ha hb]
      by_cases hab : a < b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, cmpC hnat T _ (pr := .ule) rfl _ impurePrims_decLe rfl fun a b w ha hb h => by
      rw [eval_ule_ofNat ha hb]
      by_cases hab : a ≤ b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, cmpC hnat T _ (pr := .ule) rfl _ impurePrims_ble rfl fun a b w ha hb h => by
      rw [eval_ule_ofNat ha hb]
      by_cases hab : a ≤ b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, addC hnat T _⟩
  · exact ⟨_, rfl, subC hnat T _⟩
  · exact ⟨_, rfl, mulC hnat T _⟩
  · exact ⟨_, rfl, divmodC hnat T _ ``Nat.div true impurePrims_div rfl⟩
  · exact ⟨_, rfl, divmodC hnat T _ ``Nat.mod false impurePrims_mod rfl⟩
  · exact ⟨_, rfl, callFnC hnat T _ _ ``Nat.pow (by simp [rtNames, rtExterns]) (by decide) (· ^ ·)
      impurePrims_pow rfl⟩
  · exact ⟨_, rfl, callFnC hnat T _ _ ``Nat.shiftLeft (by simp [rtNames, rtExterns]) (by decide)
      (· <<< ·) impurePrims_shiftLeft rfl⟩
  · exact ⟨_, rfl, shrC hnat T _⟩
  · exact ⟨_, rfl, bitC hnat T .land _⟩
  · exact ⟨_, rfl, bitC hnat T .lor _⟩
  · exact ⟨_, rfl, bitC hnat T .xor _⟩
  · exact ⟨_, rfl, callFnC hnat T _ _ ``Nat.gcd (by simp [rtNames, rtExterns]) (by decide) Nat.gcd
      impurePrims_gcd rfl⟩
  · exact ⟨_, rfl, callFn1C R T _ _ (by simp [rtNames, rtExterns]) (by decide)⟩

/-- The knot at the runtime entry points when its table has no function of their symbols. -/
theorem rtBox_knotRC [OvfRt] {T : MTy → TypeAttr} {fi : Nat} {fns : List (ByteArray × Nat × MFunc)}
    (hrt : ∀ s ∈ rtNames, fns.find? (fun q => q.1 == sym s) = none) (n : Nat) :
    RtBox (knotRC T fi fns n) := by
  have key : ∀ s ∈ rtNames, ∀ a m, (∃ e, knotRC T fi fns n (sym s) a m = .fail e) ∨
      s = "lean_nat_overflow_mul" ∧ knotRC T fi fns n (sym s) a m = ovfRt a m := by
    intro s hs a m
    have hne : ∀ t : String, t ∉ rtNames → sym s ≠ sym t := fun t ht h => ht (sym_inj h ▸ hs)
    have h1 := hne "pg_inc" (by simp [rtNames, rtExterns])
    have h2 := hne "pg_dec" (by simp [rtNames, rtExterns])
    have h3 := hne "pg_free" (by simp [rtNames, rtExterns])
    have h4 := hne "pg_alloc" (by simp [rtNames, rtExterns])
    cases n with
    | zero => exact .inl ⟨none, knotRC_zero_fn h1 h2 h3 h4 a m⟩
    | succ n =>
      show (∃ e, rcLim T fi [] _ (sym s) a m = _) ∨ _ ∧ rcLim T fi [] _ (sym s) a m = _
      rw [rcLim_other h1 h2 h3 h4]
      simp only [hrt s hs]
      by_cases hm : sym s = sym "lean_nat_overflow_mul"
      · exact .inr ⟨sym_inj hm, by rw [ite_eq_left hm]⟩
      · exact .inl ⟨none, by rw [ite_eq_right hm]⟩
  refine ⟨fun s hs hm a m => (key s hs a m).resolve_right fun h => hm h.1, fun a m => ?_⟩
  rcases key "lean_nat_overflow_mul" (by simp [rtNames, rtExterns]) a m with h | ⟨-, h⟩
  · exact .inl h
  · rw [h]; exact ovfRt_okOrFail a m

/-- A builtin of `natPrimsC` returns a number. -/
theorem primRes_num {f : Name} (hf : f ∈ natPrimsC) {vs : List IVal} {w : IVal}
    (h : primRes f vs = some w) : ∃ m, w = .num m := by
  revert f
  simp only [natPrimsC, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros
  -- the result is a number, or the truth value of a comparison
  all_goals
    intro h
    first
      | obtain ⟨a, b, -, h⟩ := primRes_natPrims rfl rfl h
      | (obtain ⟨a, -, h⟩ := primRes_log2 h; exact ⟨_, h⟩)
    all_goals first
      | exact ⟨_, ofMono_nat h⟩
      | (by_cases hab : a = b <;> simp [decV, boolV, ofMono?, hab] at h <;> exact ⟨_, h.symm⟩)
      | (by_cases hab : a < b <;> simp [decV, boolV, ofMono?, hab] at h <;> exact ⟨_, h.symm⟩)
      | (by_cases hab : a ≤ b <;> simp [decV, boolV, ofMono?, hab] at h <;> exact ⟨_, h.symm⟩)

/-- The arguments of a builtin of `natPrimsC` are two numbers, or one. -/
theorem primRes_shape {f : Name} (hf : f ∈ natPrimsC) {vs : List IVal} {w : IVal}
    (h : primRes f vs = some w) : (∃ a b, vs = [.num a, .num b]) ∨ ∃ a, vs = [.num a] := by
  revert f
  simp only [natPrimsC, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros
  all_goals
    intro h
    first
      | (obtain ⟨a, b, h, -⟩ := primRes_natPrims rfl rfl h; exact .inl ⟨a, b, h⟩)
      | (obtain ⟨a, h, -⟩ := primRes_log2 h; exact .inr ⟨a, h⟩)

/-- The arguments of a builtin of `natPrimsC` are numbers. -/
theorem primRes_all_num {f : Name} (hf : f ∈ natPrimsC) {vs : List IVal} {w : IVal}
    (h : primRes f vs = some w) : ∀ v ∈ vs, ∃ n, v = .num n := by
  rcases primRes_shape hf h with ⟨a, b, rfl⟩ | ⟨a, rfl⟩ <;> simp

/-- **The builtins at every level of the counted knot**: a builtin of `natPrimsC` whose emitted
    function is in the knot's table meets `PrimSpecC`. `hsy` is a computed fact on the name `f`
    (`decide +kernel` in a file that is not a `module`; part of `rcFragB`, `ProgCheckP`). -/
theorem primSpecC_knot [OvfRt] {R : RtCtx} (hnat : R.nat = NatRep.none) {T : MTy → TypeAttr} {fi : Nat}
    {fns : List (ByteArray × Nat × MFunc)} {Pg : IProg}
    (hrt : ∀ s ∈ rtNames, fns.find? (fun q => q.1 == sym s) = none) {f : Name}
    (hf : f ∈ natPrimsC) (hp : Pg.prim? f = impurePrims false f) {fuel : Nat}
    (hfn : ∀ fn, primLit f = some fn →
      fns.find? (fun q => q.1 == sym (mangle (nameStr f))) =
        some (sym (mangle (nameStr f)), fuel, fn))
    (hsy : mangle (nameStr f) ∉ ["pg_inc", "pg_dec", "pg_free", "pg_alloc"])
    {ps : List RTy} {rt : RTy} (hs : PrimSig Pg f ps rt) (n : Nat) :
    PrimSpecC R Pg (knotRC T fi fns n) f ps rt := by
  intro m m₀ vs args w hrl hcall
  obtain ⟨k, hcall⟩ := hcall
  have hres := callDecl_prim hs.1 hp hcall
  have hne : ∀ t ∈ ["pg_inc", "pg_dec", "pg_free", "pg_alloc"],
      sym (mangle (nameStr f)) ≠ sym t := fun t ht h => hsy (sym_inj h ▸ ht)
  have h1 := hne "pg_inc" (by simp)
  have h2 := hne "pg_dec" (by simp)
  have h3 := hne "pg_free" (by simp)
  have h4 := hne "pg_alloc" (by simp)
  cases n with
  | zero => exact .inl ⟨none, knotRC_zero_fn h1 h2 h3 h4 _ m⟩
  | succ n =>
    obtain ⟨fn, hl, hspec⟩ := primFnC_lit hnat T hf hs.2.2
    rw [knotRC_succ_fn h1 h2 h3 h4 (hfn fn hl)]
    exact hspec _ (rtBox_knotRC hrt n) fuel m m₀ vs args w hrl hres

end PureVeir.Proof.RcMain
