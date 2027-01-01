module

public import PureVeir.Proof.RcMain.PrimKnot
public import PureVeir.Proof.RcBig.RtView
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all PureVeir.Compiler.Mlir
import all Lean.Compiler.LCNF.Basic

/-!
# The emitted `Nat` builtins with a runtime

The builtins of `natPrimsC` on numbers of any size, for every representation `R.nat` of runtime numbers
and every oracle that meets `RtModels R.nat` and whose results on valid arguments are `RtGood` (`RtGoodN`).

`BuiltinRun R T f ps rt fn`: a run of the emitted function `fn` of the builtin `f` fails, or returns
from a memory `m'` one value related to λpure's result; `m'` is a growth (`Grow`) of the memory of the
call; a returned pointer is a box, an argument, or a new number object. `builtinRun_lit`: this holds for
each builtin of `natPrimsC`.

`Nat.add` and `Nat.mul` reach the runtime on a sum or a product of `2^63` or more,
`Nat.shiftLeft` on a result of `2^63` or more or a shift of 64 or more,
every builtin does when an argument is a number object, and the other linked primitives of `natCalls`, of any
arity, always do (`linkedB`).
-/

@[expose] public section

namespace PureVeir.Proof.RcBig

open PureVeir.Proof.RcMain
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The binary entry points that the inline builtins (`natPrimsI`) call. -/
def twoNames : List String :=
  ["lean_nat_big_add", "lean_nat_big_sub", "lean_nat_big_mul", "lean_nat_big_div", "lean_nat_big_mod",
   "lean_nat_big_eq", "lean_nat_big_lt", "lean_nat_big_le",
   "lean_nat_big_shiftr", "lean_nat_big_land", "lean_nat_big_lor", "lean_nat_big_xor"]

theorem twoNames_rt {s : String} (h : s ∈ twoNames) : s ∈ rtNames :=
  (show ∀ s ∈ twoNames, s ∈ rtNames by decide) s h

/-- The results of `E` on valid arguments are `RtGood`, at the entry points that the builtins of
    `natPrimsC` call. The numbers are those of the representation `N`; the calls are the calls of the
    emitted code: a number is `2^63` or more, except at the linked primitives of `natCalls`, which are called on
    all their arguments, whatever their number and size. -/
structure RtGoodN (N : NatRep) (E : CallOracle) : Prop where
  two : ∀ s ∈ twoNames, ∀ (m : MemoryState) (p q : Pointer) (a b : Nat), HeapInv m →
    NatObj N m p.address.toNat a → NatObj N m q.address.toNat b → (2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b) →
    ∀ r, E (sym s) #[.addr (.val p), .addr (.val q)] m = .ok r →
      RtGood #[.addr (.val p), .addr (.val q)] m r
  word : ∀ (m : MemoryState) (x : BitVec 64), HeapInv m → 2 ^ 63 ≤ x.toNat →
    ∀ r, E (sym "lean_big_usize_to_nat") #[.int 64 (.val x)] m = .ok r → RtGood #[.int 64 (.val x)] m r
  ovf : ∀ (m : MemoryState) (x y : BitVec 64), HeapInv m →
    ∀ r, E (sym "lean_nat_overflow_mul") #[.int 64 (.val x), .int 64 (.val y)] m = .ok r →
      RtGood #[.int 64 (.val x), .int 64 (.val y)] m r
  calls : ∀ e ∈ natCalls, ∀ (m : MemoryState) (xs : List (Pointer × Nat)), HeapInv m → xs.length = e.ar →
    (∀ x ∈ xs, NatObj N m x.1.address.toNat x.2) →
    ∀ r, E (sym e.sym) (linkArgs xs).toArray m = .ok r → RtGood (linkArgs xs).toArray m r

/-- The results of `E` at the runtime's entry points are `RtGood`, on all arguments. -/
def RtGoodO (E : CallOracle) : Prop :=
  ∀ s ∈ rtNames, ∀ a m r, E (sym s) a m = .ok r → RtGood a m r

theorem RtGoodO.good {E : CallOracle} (h : RtGoodO E) (N : NatRep) : RtGoodN N E :=
  ⟨fun s hs _ _ _ _ _ _ _ _ _ r hr => h s (twoNames_rt hs) _ _ r hr,
    fun _ _ _ _ r hr => h _ (by decide) _ _ r hr, fun _ _ _ _ r hr => h _ (by decide) _ _ r hr,
    fun e he _ _ _ _ _ r hr => h _ (natCalls_rtNames e he) _ _ r hr⟩

theorem goodRt_good (E : CallOracle) : RtGoodO (goodRt E) := fun _ _ _ _ _ h => (goodRt_iff.mp h).2

/-- The memory of a call: one frame deeper. -/
abbrev enterF (m : MemoryState) : MemoryState := { m with depth := m.depth + 1 }

/-- The result `r` of a builtin called in `m` on `args`. -/
def BuiltinPost (R : RtCtx) (rt : RTy) (w : IVal) (args : Array RuntimeValue) (m : MemoryState)
    (r : MemoryState × Array RuntimeValue) : Prop :=
  ∃ m', r.1 = m'.popFrame m.depth ∧ Grow (enterF m) m' ∧ HeapInv m' ∧ ∃ rv, r.2 = #[rv] ∧
    Rv R m' rt w rv ∧ ∀ p : Pointer, rv = .addr (.val p) →
      p.address.toNat % 2 = 1 ∨ rv ∈ args ∨ NumNew (enterF m) m' p.address.toNat

/-- The specification of an emitted builtin function on numbers of any size. -/
def BuiltinRun (R : RtCtx) (T : MTy → TypeAttr) (f : Name) (ps : List RTy) (rt : RTy) (fn : MFunc) :
    Prop :=
  ∀ (call : CallOracle), RtModels R.nat call → RtGoodN R.nat call → ∀ (k : Nat) (m : MemoryState)
    (vs : List IVal) (args : List RuntimeValue) (w : IVal), HeapInv m → RvListT R m ps vs args →
    primRes f vs = some w → OkOrFail (runFuncCFG T call k fn args.toArray m)
      (BuiltinPost R rt w args.toArray m)

section
variable {R : RtCtx} {rt : RTy} {w : IVal} {args : Array RuntimeValue} {m : MemoryState}

/-- A builtin that returns the result of a runtime call. -/
theorem callB {call : CallOracle} {s : String} {a : Array RuntimeValue}
    (hg : ∀ r, call (sym s) a (enterF m) = .ok r → RtGood a (enterF m) r)
    (ha : ∀ p : Pointer, RuntimeValue.addr (.val p) ∈ a → .addr (.val p) ∈ args)
    (hc : OkOrFail (call (sym s) a (enterF m)) fun r => HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt w rv) :
    OkOrFail ((call (sym s) a { m with depth := m.depth + 1 }) >>= fun r => match r.2.toList with
        | [rv] => .ok (r.1.popFrame m.depth, #[rv])
        | _ => .fail none) (BuiltinPost R rt w args m) := by
  rcases hc with ⟨e, he⟩ | ⟨⟨m', rs⟩, he, hi, rv, hrs, hq⟩
  · exact .inl ⟨e, by rw [he]; rfl⟩
  · simp only at hrs; subst hrs
    obtain ⟨h1, h2⟩ := hg _ he
    refine .inr ⟨(m'.popFrame m.depth, #[rv]), by rw [he]; rfl, m', rfl, h1, hi, rv, rfl, hq, ?_⟩
    rintro p rfl
    exact (h2 p rfl).imp id (Or.imp (ha p) id)

/-- A builtin that changes no memory and returns a value related to `w` in every memory. -/
theorem immB (hinv : HeapInv m) {rv : RuntimeValue} (hrv : ∀ m', Rv R m' rt w rv)
    (hp : ∀ p : Pointer, rv = .addr (.val p) → p.address.toNat % 2 = 1) :
    BuiltinPost R rt w args m (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth, #[rv]) :=
  ⟨enterF m, rfl, Grow.refl _, heapInv_depth hinv _, rv, rfl, hrv _, fun p h => .inl (hp p h)⟩

theorem boxB (hinv : HeapInv m) {p : Pointer} {c : Nat} (hp : p.address.toNat = 2 * c + 1) :
    BuiltinPost R .obj (.num c) args m
      (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth, #[.addr (.val p)]) := by
  have h64 := p.address.toNat_lt
  refine immB hinv (fun m' => ?_) fun q h => by cases h; omega
  simp only [Rv, RObj, NatObj, boxWord]
  exact .inl ⟨by omega, hp⟩

theorem imm_of {e : Interp (MemoryState × Array RuntimeValue)} {c : Nat} (hinv : HeapInv m)
    (h : OkOrFail e fun r => r.1 = ({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth ∧
        ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧ p'.address.toNat = 2 * c + 1) :
    OkOrFail e (BuiltinPost R .obj (.num c) args m) := by
  refine h.imp id fun ⟨r, hr, hm, p', hrs, hp'⟩ => ⟨r, hr, ?_⟩
  obtain ⟨m', rs⟩ := r
  simp only at hm hrs; subst hm hrs
  exact boxB hinv hp'

/-- The model of an entry point with a number result. -/
theorem natRes {n : Nat} {x : Interp (MemoryState × Array RuntimeValue)} {m₁ : MemoryState}
    (h : OkOrFail x fun r => RtAlloc m₁ r.1 ∧ ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧
      NatObj R.nat r.1 p'.address.toNat n) :
    OkOrFail x fun r => HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 .obj (.num n) rv :=
  (natRes_post h).imp id fun ⟨r, hr, ha, h⟩ => ⟨r, hr, ha.heap, h⟩

end

variable {R : RtCtx} (T : MTy → TypeAttr)

/-- The slow path of a binary builtin: an argument is a number object. -/
theorem big2B {rt : RTy} {w : IVal} {call : CallOracle} {fn : MFunc} {rty : MTy}
    {g : String} {rest : List MBlock}
    (hb : fn.blocks = natEntry :: natBig rty g :: rest) (k : Nat) (m : MemoryState) (p q : Pointer)
    (hev : ¬ (p.address.toNat % 2 = 1 ∧ q.address.toNat % 2 = 1))
    (hg : ∀ r, call (sym g) #[.addr (.val p), .addr (.val q)] (enterF m) = .ok r →
      RtGood #[.addr (.val p), .addr (.val q)] (enterF m) r)
    (hc : OkOrFail (call (sym g) #[.addr (.val p), .addr (.val q)] (enterF m))
      fun r => HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt w rv) :
    OkOrFail (runFuncCFG T call k fn #[.addr (.val p), .addr (.val q)] m)
      (BuiltinPost R rt w #[.addr (.val p), .addr (.val q)] m) := by
  match k with
  | 0 => exact .inl (runFuncCFG_zero T call _ _ m)
  | 1 => exact .inl (run_big2_one T call fn rty g rest hb m p q)
  | k + 2 =>
    rw [run_big2 T call fn rty g rest hb k m p q hev]
    exact callB hg (fun _ h => h) hc

/-- The slow path with a number result. -/
theorem big2N {call : CallOracle} (hg : RtGoodN R.nat call) {fn : MFunc}
    {g : String} (hs : g ∈ twoNames) {rest : List MBlock}
    (hb : fn.blocks = natEntry :: natBig .ptr g :: rest) (k : Nat) {m : MemoryState} (hinv : HeapInv m)
    {p q : Pointer} {a b : Nat} (hp : NatObj R.nat m p.address.toNat a)
    (hq : NatObj R.nat m q.address.toNat b) (hbig : 2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b)
    (hev : ¬ (p.address.toNat % 2 = 1 ∧ q.address.toNat % 2 = 1))
    {op : Nat → Nat → Nat} (hm : NatFn2 R.nat (call (sym g)) op) :
    OkOrFail (runFuncCFG T call k fn #[.addr (.val p), .addr (.val q)] m)
      (BuiltinPost R .obj (.num (op a b)) #[.addr (.val p), .addr (.val q)] m) :=
  big2B T hb k m p q hev (hg.two g hs _ p q a b (heapInv_depth hinv _)
    (hp.mono (extends_depth m _)) (hq.mono (extends_depth m _)) hbig) (natRes (hm _ p q a b (heapInv_depth hinv _)
    (hp.mono (extends_depth m _)) (hq.mono (extends_depth m _)) hbig))

theorem cmpB {g : Name} (name : String) {pred : Nat} {pr : LLVM.IntPred}
    (hpr : LLVM.IntPred.fromNat pred = some pr) (gs : String) (hgs : gs ∈ twoNames)
    (rel : Nat → Nat → Bool) (hrt : ∀ {N E}, RtModels N E → NatCmp2 N (E (sym gs)) rel)
    (hg : impurePrims false g = (Mono.monoNatPrims false g).map ofMono)
    {f : Nat → Nat → Val} (hf : natPrims false g = some (nat2 f))
    (hsem : ∀ a b w, a < 2 ^ 63 → b < 2 ^ 63 → ofMono? (match f a b with
      | .ctor ``Decidable.intro [_, b, _] => b
      | v => v) = some w →
      w = .num (if LLVM.IntPred.eval pr (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) then 1 else 0))
    (hsemB : ∀ a b w, ofMono? (match f a b with
      | .ctor ``Decidable.intro [_, b, _] => b
      | v => v) = some w → w = .num (if rel a b then 1 else 0)) :
    BuiltinRun R T g [.obj, .obj] (.u 8) (cmpFn name pred gs) := by
  intro call hmod hgood k m vs args w hinv hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims hg hf hres
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  · have hw' := hsem a b w ha hb hw
    match k with
    | 0 => exact .inl (runFuncCFG_zero T call _ _ m)
    | 1 => exact .inl (run_cmp1 T call name pred pr hpr m hp hq gs)
    | k + 2 =>
      refine .inr ⟨_, run_cmp T call (k + 2) (by omega) name pred pr hpr gs m hp hq, ?_⟩
      refine immB hinv (fun m' => ?_) fun p h => by cases h
      rw [hw']
      exact ⟨rfl, toNat_zext_ofBool _⟩
  · have hw' := hsemB a b w hw
    subst hw'
    refine big2B T rfl k m p q hev (hgood.two gs hgs _ p q a b (heapInv_depth hinv _)
      (hp0.mono (extends_depth m _)) (hq0.mono (extends_depth m _)) hbig) ?_
    rcases hrt hmod (enterF m) p q a b (heapInv_depth hinv _)
      (hp0.mono (extends_depth m _)) (hq0.mono (extends_depth m _)) hbig with
      h | ⟨⟨m', rs⟩, he, h1, h2⟩
    · exact .inl h
    · simp only at h1 h2; subst h1 h2
      exact .inr ⟨_, he, heapInv_depth hinv _, _, rfl, rfl, by cases rel a b <;> rfl⟩

theorem addB (name : String) : BuiltinRun R T ``Nat.add [.obj, .obj] .obj (addFn name) := by
  intro call hmod hgood k m vs args w hinv hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims impurePrims_add rfl hres
  have hw' := ofMono_nat hw
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hw'
  subst hw'
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr => exact big2N T hgood (by simp [twoNames]) rfl k hinv hp0 hq0 hbig hev hmod.add
  by_cases hk : k < 3
  · exact .inl (run_add_low T call k hk _ m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  by_cases hab : a + b < 2 ^ 63
  · cases k with
    | zero => exact .inl (run_add_three T call _ m hp hq hab)
    | succ k =>
      obtain ⟨e, he, hok⟩ := run_add T call k name m hp hq ha hb hab
      show OkOrFail (runFuncCFG T call (k + 4) _ #[.addr (.val p), .addr (.val q)] m) _
      rw [he]
      exact imm_of hinv hok
  · show OkOrFail (runFuncCFG T call (k + 3) _ #[.addr (.val p), .addr (.val q)] m) _
    rw [run_add_ovf T call k _ m hp hq ha hb (by omega)]
    have hx : (BitVec.ofNat 64 (a + b)).toNat = a + b := by
      simp only [BitVec.toNat_ofNat]; omega
    have h1 := hmod.usizeToNat (enterF m) (BitVec.ofNat 64 (a + b)) (heapInv_depth hinv _) (by omega)
    rw [hx] at h1
    exact callB (hgood.word _ _ (heapInv_depth hinv _) (by omega)) (fun p h => by simp at h) (natRes h1)

theorem subB (name : String) : BuiltinRun R T ``Nat.sub [.obj, .obj] .obj (subFn name) := by
  intro call hmod hgood k m vs args w hinv hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims impurePrims_sub rfl hres
  have hw' := ofMono_nat hw
  subst hw'
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr => exact big2N T hgood (by simp [twoNames]) rfl k hinv hp0 hq0 hbig hev hmod.sub
  by_cases hk : k < 4
  · exact .inl (run_sub_low T call k hk _ m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  obtain ⟨e, he, hok⟩ := run_sub T call k name m hp hq ha hb
  show OkOrFail (runFuncCFG T call (k + 4) _ #[.addr (.val p), .addr (.val q)] m) _
  rw [he]
  exact imm_of hinv hok

theorem mulB (name : String) : BuiltinRun R T ``Nat.mul [.obj, .obj] .obj (mulFn name) := by
  intro call hmod hgood k m vs args w hinv hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims impurePrims_mul rfl hres
  have hw' := ofMono_nat hw
  subst hw'
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr => exact big2N T hgood (by simp [twoNames]) rfl k hinv hp0 hq0 hbig hev hmod.mul
  by_cases hk : k < 3
  · exact .inl (run_mul_low T call k hk _ m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  by_cases hs : a * b < 2 ^ 63
  case neg =>
    show OkOrFail (runFuncCFG T call (k + 3) _ #[.addr (.val p), .addr (.val q)] m) _
    rw [run_mul_ovf T call k _ m hp hq ha hb hs]
    have hx : ∀ n, n < 2 ^ 63 → (BitVec.ofNat 64 n).toNat = n := fun n hn => by
      simp only [BitVec.toNat_ofNat]; omega
    have h1 := hmod.overflowMul (enterF m) (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) (heapInv_depth hinv _)
    rw [hx a ha, hx b hb] at h1
    exact callB (hgood.ovf _ _ _ (heapInv_depth hinv _)) (fun p h => by simp at h) (natRes h1)
  obtain ⟨e, he, hok⟩ := run_mul T call k name m hp hq ha hb hs
  show OkOrFail (runFuncCFG T call (k + 3) _ #[.addr (.val p), .addr (.val q)] m) _
  rw [he]
  exact imm_of hinv hok

theorem divmodB (name : String) (g : Name) (isDiv : Bool)
    (hg : impurePrims false g = (Mono.monoNatPrims false g).map ofMono)
    (hf : natPrims false g = some (nat2 fun a b => .nat (if isDiv then a / b else a % b))) :
    BuiltinRun R T g [.obj, .obj] .obj
      (divFn name (if isDiv then "udiv" else "urem") (if isDiv then "c11" else "v9")
        (if isDiv then "lean_nat_big_div" else "lean_nat_big_mod")) := by
  intro call hmod hgood k m vs args w hinv hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims hg hf hres
  have hw' := ofMono_nat hw
  subst hw'
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr =>
    cases isDiv with
    | true => exact big2N T hgood (by simp [twoNames]) rfl k hinv hp0 hq0 hbig hev hmod.div
    | false => exact big2N T hgood (by simp [twoNames]) rfl k hinv hp0 hq0 hbig hev hmod.mod
  by_cases hk : k < 4
  · exact .inl (run_div_low T call k hk _ isDiv m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  obtain ⟨e, he, hok⟩ := run_div T call k name isDiv m hp hq ha hb
  show OkOrFail (runFuncCFG T call (k + 4) _ #[.addr (.val p), .addr (.val q)] m) _
  rw [he]
  exact imm_of hinv hok

theorem shrB (name : String) : BuiltinRun R T ``Nat.shiftRight [.obj, .obj] .obj (shrFn name) := by
  intro call hmod hgood k m vs args w hinv hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims impurePrims_shiftRight rfl hres
  have hw' := ofMono_nat hw
  subst hw'
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr => exact big2N T hgood (by simp [twoNames]) rfl k hinv hp0 hq0 hbig hev hmod.shiftr
  by_cases hk : k < 4
  · exact .inl (run_shr_low T call k hk _ m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  obtain ⟨e, he, hok⟩ := run_shr T call k name m hp hq ha hb
  show OkOrFail (runFuncCFG T call (k + 4) _ #[.addr (.val p), .addr (.val q)] m) _
  rw [he]
  exact imm_of hinv hok

/-- The builtins of the table `BitOp`. -/
theorem bitB (o : BitOp) (name : String) :
    BuiltinRun R T o.prim [.obj, .obj] .obj (bitFn name o.word o.big) := by
  intro call hmod hgood k m vs args w hinv hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims o.prim_impure o.prim_nat hres
  have hw' := ofMono_nat hw
  subst hw'
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr =>
    exact big2N T hgood (by cases o <;> simp [twoNames, BitOp.big]) rfl k hinv hp0 hq0 hbig hev (hmod.bit o)
  by_cases hk : k < 3
  · exact .inl (run_bit_low T call k hk _ _ o.hop m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  obtain ⟨p', he, hp'⟩ := run_bit T call k name _ o.hop m hp hq ha hb (o.sem_lt ha hb)
  exact .inr ⟨_, he, boxB hinv hp'⟩

/-- A linked primitive of `natCalls`, of any arity: one call of its symbol. -/
theorem linkedB {e : NatCall} (he : e ∈ natCalls) :
    BuiltinRun R T e.name (linkedPs e) .obj (linkedFn e) := by
  intro call hmod hgood k m vs args w hinv hrl hres
  obtain ⟨ns, hns, rfl, rfl⟩ := primRes_call he hres
  obtain ⟨xs, rfl, rfl, hx⟩ := rvList_link hrl
  cases k with
  | zero => exact .inl (runFuncCFG_zero T call _ _ m)
  | succ k =>
    have hl : xs.length = e.ar := by simpa using hns
    have hx' := fun x h => (hx x h).mono (extends_depth m (m.depth + 1))
    rw [run_linked T call k e m xs hl]
    exact callB (hgood.calls e he _ xs (heapInv_depth hinv _) hl hx') (fun _ h => h)
      (natRes (hmod.calls e he _ xs (heapInv_depth hinv _) hl hx'))

theorem shlB (name : String) : BuiltinRun R T ``Nat.shiftLeft [.obj, .obj] .obj (shlFn name) := by
  intro call hmod hgood k m vs args w hinv hrl hres
  obtain ⟨x, y, rfl, hw'⟩ := primRes_shiftLeft hres
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases run_shl T call k name m p q with ⟨-, h⟩ | h | ⟨a, b, p', hp, hq, -, -, hp', h⟩
  · exact .inl h
  · show OkOrFail (runFuncCFG T call k _ #[.addr (.val p), .addr (.val q)] m) _
    rw [h, run_call_name T call 0 name (mangle (nameStr ``Nat.shiftLeft))]
    exact linkedB T (e := natCalls[1]) (List.getElem_mem _) call hmod hgood 1 m _ _ w hinv hrl hres
  · obtain rfl := natObj_box_eq hp0 hp
    obtain rfl := natObj_box_eq hq0 hq
    rw [hw']
    exact .inr ⟨_, h, boxB hinv hp'⟩

/-- The emitted function of a linked primitive. -/
theorem linkCodeB : ∀ e ∈ natCalls, BuiltinRun R T e.name (linkedPs e) .obj (linkCode e) :=
  linkCode_cases (P := fun e fn => BuiltinRun R T e.name (linkedPs e) .obj fn) (fun _ he => linkedB T he) (shlB T _)

/-- An operation on words: no call, and no change of the memory. -/
theorem wordB {f : Name} {fn : MFunc} {ps : List RTy} {rt : RTy} (h : PureVeir.Proof.Word.WordCert f fn ps rt) :
    BuiltinRun R T f ps rt fn := by
  intro call _ _ k m vs args w hinv hrl hres
  refine ((PureVeir.Proof.Word.word_run h hrl hres T call m).1 k).mono fun ⟨m', rs⟩ ⟨h1, rv, h2, h3⟩ => ?_
  simp only at h1 h2
  subst h1 h2
  exact immB hinv (h3.rv R).1 (h3.rv R).2

/-- **The emitted function of each builtin of `natPrimsC` meets `BuiltinRun`** at its signature. -/
theorem builtinRun_lit {f : Name} (hf : f ∈ natPrimsC) {ps : List RTy} {rt : RTy}
    (hs : builtinSig f = some (ps, rt)) :
    ∃ fn, primLit f = some fn ∧ BuiltinRun R T f ps rt fn := by
  -- one goal per entry of the list, whatever its length
  refine natPrimsC_cases (P := fun f => builtinSig f = some (ps, rt) →
    ∃ fn, primLit f = some fn ∧ BuiltinRun R T f ps rt fn) ?_ (fun e he hs => by
      rw [builtinSig_call e he] at hs; cases hs
      exact ⟨_, primLit_call e he, linkCodeB T e he⟩) (fun h hs => by
      obtain ⟨rfl, rfl⟩ := h.unique hs
      exact ⟨_, h.lit, wordB T h⟩) hf hs
  simp only [natPrimsI, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;>
    (intro hs; simp only [builtinSig, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs)
  · exact ⟨_, rfl, cmpB T _ (pr := .eq) rfl _ (by simp [twoNames]) (fun a b => decide (a = b))
      (fun h => h.eq) impurePrims_decEq rfl (fun a b w ha hb h => by
        rw [eval_eq_ofNat ha hb]
        by_cases hab : a = b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h])
      fun a b w h => by
        by_cases hab : a = b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, cmpB T _ (pr := .eq) rfl _ (by simp [twoNames]) (fun a b => decide (a = b))
      (fun h => h.eq) impurePrims_beq rfl (fun a b w ha hb h => by
        rw [eval_eq_ofNat ha hb]
        by_cases hab : a = b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h])
      fun a b w h => by
        by_cases hab : a = b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, cmpB T _ (pr := .ult) rfl _ (by simp [twoNames]) (fun a b => decide (a < b))
      (fun h => h.lt) impurePrims_decLt rfl (fun a b w ha hb h => by
        rw [eval_ult_ofNat ha hb]
        by_cases hab : a < b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h])
      fun a b w h => by
        by_cases hab : a < b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, cmpB T _ (pr := .ult) rfl _ (by simp [twoNames]) (fun a b => decide (a < b))
      (fun h => h.lt) impurePrims_blt rfl (fun a b w ha hb h => by
        rw [eval_ult_ofNat ha hb]
        by_cases hab : a < b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h])
      fun a b w h => by
        by_cases hab : a < b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, cmpB T _ (pr := .ule) rfl _ (by simp [twoNames]) (fun a b => decide (a ≤ b))
      (fun h => h.le) impurePrims_decLe rfl (fun a b w ha hb h => by
        rw [eval_ule_ofNat ha hb]
        by_cases hab : a ≤ b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h])
      fun a b w h => by
        by_cases hab : a ≤ b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, cmpB T _ (pr := .ule) rfl _ (by simp [twoNames]) (fun a b => decide (a ≤ b))
      (fun h => h.le) impurePrims_ble rfl (fun a b w ha hb h => by
        rw [eval_ule_ofNat ha hb]
        by_cases hab : a ≤ b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h])
      fun a b w h => by
        by_cases hab : a ≤ b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, addB T _⟩
  · exact ⟨_, rfl, subB T _⟩
  · exact ⟨_, rfl, mulB T _⟩
  · exact ⟨_, rfl, divmodB T _ ``Nat.div true impurePrims_div rfl⟩
  · exact ⟨_, rfl, divmodB T _ ``Nat.mod false impurePrims_mod rfl⟩
  · exact ⟨_, rfl, shrB T _⟩
  · exact ⟨_, rfl, bitB T .land _⟩
  · exact ⟨_, rfl, bitB T .lor _⟩
  · exact ⟨_, rfl, bitB T .xor _⟩
end PureVeir.Proof.RcBig
