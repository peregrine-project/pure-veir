module

public import PureVeir.Proof.KnotPrim
public import PureVeir.Proof.PrimTable
public import PureVeir.Proof.RcMain.KnotP
public import PureVeir.Proof.RcMain.PrimFnC
public import PureVeir.Proof.Word.Comp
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
the others: a sum, product or left shift of `2^63` or more, and every call of `Nat.pow`, `Nat.gcd` and
`Nat.log2`. The specification allows the failure (`OkOrFail`), so **on these four it says nothing about a run that
succeeds in Lean**.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.Word (WordCert natPrimsW natPrimsW_R word_cert word_meaning)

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
  by_cases hs : a * b < 2 ^ 63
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
  obtain ⟨e, he, hok⟩ := run_mul T call k name m hp hq ha hb hs
  show OkOrFail (runFuncCFG T call (k + 3) _ #[.addr (.val p), .addr (.val q)] m) _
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

/-- No linked primitive has the symbol `lean_nat_overflow_mul`. -/
theorem natCalls_ne_ovf : ∀ e ∈ natCalls, e.sym ≠ "lean_nat_overflow_mul" := by decide +kernel

/-- A linked primitive, of any arity: the knot has no function of its symbol, so the call fails. -/
theorem linkedC {e : NatCall} (he : e ∈ natCalls) (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnC R T e.name (linkedPs e) .obj (linkedFn e) := by
  intro call hrt k m m₀ vs args w hrl hres
  cases k with
  | zero => exact .inl (runFuncCFG_zero T call _ _ m)
  | succ k =>
    rw [linkedFn, Prim.run_stub T call k _ _ _ _ m args (hrl.2.1.trans hrl.1)]
    exact bind_fail (hrt.1 _ (natCalls_rtNames e he) (natCalls_ne_ovf e he) _ _)

/-- `Nat.shiftLeft`: the short way returns the box of the result; the other runs are those of `callFn`. -/
theorem shlC {R : RtCtx} (hnat : R.nat = NatRep.none) (T : MTy → TypeAttr) (name : String) :
    PrimFnC R T ``Nat.shiftLeft [.obj, .obj] .obj (shlFn name) := by
  intro call hrt k m m₀ vs args w hrl hres
  obtain ⟨x, y, rfl, hw'⟩ := primRes_shiftLeft hres
  obtain ⟨p, q, rfl, hp, hq, -, -⟩ := two_box hnat hrl
  rcases run_shl T call k name m p q with ⟨-, h⟩ | h | ⟨a, b, p', ha, hb, -, -, hp', h⟩
  · exact .inl h
  · show OkOrFail (runFuncCFG T call k _ #[.addr (.val p), .addr (.val q)] m) _
    rw [h, run_call_name T call 0 name (mangle (nameStr ``Nat.shiftLeft))]
    exact linkedC (e := natCalls[1]) (List.getElem_mem _) R T call hrt 1 m m₀ _ _ w hrl hres
  · obtain rfl : x = a := by omega
    obtain rfl : y = b := by omega
    rw [hw']
    exact .inr ⟨_, h, deadOnly_frame rfl, _, rfl, immRv_box hp'⟩

/-- The emitted function of a linked primitive. -/
theorem linkCodeC {R : RtCtx} (hnat : R.nat = NatRep.none) (T : MTy → TypeAttr) :
    ∀ e ∈ natCalls, PrimFnC R T e.name (linkedPs e) .obj (linkCode e) :=
  linkCode_cases (P := fun e fn => PrimFnC R T e.name (linkedPs e) .obj fn) (fun _ he => linkedC he R T) (shlC hnat T _)

/-- One related number is one pointer. -/
theorem rvList_num1 {R : RtCtx} {m : MemoryState} {a : Nat} {args : List RuntimeValue}
    (h : RvListT R m [.obj] [.num a] args) :
    ∃ p : Pointer, args = [.addr (.val p)] ∧ NatObj R.nat m p.address.toNat a := by
  obtain ⟨hl, -, hr⟩ := h
  match args, hl with
  | [r0], _ =>
    obtain ⟨p, rfl, hp⟩ := rv_obj_num (hr 0 (by simp) (by simp) (by simp))
    exact ⟨p, rfl, hp⟩

/-- The builtins on two numbers whose emitted function computes on boxes itself. -/
def natPrimsI : List Name :=
  [``Nat.decEq, ``Nat.beq, ``Nat.decLt, ``Nat.blt, ``Nat.decLe, ``Nat.ble, ``Nat.add, ``Nat.sub,
   ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.shiftRight, ``Nat.land, ``Nat.lor, ``Nat.xor]

/-- The builtins on numbers: the inline ones, and the linked primitives of `natCalls`, of any arity. Their parameters are objects. -/
def natPrimsN : List Name := natPrimsI ++ natCalls.map (·.name)

/-- The builtins with a specification under the counted heap: those on numbers, and the operations on two machine
    words (`natPrimsW`), whose parameters are words. A new linked primitive is a line of `natCalls`, a new
    operation on words a line of `natPrimsW`; neither needs a proof here. A new inline builtin needs its proof in the
    lemmas that give one goal per entry of `natPrimsI`: `primFnC_lit` (every number a box), `Free.builtinRun_lit` and
    `RcRet.builtinRun` (numbers of any size), and their variants.

    **What the operations on words admit**: a word that is a local variable, from a literal, from another of these operations
    or from a comparison of numbers, and that a `cases` reads in the end. A word is not yet an argument or a result of a function, a field of a
    constructor or an argument of a closure (`declC` and `DSynP` ask for objects there), and no operation of the list makes a word from a
    number or a number from a word. No operation of `natPrimsW` takes or gives an object. -/
def natPrimsC : List Name := natPrimsN ++ natPrimsW

/-- A property of the builtins of `natPrimsC`, from the inline ones, the linked ones and the operations on words. -/
theorem natPrimsC_cases {P : Name → Prop} (h1 : ∀ f ∈ natPrimsI, P f) (h2 : ∀ e ∈ natCalls, P e.name)
    (h3 : ∀ {f fn ps rt}, WordCert f fn ps rt → P f) : ∀ {f : Name}, f ∈ natPrimsC → P f := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · rcases List.mem_append.mp hf with hf | hf
    · exact h1 f hf
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
      exact h2 e he
  · obtain ⟨fn, ps, rt, h⟩ := word_cert f (natPrimsW_R hf)
    exact h3 h

/-- The operations on words are builtins of the emitter. -/
theorem word_specPrims : ∀ f ∈ natPrimsW, specPrims.contains f = true := by
  simp only [natPrimsW, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, List.cons_append,
    List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> simp [specPrims]

theorem natPrimsC_spec : ∀ f ∈ natPrimsC, specPrims.contains f = true := by
  intro f hf
  rcases List.mem_append.mp hf with h | h
  case inr => exact word_specPrims f h
  rcases List.mem_append.mp h with h | h
  case inr =>
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact List.contains_iff_mem.mpr (natCalls_specPrims he)
  refine (?_ : ∀ f ∈ natPrimsI, specPrims.contains f = true) f h
  simp only [natPrimsI, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> simp [specPrims]

/-- Every builtin of `natPrimsC` has its emitted function. -/
theorem primLit_natPrimsC {f : Name} (hf : f ∈ natPrimsC) : (primLit f).isSome = true := by
  refine natPrimsC_cases (P := fun f => (primLit f).isSome = true) ?_
    (fun e he => by rw [primLit_call e he]; rfl) (fun h => by rw [h.lit]; rfl) hf
  simp only [natPrimsI, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> rfl

theorem natPrimsI_natPrimsC {f : Name} (h : f ∈ natPrimsI) : f ∈ natPrimsC :=
  List.mem_append_left _ (List.mem_append_left _ h)

theorem natCalls_natPrimsC {e : NatCall} (h : e ∈ natCalls) : e.name ∈ natPrimsC :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h))

/-- **The emitted function of each builtin of `natPrimsC` meets `PrimFnC`** at its signature. -/
theorem primFnC_lit {R : RtCtx} (hnat : R.nat = NatRep.none) (T : MTy → TypeAttr) {f : Name}
    (hf : f ∈ natPrimsC) {ps : List RTy} {rt : RTy} (hs : builtinSig f = some (ps, rt)) :
    ∃ fn, primLit f = some fn ∧ PrimFnC R T f ps rt fn := by
  refine natPrimsC_cases (P := fun f => builtinSig f = some (ps, rt) →
    ∃ fn, primLit f = some fn ∧ PrimFnC R T f ps rt fn) ?_ (fun e he hs => by
      rw [builtinSig_call e he] at hs; cases hs
      exact ⟨_, primLit_call e he, linkCodeC hnat T e he⟩) (fun h hs => by
      obtain ⟨rfl, rfl⟩ := h.unique hs
      exact ⟨_, h.lit, h.primFnC R T⟩) hf hs
  simp only [natPrimsI, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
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
  · exact ⟨_, rfl, shrC hnat T _⟩
  · exact ⟨_, rfl, bitC hnat T .land _⟩
  · exact ⟨_, rfl, bitC hnat T .lor _⟩
  · exact ⟨_, rfl, bitC hnat T .xor _⟩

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
  refine natPrimsC_cases (P := fun f => primRes f vs = some w → ∃ m, w = .num m) ?_ (fun e he h => by
    obtain ⟨ns, -, -, h⟩ := primRes_call he h; exact ⟨_, h⟩) (fun hc h => ((word_meaning _ hc.mem).onNums _ _ h).2) hf h
  simp only [natPrimsI, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros
  -- the result is a number, or the truth value of a comparison
  all_goals
    intro h
    obtain ⟨a, b, -, h⟩ := primRes_natPrims rfl rfl h
    all_goals first
      | exact ⟨_, ofMono_nat h⟩
      | (by_cases hab : a = b <;> simp [decV, boolV, ofMono?, hab] at h <;> exact ⟨_, h.symm⟩)
      | (by_cases hab : a < b <;> simp [decV, boolV, ofMono?, hab] at h <;> exact ⟨_, h.symm⟩)
      | (by_cases hab : a ≤ b <;> simp [decV, boolV, ofMono?, hab] at h <;> exact ⟨_, h.symm⟩)

/-- A list of numbers is the image of a list of numbers. -/
theorem nums_of_all : ∀ {vs : List IVal}, (∀ v ∈ vs, ∃ n, v = .num n) → ∃ ns : List Nat, vs = ns.map .num
  | [], _ => ⟨[], rfl⟩
  | v :: vs, h => by
    obtain ⟨n, rfl⟩ := h v List.mem_cons_self
    obtain ⟨ns, rfl⟩ := nums_of_all (vs := vs) fun v hv => h v (List.mem_cons_of_mem _ hv)
    exact ⟨n :: ns, rfl⟩

/-- The arguments of a builtin of `natPrimsC` are numbers, whatever its arity. -/
theorem primRes_shape {f : Name} (hf : f ∈ natPrimsC) {vs : List IVal} {w : IVal}
    (h : primRes f vs = some w) : ∃ ns : List Nat, vs = ns.map .num := by
  refine natPrimsC_cases (P := fun f => primRes f vs = some w → ∃ ns : List Nat, vs = ns.map .num) ?_
    (fun e he h => by obtain ⟨ns, -, h, -⟩ := primRes_call he h; exact ⟨_, h⟩)
    (fun hc h => nums_of_all ((word_meaning _ hc.mem).onNums _ _ h).1) hf h
  simp only [natPrimsI, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros
  all_goals
    intro h
    obtain ⟨a, b, h, -⟩ := primRes_natPrims rfl rfl h
    exact ⟨[a, b], h⟩

/-- The meaning of a builtin of `natPrimsC` returns only on as many arguments as its arity, so it is `primRes`. -/
theorem primRes_of_prim {f : Name} (hf : f ∈ natPrimsC) {ar : Nat} {g : List IVal → Option IVal}
    (h : impurePrims false f = some (ar, g)) {vs : List IVal} {w : IVal} (hw : g vs = some w) :
    primRes f vs = some w := by
  have hl : ar = vs.length → primRes f vs = some w := fun hl => by
    simp only [primRes, h, hl, ite_true]; exact hw
  refine hl ?_
  clear hl
  have key : ∀ {f : Name} {f' : Nat → Nat → Val}, impurePrims false f = (Mono.monoNatPrims false f).map ofMono →
      natPrims false f = some (nat2 f') → impurePrims false f = some (ar, g) → ar = vs.length := by
    intro f f' h0 h1 h'
    simp only [h0, Mono.monoNatPrims, h1, Option.map_some, ofMono, nat2, Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hw
    obtain ⟨ms, hms, hw⟩ := hw
    match ms, hw with
    | [.nat a, .nat b], _ => rw [mapM_toMono_nat2 hms]; rfl
  refine natPrimsC_cases (P := fun f => impurePrims false f = some (ar, g) → ar = vs.length) ?_ (fun e he h' => ?_)
    (fun hc h' => (word_meaning _ hc.mem).arity h' hw) hf h
  · simp only [natPrimsI, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    and_intros <;> exact key rfl rfl
  · simp only [impurePrims_call e he, Mono.monoNatPrims, natPrims_call e he, Option.map_some, ofMono, natN,
      Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hw
    obtain ⟨ms, hms, x, hx, -⟩ := hw
    split at hx
    · rename_i hl
      simp only [Option.map_map, Option.map_eq_some_iff] at hx
      obtain ⟨ns, hns, -⟩ := hx
      have h1 : ∀ {ms : List Val} {ns : List Nat}, ms.mapM Val.nat? = some ns → ms.length = ns.length := by
        intro ms
        induction ms with
        | nil => intro ns h; simp at h; simp [h]
        | cons x xs ih =>
          intro ns h
          simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨n, -, ns', h, rfl⟩ := h
          simp [ih h]
      rw [mapM_toMono_nats hms hns, List.length_map, ← h1 hns, hl]
    · cases hx

/-- The arguments of a builtin of `natPrimsC` are numbers. -/
theorem primRes_all_num {f : Name} (hf : f ∈ natPrimsC) {vs : List IVal} {w : IVal}
    (h : primRes f vs = some w) : ∀ v ∈ vs, ∃ n, v = .num n := by
  obtain ⟨ns, rfl⟩ := primRes_shape hf h
  intro v hv
  obtain ⟨n, -, rfl⟩ := List.mem_map.mp hv
  exact ⟨n, rfl⟩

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
