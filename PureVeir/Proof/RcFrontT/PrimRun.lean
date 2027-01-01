module

public import PureVeir.Proof.RcFrontT.Bytes
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all PureVeir.Compiler.Mlir
import all Lean.Compiler.LCNF.Basic

/-!
# The emitted builtins return, with the bytes of the model

The text of `RcRet/PrimRun.lean` with the bounds of `RcFrontT/Bytes.lean`, which have the same names. New is
`mRt_total`: the model runtime of the world without a gap meets the contract `RtCnt`.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet.Bor

open PureVeir.Proof.RcBig (Grow enterF)
open PureVeir.Proof.RcBig.RcMain (rvList_nums)
open PureVeir.Proof.RcMain.Free
open PureVeir.Proof.RcLink (TOK ConfL)
open PureVeir.Proof.RcMain
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The bytes that the builtin `f` allocates on two numbers in the model. -/
def primNB (f : Name) (a b : Nat) : Nat :=
  let small := a < 2 ^ 63 ∧ b < 2 ^ 63
  match f with
  | ``Nat.add => if small then (if a + b < 2 ^ 63 then 0 else 96) else addB a b
  | ``Nat.sub => if small then 0 else subB a b
  | ``Nat.mul => if small then (if a * b < 2 ^ 63 then 0 else ovfB) else mulB a b
  | ``Nat.div => if small then 0 else dmB true a b
  | ``Nat.mod => if small then 0 else dmB false a b
  | ``Nat.shiftRight => if small then 0 else shrB a b
  | ``Nat.land => if small then 0 else bitB a b
  | ``Nat.lor => if small then 0 else bitB a b
  | ``Nat.xor => if small then 0 else bitB a b
  | _ => 0

/-- The bytes that a linked primitive allocates in the model, of any arity. As in `RcRet.callB`, a kernel has `2 ^ 64`: the
    model runtime has no function for it (`Arena.mRt_kernels`). -/
def callB (f : Name) (ns : List Nat) : Nat :=
  match f, ns with
  | ``Nat.pow, [a, b] => powB a b
  | ``Nat.shiftLeft, [a, b] => shiftB a b
  | ``Nat.gcd, [a, b] => gcdB a b
  | ``Nat.log2, [a] => log2B a
  | _, _ => 2 ^ 64

theorem callB_kernels : ∀ e ∈ natKernels, ∀ ns, callB e.name ns = 2 ^ 64 := by
  simp only [natKernels, natCalls, List.drop_succ_cons, List.drop_zero, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  and_intros <;> intro ns <;> rfl

/-- The bytes that the builtin `f` allocates on values in the model. -/
def primB (f : Name) (vs : List IVal) : Nat :=
  match natCall? f with
  | some _ => callB f (vs.filterMap ivNum?)
  | none => match vs with
    | [.num a, .num b] => primNB f a b
    | _ => 0

theorem primB_two {f : Name} (h : natCall? f = none) (a b : Nat) : primB f [.num a, .num b] = primNB f a b := by
  simp only [primB, h]

theorem primB_call {e : NatCall} (he : e ∈ natCalls) (ns : List Nat) : primB e.name (ns.map .num) = callB e.name ns := by
  simp only [primB, natCall?_mem e he, List.filterMap_map]
  congr 1
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [List.filterMap_cons, Function.comp_apply, ivNum?, ih]

/-- **The specification of a builtin under the counted heap**: as `RcRet.PrimSpecC`, with the bytes of the model. -/
def PrimSpecC [NumM] [LiveB] [LimB] (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (ps : List RTy) (rt : RTy) :
    Prop :=
  ∀ (U G : List CEnt) (Tk D : List Nat) (m m₀ : MemoryState) (vs : List IVal) (args : List RuntimeValue)
    (w : IVal) (c : Nat), CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → CHeap U m G Tk → CClosed G Tk →
    (rt = .obj → total G Tk + 1 < 2 ^ 32) → Room LimB.lim (primB f vs + c) m → Arena LimB.base m →
    RvListT R m₀ ps vs args →
    (∀ p : Pointer, .addr (.val p) ∈ args →
      p.address.toNat % 2 = 1 ∨ p.address.toNat ∈ Tk ++ G.flatMap CEnt.ws) →
    (∃ n, callDecl Pg n f vs = .ok w) →
    OkOrFail (call (sym (mangle (nameStr f))) args.toArray m)
      fun r => ∃ U' D' m₀' G' rv, r.2 = #[rv] ∧ CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧
        Extends m₀ m₀' ∧ Rv R m₀' rt w rv ∧ (∀ g ∈ G, g ∈ G') ∧ ResHeap U' r.1 G' Tk (total G Tk) rt rv ∧
        Room LimB.lim c r.1 ∧ Arena LimB.base r.1


/-- Two arguments of an entry point: numbers with a reference, and different objects have different heap objects. -/
structure Args2 [NumM] (inc : Prop) (m : MemoryState) (p q : Pointer) : Prop where
  fst : NumArg inc m p
  snd : NumArg inc m q
  sep : NumSep m p q

theorem Args2.enter [NumM] {i : Prop} {m : MemoryState} {p q : Pointer} (h : Args2 i m p q) : Args2 i (enterF m) p q :=
  ⟨h.1.enter, h.2.enter, h.3.enter⟩

theorem Args2.imp [NumM] {i i' : Prop} {m : MemoryState} {p q : Pointer} (h : Args2 i m p q) (hi : i' → i) :
    Args2 i' m p q := ⟨h.1.imp hi, h.2.imp hi, h.3⟩

theorem Args2.tt [NumM] {m : MemoryState} {p q : Pointer} (h : Args2 (RTy.obj = .obj) m p q) : Args2 True m p q :=
  h.imp fun _ => rfl

section Mode
variable [NumM] [LimB]

/-- A binary entry point with a number result, for operands with `P`, within `bd` bytes. -/
def CFn2 (N : NatRep) (f : RcMain.Free.Entry) (P : Nat → Nat → Prop) (bd op : Nat → Nat → Nat) : Prop :=
  ∀ (c : Nat) (m : MemoryState) (p q : Pointer) (a b : Nat), HeapInv m → NLA m → Room LimB.lim (bd a b + c) m →
    NatObj N m p.address.toNat a → NatObj N m q.address.toNat b → Args2 True m p q → P a b →
    OkOrFail (f #[.addr (.val p), .addr (.val q)] m) fun r =>
      After (fun x => x = p ∨ x = q) c m r ∧
        ∃ x : Pointer, r.2 = #[.addr (.val x)] ∧ NatObj N r.1 x.address.toNat (op a b)

/-- **A linked primitive of any arity**: as `CFn2`, for `ar` numbers; any two arguments meet `Args2`. -/
def CFnN (N : NatRep) (f : RcMain.Free.Entry) (ar : Nat) (bd op : List Nat → Nat) : Prop :=
  ∀ (c : Nat) (m : MemoryState) (xs : List (Pointer × Nat)), HeapInv m → NLA m →
    Room LimB.lim (bd (xs.map (·.2)) + c) m → xs.length = ar →
    (∀ x ∈ xs, NatObj N m x.1.address.toNat x.2) → (∀ x ∈ xs, ∀ y ∈ xs, Args2 True m x.1 y.1) →
    OkOrFail (f (linkArgs xs).toArray m) fun r => After (fun p => p ∈ xs.map (·.1)) c m r ∧
      ∃ x : Pointer, r.2 = #[.addr (.val x)] ∧ NatObj N r.1 x.address.toNat (op (xs.map (·.2)))

/-- A comparison. -/
def CCmp2 (N : NatRep) (f : RcMain.Free.Entry) (rel : Nat → Nat → Bool) : Prop :=
  ∀ (c : Nat) (m : MemoryState) (p q : Pointer) (a b : Nat), HeapInv m → NLA m → Room LimB.lim c m →
    NatObj N m p.address.toNat a → NatObj N m q.address.toNat b → Args2 False m p q → (2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b) →
    OkOrFail (f #[.addr (.val p), .addr (.val q)] m) fun r =>
      After (fun _ => False) c m r ∧ r.2 = #[.int 8 (.val (BitVec.ofNat 8 (if rel a b then 1 else 0)))]

/-- **The contract of a runtime with counted numbers, for runs that return.** -/
structure RtCnt (N : NatRep) (E : CallOracle) : Prop where
  add : CFn2 N (E (sym "lean_nat_big_add")) BigArg addB (· + ·)
  sub : CFn2 N (E (sym "lean_nat_big_sub")) BigArg subB (· - ·)
  mul : CFn2 N (E (sym "lean_nat_big_mul")) BigArg mulB (· * ·)
  div : CFn2 N (E (sym "lean_nat_big_div")) BigArg (dmB true) (· / ·)
  mod : CFn2 N (E (sym "lean_nat_big_mod")) BigArg (dmB false) (· % ·)
  eq : CCmp2 N (E (sym "lean_nat_big_eq")) fun a b => decide (a = b)
  lt : CCmp2 N (E (sym "lean_nat_big_lt")) fun a b => decide (a < b)
  le : CCmp2 N (E (sym "lean_nat_big_le")) fun a b => decide (a ≤ b)
  word : ∀ (c : Nat) (m : MemoryState) (x : BitVec 64), HeapInv m → NLA m → Room LimB.lim (96 + c) m →
    OkOrFail (E (sym "lean_big_usize_to_nat") #[.int 64 (.val x)] m) fun r =>
      After (fun _ => False) c m r ∧
        ∃ p : Pointer, r.2 = #[.addr (.val p)] ∧ NatObj N r.1 p.address.toNat x.toNat
  ovf : ∀ (c : Nat) (m : MemoryState) (x y : BitVec 64), HeapInv m → NLA m → Room LimB.lim (ovfB + c) m →
    OkOrFail (E (sym "lean_nat_overflow_mul") #[.int 64 (.val x), .int 64 (.val y)] m) fun r =>
      After (fun _ => False) c m r ∧
        ∃ p : Pointer, r.2 = #[.addr (.val p)] ∧ NatObj N r.1 p.address.toNat (x.toNat * y.toNat)
  shiftr : CFn2 N (E (sym "lean_nat_big_shiftr")) BigArg shrB (· >>> ·)
  bit : ∀ o : BitOp, CFn2 N (E (sym o.big)) BigArg bitB o.sem
  /-- The linked primitives, of any arity. -/
  calls : ∀ e ∈ natCalls, CFnN N (E (sym e.sym)) e.ar (callB e.name) e.f

/-! ## The builtins -/
/-- The specification of an emitted builtin function on numbers of any size. -/
def BuiltinRun (R : RtCtx) (T : MTy → TypeAttr) (f : Name) (ps : List RTy) (rt : RTy) (fn : MFunc) :
    Prop :=
  ∀ (call : CallOracle), RtCnt R.nat call → ∀ (k c : Nat) (m : MemoryState)
    (vs : List IVal) (args : List RuntimeValue) (w : IVal), HeapInv m → NLA m → Room LimB.lim (primB f vs + c) m →
    RvListT R m ps vs args →
    (∀ p q : Pointer, .addr (.val p) ∈ args → .addr (.val q) ∈ args → Args2 (rt = .obj) m p q) →
    primRes f vs = some w → OkOrFail (runFuncCFG T call k fn args.toArray m)
      (BuiltinPost R rt w args.toArray c m)

variable {R : RtCtx} (T : MTy → TypeAttr)

/-- The slow path with a number result. -/
theorem big_run {call : CallOracle} {fn : MFunc} {g : String} {rest : List MBlock} {bd : Nat → Nat → Nat}
    (hb : fn.blocks = PureVeir.Proof.natEntry :: natBig .ptr g :: rest) (k : Nat) {c : Nat} {m : MemoryState} (hinv : HeapInv m)
    (hnla : NLA m) {p q : Pointer} {a b : Nat} (hrm : Room LimB.lim (bd a b + c) m)
    (hp : NatObj R.nat m p.address.toNat a)
    (hq : NatObj R.nat m q.address.toNat b) (hap : Args2 True m p q) (hbig : 2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b)
    (hev : ¬ (p.address.toNat % 2 = 1 ∧ q.address.toNat % 2 = 1))
    {op : Nat → Nat → Nat} (hm : CFn2 R.nat (call (sym g)) BigArg bd op) :
    OkOrFail (runFuncCFG T call k fn #[.addr (.val p), .addr (.val q)] m)
      (BuiltinPost R .obj (.num (op a b)) #[.addr (.val p), .addr (.val q)] c m) :=
  call_run (run_big2 T call fn .ptr g rest hb 0 m p q hev) (fun x hx => by rcases hx with rfl | rfl <;> simp)
    (rvNum (hm c _ p q a b (heapInv_depth hinv _) hnla.depth_succ hrm.enter
      (hp.mono (extends_depth m _)) (hq.mono (extends_depth m _)) hap.enter hbig)) k

theorem cmp_run {g : Name} (name : String) {pred : Nat} {pr : LLVM.IntPred}
    (hpr : LLVM.IntPred.fromNat pred = some pr) (gs : String)
    (rel : Nat → Nat → Bool) (hrt : ∀ {N E}, RtCnt N E → CCmp2 N (E (sym gs)) rel)
    (hz : ∀ vs, primB g vs = 0)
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
  intro call hc k c m vs args w hinv hnla hrm hrl hna hres
  rw [hz, Nat.zero_add] at hrm
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims hg hf hres
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  · have hw' := hsem a b w ha hb hw
    refine ⟨_, runFuncCFG_of k (run_cmp T call 2 (by omega) name pred pr hpr gs m hp hq), ?_⟩
    refine imm_run hinv hrm (fun m' => ?_) fun p h => by cases h
    rw [hw']
    exact ⟨rfl, toNat_zext_ofBool _⟩
  · have hw' := hsemB a b w hw
    subst hw'
    refine call_run (run_big2 T call _ _ gs _ rfl 0 m p q hev) (A := fun _ => False) (fun _ h => h.elim) ?_ k
    obtain ⟨⟨m', rs⟩, he, h1, h2⟩ := hrt hc c (enterF m) p q a b (heapInv_depth hinv _) hnla.depth_succ hrm.enter
      (hp0.mono (extends_depth m _)) (hq0.mono (extends_depth m _)) ((hna p q (by simp) (by simp)).enter.imp False.elim) hbig
    simp only at h2; subst h2
    exact ⟨_, he, h1, _, rfl, rfl, by cases rel a b <;> rfl⟩

theorem add_run (name : String) : BuiltinRun R T ``Nat.add [.obj, .obj] .obj (addFn name) := by
  intro call hc k c m vs args w hinv hnla hrm hrl hna hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims impurePrims_add rfl hres
  have hw' := ofMono_nat hw
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hw'
  subst hw'
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr =>
    have e : primB ``Nat.add [.num a, .num b] = addB a b := by
      refine Eq.trans (primB_two rfl a b) ?_
      simp only [primNB, ite_eq_right (show ¬ (a < 2 ^ 63 ∧ b < 2 ^ 63) by omega)]
    rw [e] at hrm
    exact big_run T rfl k hinv hnla hrm hp0 hq0 (hna p q (by simp) (by simp)).tt hbig hev hc.add
  by_cases hab : a + b < 2 ^ 63
  · exact box_run hinv (hrm.sub (by omega)) (run_add T call 0 name m hp hq ha hb hab) k
  · have e : primB ``Nat.add [.num a, .num b] = 96 := by
      refine Eq.trans (primB_two rfl a b) ?_
      simp only [primNB, ite_eq_left (show a < 2 ^ 63 ∧ b < 2 ^ 63 from ⟨ha, hb⟩), ite_eq_right hab]
    rw [e] at hrm
    have hx : (BitVec.ofNat 64 (a + b)).toNat = a + b := by
      simp only [BitVec.toNat_ofNat]; omega
    have h1 := hc.word c (enterF m) (BitVec.ofNat 64 (a + b)) (heapInv_depth hinv _) hnla.depth_succ hrm.enter
    rw [hx] at h1
    exact call_run (run_add_ovf T call 0 _ m hp hq ha hb (by omega)) (fun _ h => h.elim) (rvNum h1) k

theorem sub_run (name : String) : BuiltinRun R T ``Nat.sub [.obj, .obj] .obj (subFn name) := by
  intro call hc k c m vs args w hinv hnla hrm hrl hna hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims impurePrims_sub rfl hres
  have hw' := ofMono_nat hw
  subst hw'
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr =>
    have e : primB ``Nat.sub [.num a, .num b] = subB a b := by
      refine Eq.trans (primB_two rfl a b) ?_
      simp only [primNB, ite_eq_right (show ¬ (a < 2 ^ 63 ∧ b < 2 ^ 63) by omega)]
    rw [e] at hrm
    exact big_run T rfl k hinv hnla hrm hp0 hq0 (hna p q (by simp) (by simp)).tt hbig hev hc.sub
  exact box_run hinv (hrm.sub (by omega)) (run_sub T call 0 name m hp hq ha hb) k

theorem mul_run (name : String) : BuiltinRun R T ``Nat.mul [.obj, .obj] .obj (mulFn name) := by
  intro call hc k c m vs args w hinv hnla hrm hrl hna hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims impurePrims_mul rfl hres
  have hw' := ofMono_nat hw
  subst hw'
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr =>
    have e : primB ``Nat.mul [.num a, .num b] = mulB a b := by
      refine Eq.trans (primB_two rfl a b) ?_
      simp only [primNB, ite_eq_right (show ¬ (a < 2 ^ 63 ∧ b < 2 ^ 63) by omega)]
    rw [e] at hrm
    exact big_run T rfl k hinv hnla hrm hp0 hq0 (hna p q (by simp) (by simp)).tt hbig hev hc.mul
  by_cases hs : a * b < 2 ^ 63
  · exact box_run hinv (hrm.sub (by omega)) (run_mul T call 0 name m hp hq ha hb hs) k
  · have e : primB ``Nat.mul [.num a, .num b] = ovfB := by
      refine Eq.trans (primB_two rfl a b) ?_
      simp only [primNB, ite_eq_left (show a < 2 ^ 63 ∧ b < 2 ^ 63 from ⟨ha, hb⟩), ite_eq_right hs]
    rw [e] at hrm
    have hx : ∀ n, n < 2 ^ 63 → (BitVec.ofNat 64 n).toNat = n := fun n hn => by
      simp only [BitVec.toNat_ofNat]; omega
    have h1 := hc.ovf c (enterF m) (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) (heapInv_depth hinv _) hnla.depth_succ
      hrm.enter
    rw [hx a ha, hx b hb] at h1
    exact call_run (run_mul_ovf T call 0 _ m hp hq ha hb hs) (fun _ h => h.elim) (rvNum h1) k

theorem divmod_run (name : String) (g : Name) (isDiv : Bool)
    (hg : impurePrims false g = (Mono.monoNatPrims false g).map ofMono)
    (hf : natPrims false g = some (nat2 fun a b => .nat (if isDiv then a / b else a % b)))
    (hB : ∀ a b, 2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b → primB g [.num a, .num b] = dmB isDiv a b) :
    BuiltinRun R T g [.obj, .obj] .obj
      (divFn name (if isDiv then "udiv" else "urem") (if isDiv then "c11" else "v9")
        (if isDiv then "lean_nat_big_div" else "lean_nat_big_mod")) := by
  intro call hc k c m vs args w hinv hnla hrm hrl hna hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims hg hf hres
  have hw' := ofMono_nat hw
  subst hw'
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr =>
    rw [hB a b hbig] at hrm
    cases isDiv with
    | true => exact big_run T rfl k hinv hnla hrm hp0 hq0 (hna p q (by simp) (by simp)).tt hbig hev hc.div
    | false => exact big_run T rfl k hinv hnla hrm hp0 hq0 (hna p q (by simp) (by simp)).tt hbig hev hc.mod
  exact box_run hinv (hrm.sub (by omega)) (run_div T call 0 name isDiv m hp hq ha hb) k

theorem shr_run (name : String) : BuiltinRun R T ``Nat.shiftRight [.obj, .obj] .obj (shrFn name) := by
  intro call hc k c m vs args w hinv hnla hrm hrl hna hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims impurePrims_shiftRight rfl hres
  have hw' := ofMono_nat hw
  subst hw'
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr =>
    have e : primB ``Nat.shiftRight [.num a, .num b] = shrB a b := by
      refine Eq.trans (primB_two rfl a b) ?_
      simp only [primNB, ite_eq_right (show ¬ (a < 2 ^ 63 ∧ b < 2 ^ 63) by omega)]
    rw [e] at hrm
    exact big_run T rfl k hinv hnla hrm hp0 hq0 (hna p q (by simp) (by simp)).tt hbig hev hc.shiftr
  exact box_run hinv (hrm.sub (by omega)) (run_shr T call 0 name m hp hq ha hb) k

/-- The builtins of the table `BitOp`. -/
theorem bit_run (o : BitOp) (name : String) :
    BuiltinRun R T o.prim [.obj, .obj] .obj (bitFn name o.word o.big) := by
  intro call hc k c m vs args w hinv hnla hrm hrl hna hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims o.prim_impure o.prim_nat hres
  have hw' := ofMono_nat hw
  subst hw'
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr =>
    have e : primB o.prim [.num a, .num b] = bitB a b := by
      cases o <;>
        (refine Eq.trans (primB_two rfl a b) ?_
         simp only [BitOp.prim, primNB, ite_eq_right (show ¬ (a < 2 ^ 63 ∧ b < 2 ^ 63) by omega)])
    rw [e] at hrm
    exact big_run T rfl k hinv hnla hrm hp0 hq0 (hna p q (by simp) (by simp)).tt hbig hev (hc.bit o)
  obtain ⟨p', he, hp'⟩ := run_bit T call 0 name _ o.hop m hp hq ha hb (o.sem_lt ha hb)
  exact box_run hinv (hrm.sub (by omega)) ⟨_, he, _, rfl, rfl, p', rfl, hp'⟩ k

/-- **A linked primitive of `natCalls`, of any arity**: one call of its symbol. -/
theorem linked_run {e : NatCall} (he : e ∈ natCalls) : BuiltinRun R T e.name (linkedPs e) .obj (linkedFn e) := by
  intro call hc k c m vs args w hinv hnla hrm hrl hna hres
  obtain ⟨ns, hl0, rfl, rfl⟩ := primRes_call he hres
  obtain ⟨xs, rfl, rfl, hx⟩ := rvList_link hrl
  rw [primB_call he] at hrm
  have hl : xs.length = e.ar := by simpa using hl0
  have hm : ∀ x ∈ xs, RuntimeValue.addr (.val x.1) ∈ linkArgs xs := fun x h =>
    mem_linkArgs.mpr (List.mem_map_of_mem h)
  exact call_run (run_linked T call 0 e m xs hl) (fun p hp => by simpa using mem_linkArgs.mpr hp)
    (rvNum (hc.calls e he c _ xs (heapInv_depth hinv _) hnla.depth_succ hrm.enter hl
      (fun x h => (hx x h).mono (extends_depth m _)) fun x h y h' => (hna _ _ (hm x h) (hm y h')).tt.enter)) k

/-- `Nat.shiftLeft`. The bound of the bytes is that of `lean_nat_shiftl`; the short way allocates nothing. -/
theorem shl_run (name : String) : BuiltinRun R T ``Nat.shiftLeft [.obj, .obj] .obj (shlFn name) := by
  intro call hc k c m vs args w hinv hnla hrm hrl hna hres
  obtain ⟨x, y, rfl, rfl⟩ := primRes_shiftLeft hres
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases run_shl T call 4 name m p q with ⟨h, -⟩ | h | ⟨a, b, p', hp, hq, -, -, hp', h⟩
  · omega
  · have e : primB ``Nat.shiftLeft [.num x, .num y] = shiftB x y := rfl
    rw [e] at hrm
    exact call_run (h.trans (run_call T call 0 name _ m p q)) (A := fun z => z ∈ [p, q]) (fun z hz => by simpa using hz)
      (rvNum (hc.calls natCalls[1] (List.getElem_mem _) c _ [(p, x), (q, y)] (heapInv_depth hinv _) hnla.depth_succ
        hrm.enter rfl
        (fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact hp0.mono (extends_depth m _)
          · exact hq0.mono (extends_depth m _))
        (fun z hz z' hz' => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hz'
          exact (hna z.1 z'.1 (by rcases hz with rfl | rfl <;> simp) (by rcases hz' with rfl | rfl <;> simp)).tt.enter))) k
  · obtain rfl := natObj_box_eq hp0 hp
    obtain rfl := natObj_box_eq hq0 hq
    exact box_run hinv (hrm.sub (by omega)) ⟨_, h, _, rfl, rfl, p', rfl, hp'⟩ k

/-- The emitted function of a linked primitive. -/
theorem linkCode_run : ∀ e ∈ natCalls, BuiltinRun R T e.name (linkedPs e) .obj (linkCode e) :=
  linkCode_cases (P := fun e fn => BuiltinRun R T e.name (linkedPs e) .obj fn) (fun _ he => linked_run T he) (shl_run T _)

omit [NumM] [LimB] in
theorem primB_zero {f : Name} (hf : natCall? f = none) (h : ∀ a b, primNB f a b = 0) (vs : List IVal) :
    primB f vs = 0 := by
  simp only [primB, hf]; split
  · exact h _ _
  · rfl

/-- **An operation on words returns**, and needs no byte. -/
theorem word_ret {f : Name} {fn : MFunc} {ps : List RTy} {rt : RTy} (h : PureVeir.Proof.Word.WordCert f fn ps rt) :
    BuiltinRun R T f ps rt fn := by
  intro call _ k c m vs args w hinv _ hrm hrl _ hres
  obtain ⟨-, ⟨m', rs⟩, hr, h1, rv, h2, h3⟩ := PureVeir.Proof.Word.word_run h hrl hres T call m
  simp only at h1 h2
  subst h1 h2
  exact ⟨_, runFuncCFG_of k hr, imm_run hinv (hrm.sub (by omega)) (h3.rv R).1 (h3.rv R).2⟩

/-- **The emitted function of each builtin of `natPrimsC` returns** at its signature. -/
theorem builtinRun {f : Name} (hf : f ∈ natPrimsC) {ps : List RTy} {rt : RTy}
    (hs : builtinSig f = some (ps, rt)) :
    ∃ fn, primLit f = some fn ∧ BuiltinRun R T f ps rt fn := by
  -- one goal per inline entry; the linked primitives have one proof
  refine natPrimsC_cases (P := fun f => builtinSig f = some (ps, rt) →
    ∃ fn, primLit f = some fn ∧ BuiltinRun R T f ps rt fn) ?_ (fun e he hs => by
      rw [builtinSig_call e he] at hs; cases hs
      exact ⟨_, primLit_call e he, linkCode_run T e he⟩) (fun h hs => by
      obtain ⟨rfl, rfl⟩ := h.unique hs
      exact ⟨_, h.lit, word_ret T h⟩) hf hs
  simp only [natPrimsI, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;>
    (intro hs; simp only [builtinSig, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs)
  · exact ⟨_, rfl, cmp_run T _ (pr := .eq) rfl _ (fun a b => decide (a = b))
      (fun h => h.eq) (primB_zero rfl fun _ _ => rfl) impurePrims_decEq rfl (fun a b w ha hb h => by
        rw [eval_eq_ofNat ha hb]
        by_cases hab : a = b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h])
      fun a b w h => by
        by_cases hab : a = b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, cmp_run T _ (pr := .eq) rfl _ (fun a b => decide (a = b))
      (fun h => h.eq) (primB_zero rfl fun _ _ => rfl) impurePrims_beq rfl (fun a b w ha hb h => by
        rw [eval_eq_ofNat ha hb]
        by_cases hab : a = b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h])
      fun a b w h => by
        by_cases hab : a = b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, cmp_run T _ (pr := .ult) rfl _ (fun a b => decide (a < b))
      (fun h => h.lt) (primB_zero rfl fun _ _ => rfl) impurePrims_decLt rfl (fun a b w ha hb h => by
        rw [eval_ult_ofNat ha hb]
        by_cases hab : a < b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h])
      fun a b w h => by
        by_cases hab : a < b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, cmp_run T _ (pr := .ult) rfl _ (fun a b => decide (a < b))
      (fun h => h.lt) (primB_zero rfl fun _ _ => rfl) impurePrims_blt rfl (fun a b w ha hb h => by
        rw [eval_ult_ofNat ha hb]
        by_cases hab : a < b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h])
      fun a b w h => by
        by_cases hab : a < b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, cmp_run T _ (pr := .ule) rfl _ (fun a b => decide (a ≤ b))
      (fun h => h.le) (primB_zero rfl fun _ _ => rfl) impurePrims_decLe rfl (fun a b w ha hb h => by
        rw [eval_ule_ofNat ha hb]
        by_cases hab : a ≤ b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h])
      fun a b w h => by
        by_cases hab : a ≤ b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, cmp_run T _ (pr := .ule) rfl _ (fun a b => decide (a ≤ b))
      (fun h => h.le) (primB_zero rfl fun _ _ => rfl) impurePrims_ble rfl (fun a b w ha hb h => by
        rw [eval_ule_ofNat ha hb]
        by_cases hab : a ≤ b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h])
      fun a b w h => by
        by_cases hab : a ≤ b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, add_run T _⟩
  · exact ⟨_, rfl, sub_run T _⟩
  · exact ⟨_, rfl, mul_run T _⟩
  · exact ⟨_, rfl, divmod_run T _ ``Nat.div true impurePrims_div rfl fun a b h => by
      refine Eq.trans (primB_two rfl a b) ?_
      simp only [primNB, ite_eq_right (show ¬ (a < 2 ^ 63 ∧ b < 2 ^ 63) by omega)]⟩
  · exact ⟨_, rfl, divmod_run T _ ``Nat.mod false impurePrims_mod rfl fun a b h => by
      refine Eq.trans (primB_two rfl a b) ?_
      simp only [primNB, ite_eq_right (show ¬ (a < 2 ^ 63 ∧ b < 2 ^ 63) by omega)]⟩
  · exact ⟨_, rfl, shr_run T _⟩
  · exact ⟨_, rfl, bit_run T .land _⟩
  · exact ⟨_, rfl, bit_run T .lor _⟩
  · exact ⟨_, rfl, bit_run T .xor _⟩

/-! ## The specification for the simulation -/

/-- **A builtin whose emitted function the oracle runs meets `PrimSpecC`.** -/
theorem primSpecC_of [LiveB] {R : RtCtx} (hR : R.nat = cntRep) {T : MTy → TypeAttr} (hT : TOK T) {call : CallOracle}
    (hC : RtCnt cntRep call) {Pg : IProg} {f : Name}
    (hf : f ∈ natPrimsC) (hp : Pg.prim? f = impurePrims false f) {ps : List RTy} {rt : RTy}
    (hfn : ∀ fn, primLit f = some fn →
      Passes T (ps.map RTy.mty) rt.mty (runFuncCFG T call 0 fn) (call (sym (mangle (nameStr f)))))
    (hs : PrimSig Pg f ps rt) : PrimSpecC R Pg call f ps rt := by
  intro U G Tk D m m₀ vs args w c hv hinv hch hcl hbd hrm har hrl href hcall
  obtain ⟨k, hcall⟩ := hcall
  have hres := callDecl_prim hs.1 hp hcall
  obtain ⟨fn, hl, hspec⟩ := builtinRun (R := R) T hf hs.2.2
  have hty := PureVeir.Proof.Word.argsTy_of_rv (primRes_all_num hf hres) hrl
  obtain ⟨ns, rfl⟩ := primRes_shape hf hres
  obtain ⟨hnum', hmv⟩ := rvList_nums hrl
  rw [hR] at hnum' hmv
  have hG : ∀ x : Nat, (x % 2 = 1 ∨ x ∈ Tk ++ G.flatMap CEnt.ws) → x % 2 = 1 ∨ x ∈ G.map CEnt.a :=
    fun x hx => hx.elim .inl (hcl x)
  have hrl' := hmv m fun p a hp h => hch.natObj hv (hG _ (href p hp)) h
  have hrun := hspec call (hR ▸ hC) 0 c m _ _ w (hv.heapInv hinv) har.nla hrm hrl' (fun x y hx hy => by
    obtain ⟨a, ha⟩ := hnum' x hx
    obtain ⟨b, hb⟩ := hnum' y hy
    exact ⟨hch.numArg hcl hv hbd (href x hx) ha, hch.numArg hcl hv hbd (href y hy) hb,
      hch.numSep hcl hv (href x hx) (href y hy) ha hb⟩) hres
  have hconf : ∀ r, BuiltinPost R rt w args.toArray c m r → Res1 T rt.mty r.2 := by
    rintro r ⟨m', -, -, rv, h1, h2⟩
    refine ⟨rv, h1, ?_⟩
    obtain ⟨n, rfl⟩ := primRes_num hf hres
    cases rt with
    | obj => match rv, h2 with
      | .addr p, _ => exact tokP hT _
    | u wd => match rv, h2 with
      | .int bw (.val x), h2 => obtain ⟨rfl, -⟩ := h2; exact tokI hT _ _
  refine (hfn fn hl args.toArray m _ (confL_args hT _ args hty) hconf hrun).mono ?_
  rintro r ⟨m', hr1, ⟨hcm, hrm', hnf⟩, rv, hr2, hrv⟩
  have hroom : Room LimB.lim c r.1 := by rw [hr1]; exact hrm'.popFrame _
  have harena : Arena LimB.base r.1 := by rw [hr1]; exact har.call hnf
  have hchE : CHeap U (enterF m) G Tk := hch.frame (F := []) (DFrame.depth [] m _).base (by simp) (by simp)
  have hvE : CountViewD (U.map CEnt.a) D m₀ (enterF m) := hv.depth _
  have hpop : ∀ {U' G' : List CEnt} {T' : List Nat}, CHeap U' m' G' T' → CHeap U' r.1 G' T' := fun h => by
    rw [hr1]; exact h.frame (F := []) (DFrame.popFrame [] m' _).base (by simp) (by simp)
  obtain ⟨n, rfl⟩ := primRes_num hf hres
  cases rt with
  | obj =>
    match rv, hrv with
    | .addr (.val x), hrv =>
      have hrv' : NatObj cntRep m' x.address.toNat n := by
        rw [← hR]; simpa only [Rv, RObj] using hrv
      obtain ⟨U', D', m₀', G', hv', hinv₀', hext, hch', hcl', htot, hGG, hn'⟩ :=
        hchE.rtResult hcl hvE hinv (hbd rfl) hcm hr2 hrv' fun y hy => by
          have hy' : .addr (.val y) ∈ args := by simpa using hy
          exact ⟨href y hy', hnum' y hy'⟩
      refine ⟨U', D', m₀'.popFrame m.depth, G', _, hr2, by rw [hr1]; exact hv'.popFrame _,
        heapInv_popFrame hinv₀' _, hext.trans (extends_popFrame _ _), ?_, hGG,
        ⟨x.address.toNat, x.address.toNat_lt, by simp, hpop hch', hcl', htot⟩, hroom, harena⟩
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
          ⟨hpop (hchE.quiet hq), hcl, rfl⟩, hroom, harena⟩
      · rw [hr2] at hy; simp at hy
      · rw [hr2] at hy; simp at hy

end Mode

