module

public import PureVeir.Proof.RcRet.PrimArith
public import PureVeir.Proof.RcRet.PrimMul
public import PureVeir.Proof.RcRet.PrimDiv
public import PureVeir.Proof.RcRet.Prim
public import PureVeir.Proof.RcRet.Link
public import PureVeir.Proof.RcFree.PrimKnot
public import PureVeir.Proof.RcNumRt.Contract
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all PureVeir.Compiler.Mlir
import all Lean.Compiler.LCNF.Basic

/-!
# The emitted builtins return

The contract `RtCnt` of `RcFree/PrimRun.lean` for runs that return: a call of an entry point returns when the memory has
the bytes of `Bound.lean`, it leaves the credit `c`, and the new objects belong to no frame (`NoFrame`).
`builtinRun`: every builtin of `natPrimsC` returns within `primB`. `primSpecC_of`: so it meets `PrimSpecC`.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open PureVeir.Proof.RcBig (Grow enterF)
open PureVeir.Proof.RcBig.RcMain (rvList_nums)
open PureVeir.Proof.RcMain.Free
open PureVeir.Proof.RcLink (TOK ConfL)
open PureVeir.Proof.RcMain
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The depth and the old objects stay, and the new objects belong to no frame. -/
structure NoFrame (m m' : MemoryState) : Prop where
  depth : m'.depth = m.depth
  objs : ∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o → m'.objects[i]? = some o
  new : ∀ (i : Nat) (o : MemoryObject), m'.objects[i]? = some o → m.objects.size ≤ i → o.frame = none

theorem NoFrame.congr {m m' : MemoryState} (hd : m'.depth = m.depth) (ho : m'.objects = m.objects) : NoFrame m m' :=
  ⟨hd, fun _ _ h => ho ▸ h, fun i o h h' => by
    have := (Array.getElem?_eq_some_iff.mp h).1; rw [ho] at this; omega⟩

theorem NoFrame.of_own {m m' : MemoryState} {L : List Nat} (h : Mpn.Cnt.Own m m' L) : NoFrame m m' :=
  ⟨h.depth, h.grow.objs, fun i o h1 h2 => (h.new i o h1 h2).1⟩

/-- The arena after a call: the callee ran at one depth more, and its frame is popped. -/
theorem Arena.call {d : Nat} {m m' : MemoryState} (h : Arena d m) (hn : NoFrame (enterF m) m') :
    Arena d (m'.popFrame m.depth) := by
  refine ⟨h.depth, fun i o' ho' k hk hlt => ?_⟩
  simp only [MemoryState.popFrame, Array.getElem?_map, Option.map_eq_some_iff] at ho'
  obtain ⟨o, ho, rfl⟩ := ho'
  have hfr : o.frame = some k := by revert hk; split <;> exact id
  have hd : o.live = false := by
    by_cases hi : i < m.objects.size
    · have h1 := hn.objs i _ (Array.getElem?_eq_getElem hi)
      rw [ho] at h1; cases h1
      exact h.dead i _ (Array.getElem?_eq_getElem hi) k hfr hlt
    · rw [hn.new i o ho (by simpa [enterF] using hi)] at hfr; cases hfr
  split
  · rfl
  · exact hd

section Mode
variable [NumM] [LimB]

/-! ## The contract -/

/-- The memory after a call: the contract, the credit left, no new frame. -/
structure After (A : Pointer → Prop) (c : Nat) (m : MemoryState) (r : MemoryState × Array RuntimeValue) : Prop where
  cnt : CntMem A m r
  room : Room LimB.lim c r.1
  frames : NoFrame m r.1

/-- A binary entry point with a number result, for operands with `P`, within `bd` bytes. -/
def CFn2 (N : NatRep) (f : RcMain.Free.Entry) (P : Nat → Nat → Prop) (bd op : Nat → Nat → Nat) : Prop :=
  ∀ (c : Nat) (m : MemoryState) (p q : Pointer) (a b : Nat), HeapInv m → NLA m → Room LimB.lim (bd a b + c) m →
    NatObj N m p.address.toNat a → NatObj N m q.address.toNat b → NumArg True m p → P a b →
    OkOrFail (f #[.addr (.val p), .addr (.val q)] m) fun r =>
      After (fun x => x = p ∨ x = q) c m r ∧
        ∃ x : Pointer, r.2 = #[.addr (.val x)] ∧ NatObj N r.1 x.address.toNat (op a b)

/-- **A linked primitive of any arity**, for numbers of any size: as `RcMain.Free.CFnN`, it returns within `bd` bytes.
    As in `CFn2`, only the first argument needs room in its count. -/
def CFnN (N : NatRep) (f : RcMain.Free.Entry) (ar : Nat) (bd op : List Nat → Nat) : Prop :=
  ∀ (c : Nat) (m : MemoryState) (xs : List (Pointer × Nat)), HeapInv m → NLA m →
    Room LimB.lim (bd (xs.map (·.2)) + c) m → xs.length = ar →
    (∀ x ∈ xs, NatObj N m x.1.address.toNat x.2) → (∀ x ∈ xs.head?, NumArg True m x.1) →
    OkOrFail (f (linkArgs xs).toArray m) fun r => After (fun p => p ∈ xs.map (·.1)) c m r ∧
      ∃ x : Pointer, r.2 = #[.addr (.val x)] ∧ NatObj N r.1 x.address.toNat (op (xs.map (·.2)))

/-- A comparison. -/
def CCmp2 (N : NatRep) (f : RcMain.Free.Entry) (rel : Nat → Nat → Bool) : Prop :=
  ∀ (c : Nat) (m : MemoryState) (p q : Pointer) (a b : Nat), HeapInv m → NLA m → Room LimB.lim c m →
    NatObj N m p.address.toNat a → NatObj N m q.address.toNat b → (2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b) →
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
  word : ∀ (c : Nat) (m : MemoryState) (x : BitVec 64), HeapInv m → NLA m → Room LimB.lim (64 + c) m →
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

/-- The result `r` of a builtin called in `m` on `args`. -/
def BuiltinPost (R : RtCtx) (rt : RTy) (w : IVal) (args : Array RuntimeValue) (c : Nat) (m : MemoryState)
    (r : MemoryState × Array RuntimeValue) : Prop :=
  ∃ m', r.1 = m'.popFrame m.depth ∧ After (fun p => RuntimeValue.addr (.val p) ∈ args) c (enterF m) (m', r.2) ∧
    ∃ rv, r.2 = #[rv] ∧ Rv R m' rt w rv

/-- The specification of an emitted builtin function on numbers of any size. -/
def BuiltinRun (R : RtCtx) (T : MTy → TypeAttr) (f : Name) (ps : List RTy) (rt : RTy) (fn : MFunc) :
    Prop :=
  ∀ (call : CallOracle), RtCnt R.nat call → ∀ (k c : Nat) (m : MemoryState)
    (vs : List IVal) (args : List RuntimeValue) (w : IVal), HeapInv m → NLA m → Room LimB.lim (primB f vs + c) m →
    RvListT R m ps vs args →
    (∀ p : Pointer, .addr (.val p) ∈ args → rt = .obj → NumArg True m p) →
    primRes f vs = some w → OkOrFail (runFuncCFG T call k fn args.toArray m)
      (BuiltinPost R rt w args.toArray c m)

section
variable {R : RtCtx} {T : MTy → TypeAttr} {call : CallOracle} {rt : RTy} {w : IVal} {args : Array RuntimeValue}
  {m : MemoryState} {c : Nat}

omit [LimB] in
theorem after_mono [LimB] {A A' : Pointer → Prop} {r : MemoryState × Array RuntimeValue} (h : After A c m r)
    (hA : ∀ p, A p → A' p) : After A' c m r := ⟨h.cnt.mono hA, h.room, h.frames⟩

/-- A builtin that returns the result of a runtime call. -/
theorem call_run {fn : MFunc} {F : Nat} {s : String} {a : Array RuntimeValue} {A : Pointer → Prop}
    (hr : PureVeir.Proof.runFuncCFG T call F fn args m =
      ((call (sym s) a { m with depth := m.depth + 1 }) >>= fun r => match r.2.toList with
        | [rv] => .ok (r.1.popFrame m.depth, #[rv])
        | _ => .fail none))
    (ha : ∀ p : Pointer, A p → .addr (.val p) ∈ args)
    (hc : OkOrFail (call (sym s) a (enterF m)) fun r => After A c (enterF m) r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt w rv) (k : Nat) :
    OkOrFail (runFuncCFG T call k fn args m) (BuiltinPost R rt w args c m) := by
  obtain ⟨⟨m', rs⟩, he, hi, rv, hrs, hq⟩ := hc
  simp only at hrs; subst hrs
  exact ⟨(m'.popFrame m.depth, #[rv]), runFuncCFG_of k (by rw [hr, he]; rfl), m', rfl, after_mono hi ha, rv, rfl, hq⟩

/-- A builtin that changes no memory and returns a value related to `w` in every memory. -/
theorem imm_run (hinv : HeapInv m) (hrm : Room LimB.lim c m) {rv : RuntimeValue} (hrv : ∀ m', Rv R m' rt w rv)
    (hp : ∀ p : Pointer, rv = .addr (.val p) → p.address.toNat % 2 = 1) :
    BuiltinPost R rt w args c m (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth, #[rv]) :=
  ⟨enterF m, rfl, ⟨⟨heapInv_depth hinv _, .inl ⟨Quiet.refl _, fun p h => hp p (by simpa using h)⟩⟩,
    hrm.enter, .congr rfl rfl⟩, rv, rfl, hrv _⟩

theorem box_run {fn : MFunc} {F n : Nat} (hinv : HeapInv m) (hrm : Room LimB.lim c m)
    (h : ∃ e, PureVeir.Proof.runFuncCFG T call F fn args m = e ∧
      OkOrFail e fun r => r.1 = ({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth ∧
        ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧ p'.address.toNat = 2 * n + 1) (k : Nat) :
    OkOrFail (runFuncCFG T call k fn args m) (BuiltinPost R .obj (.num n) args c m) := by
  obtain ⟨e, he, ⟨m', rs⟩, hr, hm, p', hrs, hp⟩ := h
  simp only at hm hrs; subst hm hrs
  have h64 := p'.address.toNat_lt
  refine ⟨_, runFuncCFG_of k (he.trans hr), imm_run hinv hrm (fun m' => ?_) fun q h => by cases h; omega⟩
  simp only [Rv, RObj, NatObj, boxWord]
  exact .inl ⟨by omega, hp⟩

omit [NumM] [LimB] in
theorem rvNum {n : Nat} {x : Interp (MemoryState × Array RuntimeValue)}
    {Q : MemoryState × Array RuntimeValue → Prop}
    (h : OkOrFail x fun r => Q r ∧ ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧
      NatObj R.nat r.1 p'.address.toNat n) :
    OkOrFail x fun r => Q r ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 .obj (.num n) rv :=
  h.mono fun _ ⟨ha, _, hp, hn⟩ => ⟨ha, _, hp, by simp only [Rv, RObj]; exact hn⟩

end

variable {R : RtCtx} (T : MTy → TypeAttr)

/-- The slow path with a number result. -/
theorem big_run {call : CallOracle} {fn : MFunc} {g : String} {rest : List MBlock} {bd : Nat → Nat → Nat}
    (hb : fn.blocks = PureVeir.Proof.natEntry :: natBig .ptr g :: rest) (k : Nat) {c : Nat} {m : MemoryState} (hinv : HeapInv m)
    (hnla : NLA m) {p q : Pointer} {a b : Nat} (hrm : Room LimB.lim (bd a b + c) m)
    (hp : NatObj R.nat m p.address.toNat a)
    (hq : NatObj R.nat m q.address.toNat b) (hap : NumArg True m p) (hbig : 2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b)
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
      (hp0.mono (extends_depth m _)) (hq0.mono (extends_depth m _)) hbig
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
      simp only [primNB,ite_eq_right (show ¬ (a < 2 ^ 63 ∧ b < 2 ^ 63) by omega)]
    rw [e] at hrm
    exact big_run T rfl k hinv hnla hrm hp0 hq0 (hna p (by simp) rfl) hbig hev hc.add
  by_cases hab : a + b < 2 ^ 63
  · exact box_run hinv (hrm.sub (by omega)) (run_add T call 0 name m hp hq ha hb hab) k
  · have e : primB ``Nat.add [.num a, .num b] = 64 := by
      refine Eq.trans (primB_two rfl a b) ?_
      simp only [primNB,ite_eq_left (show a < 2 ^ 63 ∧ b < 2 ^ 63 from ⟨ha, hb⟩), ite_eq_right hab]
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
      simp only [primNB,ite_eq_right (show ¬ (a < 2 ^ 63 ∧ b < 2 ^ 63) by omega)]
    rw [e] at hrm
    exact big_run T rfl k hinv hnla hrm hp0 hq0 (hna p (by simp) rfl) hbig hev hc.sub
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
      simp only [primNB,ite_eq_right (show ¬ (a < 2 ^ 63 ∧ b < 2 ^ 63) by omega)]
    rw [e] at hrm
    exact big_run T rfl k hinv hnla hrm hp0 hq0 (hna p (by simp) rfl) hbig hev hc.mul
  by_cases hs : a * b < 2 ^ 63
  · exact box_run hinv (hrm.sub (by omega)) (run_mul T call 0 name m hp hq ha hb hs) k
  · have e : primB ``Nat.mul [.num a, .num b] = ovfB := by
      refine Eq.trans (primB_two rfl a b) ?_
      simp only [primNB,ite_eq_left (show a < 2 ^ 63 ∧ b < 2 ^ 63 from ⟨ha, hb⟩), ite_eq_right hs]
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
    | true => exact big_run T rfl k hinv hnla hrm hp0 hq0 (hna p (by simp) rfl) hbig hev hc.div
    | false => exact big_run T rfl k hinv hnla hrm hp0 hq0 (hna p (by simp) rfl) hbig hev hc.mod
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
      simp only [primNB,ite_eq_right (show ¬ (a < 2 ^ 63 ∧ b < 2 ^ 63) by omega)]
    rw [e] at hrm
    exact big_run T rfl k hinv hnla hrm hp0 hq0 (hna p (by simp) rfl) hbig hev hc.shiftr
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
    exact big_run T rfl k hinv hnla hrm hp0 hq0 (hna p (by simp) rfl) hbig hev (hc.bit o)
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
      (fun x h => (hx x h).mono (extends_depth m _)) fun x h =>
        (hna _ (hm x (List.mem_of_mem_head? h)) rfl).enter)) k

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
        (fun z hz => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
          subst hz
          exact (hna p (by simp) rfl).enter))) k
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
      simp only [primNB,ite_eq_right (show ¬ (a < 2 ^ 63 ∧ b < 2 ^ 63) by omega)]⟩
  · exact ⟨_, rfl, divmod_run T _ ``Nat.mod false impurePrims_mod rfl fun a b h => by
      refine Eq.trans (primB_two rfl a b) ?_
      simp only [primNB,ite_eq_right (show ¬ (a < 2 ^ 63 ∧ b < 2 ^ 63) by omega)]⟩
  · exact ⟨_, rfl, shr_run T _⟩
  · exact ⟨_, rfl, bit_run T .land _⟩
  · exact ⟨_, rfl, bit_run T .lor _⟩
  · exact ⟨_, rfl, bit_run T .xor _⟩
/-! ## The specification for the simulation -/

omit [NumM] [LimB] in
/-- Words and pointers conform to the types of the parameters. -/
theorem confL_args {T : MTy → TypeAttr} (hT : TOK T) : ∀ (ts : List MTy) (args : List RuntimeValue),
    PureVeir.Proof.Word.ArgsTy ts args → ConfL T ts args
  | [], [], _ => trivial
  | t :: ts, v :: args, h => by
    refine ⟨?_, confL_args hT ts args h.2⟩
    cases t with
    | i w => obtain ⟨x, rfl⟩ := h.1; exact tokI hT _ _
    | ptr => obtain ⟨p, rfl⟩ := h.1; exact tokP hT _
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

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
  have hrun := hspec call (hR ▸ hC) 0 c m _ _ w (hv.heapInv hinv) har.nla hrm hrl' (fun x hx hrt => by
    obtain ⟨a, ha⟩ := hnum' x hx
    exact (hch.numArg hcl hv hbd (href x hx) ha).imp fun _ => hrt) hres
  have hconf : ∀ r, BuiltinPost R rt w args.toArray c m r →
      Res1 T rt.mty r.2 := by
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

/-! ## The runtime of the module meets the contract -/

variable [LimB]

section
open PureVeir.Proof.Mpn (argPtr argWord)
open PureVeir.Proof.Mpn.Cnt (cntStart)

attribute [local instance] cntStart cntMode

theorem retN_after {c n : Nat} {m : MemoryState} {A : Pointer → Prop} {r : MemoryState × Array RuntimeValue}
    (h : RetN LimB.lim c m n r) :
    After A c m r ∧ ∃ x : Pointer, r.2 = #[.addr (.val x)] ∧ NatObj cntRep r.1 x.address.toNat n := by
  obtain ⟨h1, h2⟩ := h.base.1.cnt (A := A)
  obtain ⟨L, p, -, -, ho, -⟩ := h
  exact ⟨⟨h1, ho.room, .of_own ho.base⟩, h2⟩

theorem cfn2_of {f : RcMain.Free.Entry} {P P' : Nat → Nat → Prop} {bd op : Nat → Nat → Nat} (h : FnC2 LimB.lim f P bd op)
    (hP : ∀ a b, P' a b → P a b) : CFn2 cntRep f P' bd op := by
  intro c m p q a b hinv hnla hrm ha hb _ hab
  rw [Mpn.Cnt.ptr_two]
  exact (h c m _ _ a b hinv hnla hrm p.address.toNat_lt q.address.toNat_lt ha hb (hP _ _ hab)).mono fun _ => retN_after

theorem hasRoom_of_arg {m : MemoryState} {a : Pointer} (h : NumArg True m a) : HasRoom m a.address.toNat := by
  intro h0
  obtain ⟨e, n, c, h1, h2, h3, h4, h5⟩ := h.resolve_left (by omega)
  have h3 : c = n := h3
  subst h3
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  exact ⟨k, h1 ▸ h2.count, h5 trivial⟩

theorem cfn2_of_arg {f : RcMain.Free.Entry} {P : Nat → Nat → Prop} {bd op : Nat → Nat → Nat} (h : FnA2 LimB.lim f bd op) :
    CFn2 cntRep f P bd op := by
  intro c m p q a b hinv hnla hrm ha hb hp _
  rw [Mpn.Cnt.ptr_two]
  refine (h c m _ _ a b hinv hnla hrm p.address.toNat_lt q.address.toNat_lt ha hb
    (hasRoom_of_arg hp)).mono fun r e => ?_
  rcases e with e | ⟨e, hr⟩
  · exact retN_after e
  · obtain ⟨h1, h2⟩ := Mpn.Cnt.RetA.cnt (A := fun x => x = p ∨ x = q) hinv (.inl rfl) hp (.inr e)
    exact ⟨⟨h1, hr, .congr e.2.2.2.1.depth e.2.2.2.1.objects⟩, h2⟩

theorem ccmp2_of {f : RcMain.Free.Entry} {rel : Nat → Nat → Bool} (h : NatCmp2N cntRep f rel) : CCmp2 cntRep f rel := by
  intro c m p q a b hinv hnla hrm ha hb hP
  refine (h m p q a b hinv hnla ha hb hP).mono ?_
  rintro ⟨m', rs⟩ ⟨h1, h2⟩
  simp only at h1 h2
  subst h1 h2
  exact ⟨⟨⟨hinv, .inl ⟨Quiet.refl _, fun p hp => by simp at hp⟩⟩, hrm, .congr rfl rfl⟩, rfl⟩

/-- `CFnN` at arity two. -/
theorem cfnN_two {f : RcMain.Free.Entry} {bd op : List Nat → Nat}
    (h : FnC2 LimB.lim f (fun _ _ => True) (fun a b => bd [a, b]) fun a b => op [a, b]) : CFnN cntRep f 2 bd op := by
  intro c m xs hinv hnla hrm hl hx hn
  match xs, hl with
  | [(p, a), (q, b)], _ =>
    exact (cfn2_of h (P' := fun _ _ => True) (fun _ _ h => h) c m p q a b hinv hnla hrm (hx (p, a) (by simp))
      (hx (q, b) (by simp)) (hn (p, a) (by simp)) trivial).mono fun r ⟨h1, h2⟩ =>
        ⟨after_mono h1 fun x hx => by simpa using hx, h2⟩

/-- A function that stops meets the contract at every arity: no memory has its bytes. -/
theorem cfnN_stop {f : RcMain.Free.Entry} {ar : Nat} {bd op : List Nat → Nat} (h : ∀ ns, 2 ^ 64 ≤ bd ns) :
    CFnN cntRep f ar bd op := fun _ _ xs _ _ hrm _ _ _ =>
  (hrm.absurd (Nat.le_trans (h (xs.map (·.2))) (Nat.le_add_right _ _))).elim

/-- `CFnN` at arity one, for a function whose result is a box. -/
theorem cfnN_box {f : RcMain.Free.Entry} {bd op : List Nat → Nat}
    (h : BoxC1 LimB.lim f (fun a => bd [a]) fun a => op [a]) : CFnN cntRep f 1 bd op := by
  intro c m xs hinv hnla hrm hl hx _
  match xs, hl with
  | [(p, a)], _ =>
  have ha := hx (p, a) (by simp)
  simp only [List.map_cons, List.map_nil] at hrm ha
  show OkOrFail (f #[.addr (.val p)] m) fun r => After (fun x => x ∈ [p]) c m r ∧
    ∃ x : Pointer, r.2 = #[.addr (.val x)] ∧ NatObj cntRep r.1 x.address.toNat (op [a])
  have e : (#[.addr (.val p)] : Array RuntimeValue) = #[argPtr p.address.toNat] := by
    simp only [argPtr, ptrAt_toNat]
  rw [e]
  refine (h c m _ a hinv hnla hrm p.address.toNat_lt ha).mono ?_
  rintro r ⟨rfl, h2⟩
  have hPa : (ptrAt (boxWord (op [a]))).address.toNat = boxWord (op [a]) := ptrAt_address (boxWord_lt h2)
  refine ⟨⟨⟨hinv, .inl ⟨Quiet.refl _, fun q hq => ?_⟩⟩, hrm.sub (by omega), .congr rfl rfl⟩, _, rfl, .inl ⟨h2, hPa⟩⟩
  simp only [argPtr, Array.mk.injEq, List.cons.injEq, RuntimeValue.addr.injEq, and_true] at hq
  cases hq; rw [hPa]; simp only [boxWord]; omega

/-- **The contract from the entry points of the module.** -/
theorem rtCnt_of_entry {E : CallOracle} (h : RcRet.Entry LimB.lim E) : RtCnt cntRep E :=
  ⟨cfn2_of h.add fun _ _ h => h, cfn2_of h.sub fun _ _ h => h, cfn2_of h.mul fun _ _ _ => trivial,
    cfn2_of_arg h.div, cfn2_of_arg h.mod, ccmp2_of h.eq, ccmp2_of h.lt, ccmp2_of h.le,
    fun c m x h1 h2 h3 => (h.word c m x h1 h2 h3).mono fun _ => retN_after,
    fun c m x y h1 h2 h3 => (h.ovf c m x y h1 h2 h3).mono fun _ => retN_after,
    cfn2_of h.shr fun _ _ _ => trivial, fun o => cfn2_of (h.bit o) fun _ _ h => h,
    natCalls_cases (cfnN_two h.pow) (cfnN_two h.shl) (cfnN_two h.gcd) (cfnN_box h.log2)
      fun e he => cfnN_stop fun ns => Nat.le_of_eq (callB_kernels e he ns).symm⟩

end

end PureVeir.Proof.RcRet
