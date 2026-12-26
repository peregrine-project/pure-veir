module
import all Init.Data.Repr
import all Veir.Interpreter.Memory
import PureVeir.Proof.Loop.Check
import PureVeir.Proof.Arena.Knot

/-! Counterexamples to S1. `s1_frame_fuel` is one to the version with more fuel for the calls and today's check.

* `s1_start`: a jump to a label `start` that the function does not have fails; after the pass it has a target.
  `startOK` rejects this function; the check without the condition on the targets did not.

* `s1_frame`: a live object of frame `m.depth + 2` stays live in the run with jumps, the run with calls kills it.
* `s1_fuel`: on a memory without objects, the run with jumps has a value and the run with calls fails at every
  level: after the call it runs through the join points, for which the same `fuel` does not suffice. -/

namespace PureVeirTest.Loop.Falsify1

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.Arena PureVeir.Proof.Loop
open PureVeir.Proof.RcMain

def bEntry : MBlock :=
  { label := "entry", args := [("a", .i 1)], ops := #[], term := .condBr "a" "go" [] "stop" [] }
def bStop : MBlock := { label := "stop", args := [], ops := #[], term := .ret ("a", .i 1) }
def bGo (t : MTerm) : MBlock :=
  { label := "go", args := [], ops := #[.const "c" (.i 1) 0, .call "r" (.i 1) "f" [("c", .i 1)]], term := t }

/-- `f a = if a then f 0 else a`; the block of the call ends with `t`, and `js` are the join points. -/
def fn (t : MTerm) (js : List MBlock) : MFunc :=
  { name := "f", params := [.i 1], ret := .i 1, blocks := bEntry :: bGo t :: bStop :: js }

/-- The function with a jump. -/
def fl (js : List MBlock) : MFunc :=
  { name := "f", params := [.i 1], ret := .i 1,
    blocks := { label := "start", args := [("ls0", .i 1)], ops := #[], term := .br "entry" [("ls0", .i 1)] } ::
      bEntry :: { label := "go", args := [], ops := #[.const "c" (.i 1) 0], term := .br "entry" [("c", .i 1)] } ::
      bStop :: js }

/-- The call is returned directly. -/
def f1 : MFunc := fn (.ret ("r", .i 1)) []

def jp (l p : String) (t : MTerm) : MBlock := { label := l, args := [(p, .i 1)], ops := #[], term := t }
def joins : List MBlock :=
  [jp "j1" "p1" (.br "j2" [("p1", .i 1)]), jp "j2" "p2" (.br "j3" [("p2", .i 1)]),
   jp "j3" "p3" (.br "j4" [("p3", .i 1)]), jp "j4" "p4" (.ret ("p4", .i 1))]
/-- The call is returned through four join points. -/
def f2 : MFunc := fn (.br "j1" [("r", .i 1)]) joins

theorem ls0 : loopArgs [("a", .i 1)] = [("ls0", .i 1)] := by
  have h : toString (0 : Nat) = "0" := by rw [Nat.toString_eq_repr]; unfold Nat.repr; decide +kernel
  show [(toString "ls" ++ toString (0 : Nat), MTy.i 1)] = _
  rw [h]; rfl

theorem loop_eq {f g : MFunc} {o : Array MOp} {t : MTerm}
    (hb : f.blocks.head? = some { label := "entry", args := [("a", .i 1)], ops := o, term := t }) (hn : f.name ∉ loopSkip)
    (h : (f.blocks.any fun c => (tailArgs f.name f.blocks c).isSome) = true)
    (hg : { f with blocks := { label := loopStart, args := [("ls0", .i 1)], ops := #[],
                               term := .br "entry" [("ls0", .i 1)] } ::
              f.blocks.map (loopBlock f.name "entry" f.blocks) } = g) : loopFn f = g := by
  obtain ⟨n, p, r, bs⟩ := f
  cases bs with
  | nil => cases hb
  | cons b bs =>
    cases hb
    unfold loopFn
    dsimp only at hn h hg ⊢
    rw [ite_eq_right hn, ite_eq_left h]
    show MFunc.mk n p r (MBlock.mk loopStart (loopArgs [("a", .i 1)]) #[]
      (.br "entry" (loopArgs [("a", .i 1)])) :: _) = g
    rw [ls0]; exact hg

theorem f1_eq : loopFn f1 = fl [] := loop_eq rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem f2_eq : loopFn f2 = fl joins := loop_eq rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ok_of {f : MFunc} (hn : f.name = "f")
    (h : (startOK f.blocks && availB (availF f.blocks) f.blocks) = true) :
    loopOKT true [(sym "f", f)] = true := by
  show (!true || (decide (sym "f" = sym f.name) && loopOK f && true)) = true
  unfold loopOK
  rw [h, Bool.or_true, hn]; decide +kernel

theorem ok1 : loopOKT true [(sym "f", f1)] = true := ok_of rfl (by decide +kernel)
theorem ok2 : loopOKT true [(sym "f", f2)] = true := ok_of rfl (by decide +kernel)

def one : RuntimeValue := .int 1 (.val (BitVec.ofInt 1 1))
def zero : RuntimeValue := .int 1 (.val (BitVec.ofInt 1 0))

/-- A memory of depth `d` with one object of frame 2. -/
def mem (d : Nat) (l : Bool) : MemoryState :=
  { bytes := {}, objects := #[{ base := 16, size := 8, live := l, frame := some 2 }], depth := d }
/-- A memory without objects. -/
def emp (d : Nat) : MemoryState := { bytes := {}, objects := #[], depth := d }

theorem pop0 (l : Bool) : (mem 1 l).popFrame 0 = mem 0 l := by simp [MemoryState.popFrame, mem]
theorem pop1 (l : Bool) : (mem 2 l).popFrame 1 = mem 1 false := by simp [MemoryState.popFrame, mem]
theorem popE (d : Nat) : (emp (d + 1)).popFrame d = emp d := by simp [MemoryState.popFrame, emp]

variable (T : MTy → TypeAttr) (c : CallOracle)

theorem x1 : runFuncCFG T c 5 (fl []) #[one] (mem 0 true) = .ok (mem 0 true, #[zero]) := by
  have h : runFuncCFG T c 5 (fl []) #[one] (mem 0 true) = .ok ((mem 1 true).popFrame 0, #[zero]) := rfl
  rw [h, pop0]
theorem x2 : runFuncCFG T c 5 (fl joins) #[one] (emp 0) = .ok (emp 0, #[zero]) := by
  have h : runFuncCFG T c 5 (fl joins) #[one] (emp 0) = .ok ((emp 1).popFrame 0, #[zero]) := rfl
  rw [h, popE]

theorem y1in : runFuncCFG T c 5 f1 #[zero] (mem 1 true) = .ok (mem 1 false, #[zero]) := by
  have h : runFuncCFG T c 5 f1 #[zero] (mem 1 true) = .ok ((mem 2 true).popFrame 1, #[zero]) := rfl
  rw [h, pop1]
theorem y2in : runFuncCFG T c 5 f2 #[zero] (emp 1) = .ok (emp 1, #[zero]) := by
  have h : runFuncCFG T c 5 f2 #[zero] (emp 1) = .ok ((emp 2).popFrame 1, #[zero]) := rfl
  rw [h, popE]

theorem y1out (h : c (sym "f") #[zero] (mem 1 true) = .ok (mem 1 false, #[zero])) :
    runFuncCFG T c 5 f1 #[one] (mem 0 true) = .ok (mem 0 false, #[zero]) := by
  have e : ∀ z, c (sym "f") #[zero] (mem 1 true) = z → z = .ok (mem 1 false, #[zero]) →
      runFuncCFG T c 5 f1 #[one] (mem 0 true) = .ok ((mem 1 false).popFrame 0, #[zero]) := by
    intro z hz h2
    show ((((c (sym "f") #[zero] (mem 1 true) >>= _) >>= _) >>= _) >>= _) = _
    rw [hz, h2]; rfl
  rw [e _ rfl h, pop0]
theorem y2out (h : c (sym "f") #[zero] (emp 1) = .ok (emp 1, #[zero])) :
    runFuncCFG T c 5 f2 #[one] (emp 0) = .fail none := by
  show ((((c (sym "f") #[zero] (emp 1) >>= _) >>= _) >>= _) >>= _) = _
  rw [h]; rfl

variable (al fr mu : AllocFn) (ent : ByteArray → AllocFn → AllocFn) (fi : Nat)

/-- The knot at `f`. -/
theorem knot_f (hent : ∀ g, ent (sym "f") g = g) (g : MFunc) (n : Nat) (a : Array RuntimeValue) (m : MemoryState) :
    knotG al fr mu ent T fi [(sym "f", 5, g)] (n + 1) (sym "f") a m =
      runFuncCFG T (knotG al fr mu ent T fi [(sym "f", 5, g)] n) 5 g a m := by
  rw [knotG_fix, rcG_ext _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  simp only [extG, tabE, List.find?_cons, beq_self_eq_true, hent]

/-- **S1 fails without a premise on `m`**: `n = 1`, `fuel = 5`, every `N ≥ 2`. -/
theorem s1_frame (hent : ∀ g, ent (sym "f") g = g) (k : Nat) :
    knotG al fr mu ent T fi (fueled 5 (loopT true [(sym "f", f1)])) 1 (sym "f") #[one] (mem 0 true) =
        .ok (mem 0 true, #[zero]) ∧
    knotG al fr mu ent T fi (fueled 5 [(sym "f", f1)]) (k + 2) (sym "f") #[one] (mem 0 true) =
        .ok (mem 0 false, #[zero]) := by
  constructor
  · show knotG al fr mu ent T fi [(sym "f", 5, loopFn f1)] 1 _ _ _ = _
    rw [f1_eq, knot_f T al fr mu ent fi hent]; exact x1 T _
  · show knotG al fr mu ent T fi [(sym "f", 5, f1)] (k + 2) _ _ _ = _
    rw [knot_f T al fr mu ent fi hent]
    refine y1out T _ ?_
    rw [knot_f T al fr mu ent fi hent]; exact y1in T _

/-- The knot at `f`, for every fuel. -/
theorem knot_F (hent : ∀ g, ent (sym "f") g = g) (F : Nat) (g : MFunc) (n : Nat) (a : Array RuntimeValue)
    (m : MemoryState) : knotG al fr mu ent T fi [(sym "f", F, g)] (n + 1) (sym "f") a m =
      runFuncCFG T (knotG al fr mu ent T fi [(sym "f", F, g)] n) F g a m := by
  rw [knotG_fix, rcG_ext _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  simp only [extG, tabE, List.find?_cons, beq_self_eq_true, hent]

/-- **The revised S1 (more fuel for the calls) fails without a premise on `m`**: `n = 1`, `fuel = 5`, every
    `N ≥ 2`, every `fuel' ≥ 8 = fuel + 3` (`f1` has 3 blocks). -/
theorem s1_frame_fuel (hent : ∀ g, ent (sym "f") g = g) (k j : Nat) :
    knotG al fr mu ent T fi (fueled 5 (loopT true [(sym "f", f1)])) 1 (sym "f") #[one] (mem 0 true) =
        .ok (mem 0 true, #[zero]) ∧
    knotG al fr mu ent T fi (fueled (j + 8) [(sym "f", f1)]) (k + 2) (sym "f") #[one] (mem 0 true) =
        .ok (mem 0 false, #[zero]) := by
  refine ⟨(s1_frame T al fr mu ent fi hent k).1, ?_⟩
  show knotG al fr mu ent T fi [(sym "f", j + 8, f1)] (k + 2) _ _ _ = _
  rw [knot_F T al fr mu ent fi hent]
  have hin : knotG al fr mu ent T fi [(sym "f", j + 8, f1)] (k + 1) (sym "f") #[zero] (mem 1 true) =
      .ok (mem 1 false, #[zero]) := by
    rw [knot_F T al fr mu ent fi hent]
    have h : ∀ c, runFuncCFG T c (j + 8) f1 #[zero] (mem 1 true) = .ok ((mem 2 true).popFrame 1, #[zero]) :=
      fun _ => rfl
    rw [h, pop1]
  have h : runFuncCFG T (knotG al fr mu ent T fi [(sym "f", j + 8, f1)] (k + 1)) (j + 8) f1 #[one] (mem 0 true) =
      .ok ((mem 1 false).popFrame 0, #[zero]) := by
    show ((((knotG al fr mu ent T fi [(sym "f", j + 8, f1)] (k + 1) (sym "f") #[zero] (mem 1 true) >>= _) >>= _)
      >>= _) >>= _) = _
    rw [hin]; rfl
  rw [h, pop0]

/-- The entry block jumps to a label `start` that `f3` does not have; no label of `f3` is `start`. -/
def b3 : MBlock :=
  { label := "entry", args := [("a", .i 1)], ops := #[.const "c" (.i 1) 0],
    term := .condBr "a" "start" [("c", .i 1)] "stop" [] }
def f3 : MFunc := { name := "f", params := [.i 1], ret := .i 1, blocks := [b3, bGo (.ret ("r", .i 1)), bStop] }
def fl3 : MFunc :=
  { name := "f", params := [.i 1], ret := .i 1,
    blocks := [{ label := "start", args := [("ls0", .i 1)], ops := #[], term := .br "entry" [("ls0", .i 1)] }, b3,
      { label := "go", args := [], ops := #[.const "c" (.i 1) 0], term := .br "entry" [("c", .i 1)] }, bStop] }
theorem f3_eq : loopFn f3 = fl3 := loop_eq rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- What the check was before `startOK` asked for the targets: `f3` passes. -/
theorem ok3_old : (f3.blocks.all (fun b => decide (b.label ≠ loopStart)) && availB (availF f3.blocks) f3.blocks) =
    true := by decide +kernel
/-- The check with `startOK` rejects `f3`. -/
theorem ok3_new : startOK f3.blocks = false := by decide +kernel

/-- **S1 needs the condition of `startOK` on the targets**: with a jump to a missing block `start` it fails on
    the empty memory. `n = 1`, `fuel = 5`, every `N ≥ 1`, every fuel of the calls. -/
theorem s1_start (hent : ∀ g, ent (sym "f") g = g) (k F : Nat) :
    knotG al fr mu ent T fi (fueled 5 (loopT true [(sym "f", f3)])) 1 (sym "f") #[one] (emp 0) =
        .ok (emp 0, #[zero]) ∧
    knotG al fr mu ent T fi (fueled F [(sym "f", f3)]) (k + 1) (sym "f") #[one] (emp 0) = .fail none := by
  constructor
  · show knotG al fr mu ent T fi [(sym "f", 5, loopFn f3)] 1 _ _ _ = _
    rw [f3_eq, knot_F T al fr mu ent fi hent]
    have h : ∀ c, runFuncCFG T c 5 fl3 #[one] (emp 0) = .ok ((emp 1).popFrame 0, #[zero]) := fun _ => rfl
    rw [h, popE]
  · show knotG al fr mu ent T fi [(sym "f", F, f3)] (k + 1) _ _ _ = _
    rw [knot_F T al fr mu ent fi hent]
    cases F <;> rfl

example := s1_start T pgAlloc pgFreeModel modelMul (fun _ g => g) fi fun _ => rfl

theorem live_differs : (mem 0 true).objects.map (·.live) ≠ (mem 0 false).objects.map (·.live) := by simp [mem]

/-- **S1 fails on the empty memory**: `n = 1`, `fuel = 5`, every `N ≥ 2`: a value against a failure. -/
theorem s1_fuel (hent : ∀ g, ent (sym "f") g = g) (k : Nat) :
    knotG al fr mu ent T fi (fueled 5 (loopT true [(sym "f", f2)])) 1 (sym "f") #[one] (emp 0) =
        .ok (emp 0, #[zero]) ∧
    knotG al fr mu ent T fi (fueled 5 [(sym "f", f2)]) (k + 2) (sym "f") #[one] (emp 0) = .fail none := by
  constructor
  · show knotG al fr mu ent T fi [(sym "f", 5, loopFn f2)] 1 _ _ _ = _
    rw [f2_eq, knot_f T al fr mu ent fi hent]; exact x2 T _
  · show knotG al fr mu ent T fi [(sym "f", 5, f2)] (k + 2) _ _ _ = _
    rw [knot_f T al fr mu ent fi hent]
    refine y2out T _ ?_
    rw [knot_f T al fr mu ent fi hent]; exact y2in T _

/-- The two instances of S1. -/
example := s1_fuel T pgAlloc pgFreeModel modelMul (fun _ g => g) fi fun _ => rfl
example (c : Nat) := s1_fuel T (padAlloc c gapQ) pgFreeModel modelMul (entGap c) fi fun g => by
  unfold entGap; rw [ite_eq_right (by decide +kernel)]
example := s1_frame T pgAlloc pgFreeModel modelMul (fun _ g => g) fi fun _ => rfl
example (c : Nat) := s1_frame T (padAlloc c gapQ) pgFreeModel modelMul (entGap c) fi fun g => by
  unfold entGap; rw [ite_eq_right (by decide +kernel)]

end PureVeirTest.Loop.Falsify1

#print axioms PureVeirTest.Loop.Falsify1.s1_frame
#print axioms PureVeirTest.Loop.Falsify1.s1_frame_fuel
#print axioms PureVeirTest.Loop.Falsify1.s1_start
#print axioms PureVeirTest.Loop.Falsify1.s1_fuel
#print axioms PureVeirTest.Loop.Falsify1.ok1
#print axioms PureVeirTest.Loop.Falsify1.ok2
