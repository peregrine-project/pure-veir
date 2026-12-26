module

public import PureVeir.Proof.InlineDec.Path
public import PureVeir.Compiler.AllocInline
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic

/-!
# the inline allocation path refines a call of the allocator

The allocation fast-path `inlineAlloc` (`PureVeir/Compiler/AllocInline.lean`) replaces a call
`o = pg_alloc(c)` with a constant size `c = n` by the fast path of the runtime's allocator
(the C runtime): the head of the free list of the size class, then the bump
region, and on exhaustion the call. The allocation fast-path development left it without a lemma (`inlineAlloc_refines` was
blocked because the owned-only model of `pg_alloc` is VeIR's object allocator).

Here the runtime's `pg_alloc` is given by the allocator clause `AllocRA T call slow`: it is
`raAlloc T slow`, `pg_rt_ra.c`'s `pg_alloc` as VeIR runs it (the same loads, comparisons and
stores at the allocator state `allocState`, and the slow allocator `slow` when the free list is
empty and the bump region is exhausted). Under it:

* `allocSite`: **one inline path refines the call it replaces**: from registers that agree outside
  the fresh names `pre ++ _` and with `c` holding the constant `n`, the inline path (the test of
  the free list in the split block, the blocks `pop`, `bump`, `bok`, `slow`) followed by the block
  `pre ++ "done"` (argument `o`) has the outcome of the call followed by the same continuation
  (`RefR Eq`: it fails, or the outcomes are equal). The slow block calls `pg_alloc` again; the
  allocator then takes the same tests on the same memory and calls `slow`.
* `allocSite_okOrFail`: every `OkOrFail` property of the call's continuation holds of the inline
  path; with `AllocSpecN (call (sym "pg_alloc"))` the object of the inline path is placed as
  `AllocAt` states (`allocSite_allocAt`).

`raAlloc` on a request outside the inlined classes is `slow`. The statement is relative to the
allocator clause: the fast path writes the allocator's state and pops objects of the free lists,
so on a memory where these are VeIR objects the allocator does not meet `AllocSpecN` (which
requires a new object, `AllocAt`) unless the fast path is never taken; this is the allocation fast-path
obstacle (`pgFree_store_ub`, `UDisj.not_revive`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- An allocator: the oracle's function at `pg_alloc`. -/
abbrev AllocFn := Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)

/-- The bump step of `pg_rt_ra.c`'s `pg_alloc`: `p = state.ptr`, `e = state.end`; if
    `p + 8·cls ≤ e` then `state.ptr := p + 8·cls` and `p`, else `slow`. -/
def raBump (T : MTy → TypeAttr) (slow : AllocFn) (n : Nat) (args : Array RuntimeValue)
    (m : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  match m.ptrFromInt (.val (BitVec.ofInt 64 (allocState : Int))) with
  | .poison => .ub none
  | .val pq => do
    let p ← m.llvmLoad pq (T .ptr)
    match m.ptrFromInt (.val (BitVec.ofInt 64 ((allocState : Int) + 8))) with
    | .poison => .ub none
    | .val eq => do
      let e ← m.llvmLoad eq (T .ptr)
      match p, e with
      | .addr pp, .addr ep =>
        let pn := LLVM.Int.add pp.toInt (.val (BitVec.ofInt 64 (((n + 7) / 8 * 8 : Nat) : Int)))
        match LLVM.Int.icmp pn ep.toInt .ule with
        | .poison => .ub none
        | .val b =>
          if b = 1 then do
            let m' ← m.llvmStore pq (.addr (m.ptrFromInt pn))
            return (m', #[.addr pp])
          else slow args m
      | _, _ => .fail none

/-- The pop of the head `hp` of the free list at `fq`: `state.free[cls] := *hp`, the result `hp`. -/
def raPop (T : MTy → TypeAttr) (hp : LLVM.Ptr) (fq : Pointer) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match hp with
  | .poison => .ub none
  | .val hq => do
    let nx ← m.llvmLoad hq (T .ptr)
    let m' ← m.llvmStore fq nx
    return (m', #[.addr (.val hq)])

/-- **`pg_rt_ra.c`'s `pg_alloc` as VeIR runs it** on a request of `n` bytes (`0 < n`, size class
    below `allocClasses`): the free list of the class (`state.free[cls]`, popped when not null),
    then `raBump`. -/
def raFast (T : MTy → TypeAttr) (slow : AllocFn) (n : Nat) (args : Array RuntimeValue)
    (m : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  match m.ptrFromInt (.val (BitVec.ofInt 64 ((allocState : Int) + 16 + 8 * (((n + 7) / 8 : Nat) : Int)))) with
  | .poison => .ub none
  | .val fq => do
    let h ← m.llvmLoad fq (T .ptr)
    match h with
    | .addr hp =>
      match LLVM.Int.icmp hp.toInt (.val (BitVec.ofInt 64 0)) .eq with
      | .poison => .ub none
      | .val b =>
        if b = 1 then raBump T slow n args m else raPop T hp fq m
    | _ => .fail none

/-- **The runtime's allocator** (`pg_rt_ra.c`): `raFast` on the requests that `inlineAlloc`
    inlines, `slow` on the others. -/
def raAlloc (T : MTy → TypeAttr) (slow : AllocFn) : AllocFn := fun args m =>
  match args.toList with
  | [.int 64 (.val nb)] =>
    if 0 < nb.toNat ∧ (nb.toNat + 7) / 8 < allocClasses then raFast T slow nb.toNat args m
    else slow args m
  | _ => slow args m

/-- **The allocator clause**: the oracle's `pg_alloc` is `pg_rt_ra.c`'s allocator with slow path
    `slow`. -/
def AllocRA (T : MTy → TypeAttr) (call : CallOracle) (slow : AllocFn) : Prop :=
  ∀ a m, call (sym "pg_alloc") a m = raAlloc T slow a m

/-! ## The blocks of one inline path -/

/-- The test of the free list at the end of the split block (`splitAlloc`). -/
def allocTest (pre : String) (n : Nat) : List MOp :=
  let cls := (n + 7) / 8
  [.const (pre ++ "af") (.i 64) (allocState + 16 + 8 * cls),
   .cast (pre ++ "fl") "inttoptr" (.i 64) .ptr (pre ++ "af"),
   .load (pre ++ "h") .ptr (pre ++ "fl"),
   .cast (pre ++ "hi") "ptrtoint" .ptr (.i 64) (pre ++ "h"),
   .const (pre ++ "z") (.i 64) 0,
   .icmp (pre ++ "nil") 0 (.i 64) (pre ++ "hi") (pre ++ "z")]

/-- The terminator of the split block. -/
def allocTestTerm (pre : String) : MTerm :=
  .condBr (pre ++ "nil") (pre ++ "bump") [] (pre ++ "pop") []

/-- The blocks of the inline path, by label in `bs`; `D` is the block `pre ++ "done"`, whose
    argument is the result `o`. -/
structure AllocBlocks (bs : List MBlock) (pre c : String) (n : Nat) (o : String) (D : MBlock) :
    Prop where
  pop : blockOf bs (pre ++ "pop") = some ((allocBlocks pre c n)[0]'(by simp [allocBlocks]))
  bump : blockOf bs (pre ++ "bump") = some ((allocBlocks pre c n)[1]'(by simp [allocBlocks]))
  bok : blockOf bs (pre ++ "bok") = some ((allocBlocks pre c n)[2]'(by simp [allocBlocks]))
  slow : blockOf bs (pre ++ "slow") = some ((allocBlocks pre c n)[3]'(by simp [allocBlocks]))
  done : blockOf bs (pre ++ "done") = some D
  dargs : D.args = [(o, .ptr)]

/-! ## One inline path -/

variable {T : MTy → TypeAttr} {call : CallOracle}

theorem bv_ofInt_toNat_of_lt {n : Nat} (h : n < 2 ^ 63) : (BitVec.ofInt 64 (n : Int)).toNat = n := by
  rw [BitVec.toNat_ofInt]
  have h2 : ((2 : Int) ^ 64) = ((2 ^ 64 : Nat) : Int) := by norm_cast
  rw [← Int.natCast_emod, Int.toNat_natCast]
  exact Nat.mod_eq_of_lt (by omega)

/-- The call `o = pg_alloc(c)` under the allocator clause, on a register holding the constant `n`
    of an inlined class. -/
theorem execOp_alloc {slow : AllocFn} (halloc : AllocRA T call slow) {ro : Regs} {o c : String}
    {n : Nat} (hn : 0 < n ∧ (n + 7) / 8 < allocClasses)
    (hc : ro c = some (.int 64 (.val (BitVec.ofInt 64 (n : Int))))) (m : MemoryState) :
    execOp T call (.call o .ptr "pg_alloc" [(c, .i 64)]) (ro, m) =
      (raFast T slow n #[.int 64 (.val (BitVec.ofInt 64 (n : Int)))] m >>= fun q =>
        match q.2.toList with
        | [rv] => Interp.ok (ro.set o rv, q.1)
        | _ => Interp.fail none) := by
  have hlt : n < 2 ^ 63 := by unfold allocClasses at hn; omega
  have hb := bv_ofInt_toNat_of_lt hlt
  simp only [execOp, List.mapM_cons, List.mapM_nil, hc]
  have h64 : n % 18446744073709551616 = n := Nat.mod_eq_of_lt (by omega)
  simp [halloc _ _, raAlloc, hn, h64]
  rfl

/-- The fresh names of the inline path: every name `pre ++ t` is in `X`, `c` is not. -/
abbrev AllocFresh (X : String → Prop) (pre c : String) : Prop := FreshCtx X pre c

/-- The continuation of the call: the result in `o`, then `K`. -/
def callK (ro : Regs) (o : String) (K : Regs → MemoryState → Interp (RuntimeValue × MemoryState))
    (x : Interp (MemoryState × Array RuntimeValue)) : Interp (RuntimeValue × MemoryState) :=
  (x >>= fun q => match q.2.toList with
    | [rv] => Interp.ok (ro.set o rv, q.1)
    | _ => Interp.fail none) >>= fun s => K s.1 s.2

/-- The jump to the block `done` with the result `v`. -/
theorem done_jump {X : String → Prop} {bs : List MBlock} {pre c o : String} {n : Nat} {D : MBlock}
    (hb : AllocBlocks bs pre c n o D) {R ro : Regs} (hR : RegsAg X R ro) {F G : Nat} (hG : G ≤ F)
    (K : Regs → MemoryState → Interp (RuntimeValue × MemoryState))
    (hK : ∀ G ≤ F, ∀ ri' ro' m', RegsAg X ri' ro' →
      RefR Eq (runFrom T call bs G D.ops.toList D.term ri' m') (K ro' m'))
    (v : RuntimeValue) (m : MemoryState) :
    RefR Eq (match bindInto R D.args [v] with
        | some regs' => runFrom T call bs G D.ops.toList D.term regs' m
        | none => Interp.fail none) (K (ro.set o v) m) := by
  rw [hb.dargs]
  simp only [bindInto, Option.map_some]
  exact hK G hG _ _ m (hR.set o v)

set_option maxHeartbeats 2000000 in
/-- **The block `pop`**: the head `h` of the free list is popped (`state.free[cls] := *h`). -/
theorem popSite {X : String → Prop} {bs : List MBlock} {pre c o : String} {n : Nat} {D : MBlock}
    (hb : AllocBlocks bs pre c n o D) (hx : AllocFresh X pre c) {R ro : Regs} (hR : RegsAg X R ro)
    {hp : LLVM.Ptr} {fq : Pointer} (hh : R (pre ++ "h") = some (.addr hp))
    (hfl : R (pre ++ "fl") = some (.addr (.val fq))) (m : MemoryState) (F : Nat)
    (K : Regs → MemoryState → Interp (RuntimeValue × MemoryState))
    (hK : ∀ G ≤ F, ∀ ri' ro' m', RegsAg X ri' ro' →
      RefR Eq (runFrom T call bs G D.ops.toList D.term ri' m') (K ro' m')) :
    RefR Eq (runFrom T call bs F ((allocBlocks pre c n)[0]'(by simp [allocBlocks])).ops.toList
        ((allocBlocks pre c n)[0]'(by simp [allocBlocks])).term R m)
      (callK ro o K (raPop T hp fq m)) := by
  cases F with
  | zero => simp only [runFrom]; exact trivial
  | succ F' =>
  have e1 : pre ++ "fl" ≠ pre ++ "nx" := str_ne (by decide)
  have e2 : pre ++ "h" ≠ pre ++ "nx" := str_ne (by decide)
  rw [runFrom_succ]
  cases hp with
  | poison =>
    simp only [allocBlocks, mkBlock, List.getElem_cons_zero, List.toList_toArray, execOps_cons,
      execOp, hh, Interp.bind_ub, callK, raPop]
    rfl
  | val hq =>
    simp only [allocBlocks, mkBlock, List.getElem_cons_zero, List.toList_toArray, execOps_cons,
      execOps_nil, execOp, hh, callK, raPop]
    cases hL : m.llvmLoad hq (T MTy.ptr) with
    | fail o' => exact trivial
    | ub o' => rfl
    | ok nx =>
      simp only [Interp.bind_ok, Interp.pure_eq, execOps_cons, execOps_nil, execOp, regs_set_apply,
        e1, if_false, hfl, if_true]
      cases hS : m.llvmStore fq nx with
      | fail o' => exact trivial
      | ub o' => rfl
      | ok m' =>
        simp only [Interp.bind_ok, Interp.pure_eq, termExit, hb.done, List.mapM_cons, List.mapM_nil,
          Option.pure_def]
        rw [execOps_nil]
        simp only [Interp.bind_ok, regs_set_apply, e2, if_false, hh, Option.bind_some]
        exact done_jump hb (hR.set_left (hx.fresh _) _) (Nat.le_succ F') K hK _ m'

set_option maxHeartbeats 4000000 in
/-- **The blocks `bump`, `bok` and `slow`**: the bump region, and the call of `pg_alloc` when it is
    exhausted; the call takes the same tests on the same memory (`hfast`: the free list is empty). -/
theorem bumpSite {X : String → Prop} {bs : List MBlock} {pre c o : String} {n : Nat} {D : MBlock}
    (hb : AllocBlocks bs pre c n o D) (hx : AllocFresh X pre c) {slow : AllocFn}
    (halloc : AllocRA T call slow) (hn : 0 < n ∧ (n + 7) / 8 < allocClasses)
    {R ro : Regs} (hR : RegsAg X R ro)
    (hRc : R c = some (.int 64 (.val (BitVec.ofInt 64 (n : Int))))) (m : MemoryState)
    (hfast : raFast T slow n #[.int 64 (.val (BitVec.ofInt 64 (n : Int)))] m =
      raBump T slow n #[.int 64 (.val (BitVec.ofInt 64 (n : Int)))] m) (F : Nat)
    (K : Regs → MemoryState → Interp (RuntimeValue × MemoryState))
    (hK : ∀ G ≤ F, ∀ ri' ro' m', RegsAg X ri' ro' →
      RefR Eq (runFrom T call bs G D.ops.toList D.term ri' m') (K ro' m')) :
    RefR Eq (runFrom T call bs F ((allocBlocks pre c n)[1]'(by simp [allocBlocks])).ops.toList
        ((allocBlocks pre c n)[1]'(by simp [allocBlocks])).term R m)
      (callK ro o K (raBump T slow n #[.int 64 (.val (BitVec.ofInt 64 (n : Int)))] m)) := by
  cases F with
  | zero => simp only [runFrom]; exact trivial
  | succ F' =>
  have hp7 : LLVM.IntPred.fromNat 7 = some .ule := rfl
  have hcn : ∀ t, (c = pre ++ t) = False := fun t => eq_false (hx.ne t)
  rw [runFrom_succ]
  simp only [allocBlocks, mkBlock, List.getElem_cons_succ, List.getElem_cons_zero,
    List.toList_toArray, execOps_cons, execOp, regs_set_apply, castSem, String.append_right_inj, String.reduceEq,
    if_true, if_false, dite_true, Interp.bind_ok, Interp.pure_eq, MemoryState.ptrFromInt, raBump,
    callK]
  generalize hpq : m.decode { toBitVec := BitVec.ofInt 64 ↑allocState } = pq
  cases hLp : m.llvmLoad pq (T MTy.ptr) with
  | fail o' => exact trivial
  | ub o' => rfl
  | ok pv =>
  simp only [Interp.bind_ok, execOps_cons, execOp, regs_set_apply, castSem, String.append_right_inj, String.reduceEq,
    if_true, if_false, dite_true, Interp.pure_eq, MemoryState.ptrFromInt]
  generalize heq : m.decode { toBitVec := BitVec.ofInt 64 (↑allocState + 8) } = eq
  cases hLe : m.llvmLoad eq (T MTy.ptr) with
  | fail o' => exact trivial
  | ub o' =>
    simp only [Interp.bind_ub]
    cases pv <;> rfl
  | ok ev =>
  simp only [Interp.bind_ok, Interp.pure_eq]
  cases pv with
  | addr pp =>
    cases ev with
    | addr ep =>
      simp only [execOps_cons, execOps_nil, execOp, regs_set_apply, castSem, String.append_right_inj, String.reduceEq,
        if_true, if_false, dite_true, Interp.pure_eq, Interp.bind_ok, Regs.int, binopSem, hp7, termExit]
      generalize hpn : pp.toInt.add (LLVM.Int.val (BitVec.ofInt 64 ↑((n + 7) / 8 * 8))) = pnv
      cases hF : pnv.icmp ep.toInt LLVM.IntPred.ule with
      | poison => simp only [Interp.bind_ub]; rfl
      | val b =>
        simp only [Interp.bind_ok]
        cases F' with
        | zero =>
          by_cases hb1 : b = 1
          · simp only [hb1, if_true, hb.bok, List.mapM_nil, Option.pure_def]
            exact trivial
          · simp only [hb1, if_false, hb.slow, List.mapM_nil, Option.pure_def]
            exact trivial
        | succ F'' =>
        by_cases hb1 : b = 1
        · simp only [hb1, if_true, hb.bok, List.mapM_nil, Option.pure_def, bindInto, allocBlocks,
            mkBlock, List.getElem_cons_succ, List.getElem_cons_zero]
          rw [runFrom_succ]
          simp only [List.toList_toArray, execOps_cons, execOps_nil, execOp, regs_set_apply, castSem,
            String.append_right_inj, String.reduceEq, if_true, if_false, dite_true, Interp.pure_eq,
            Interp.bind_ok, MemoryState.ptrFromInt]
          cases pnv with
          | val v =>
            simp only []
            cases hS : m.llvmStore pq (RuntimeValue.addr (LLVM.Ptr.val (m.decode { toBitVec := v }))) with
            | fail o' => exact trivial
            | ub o' => rfl
            | ok m' =>
              simp only [Interp.bind_ok, Interp.pure_eq, termExit, hb.done, List.mapM_cons,
                List.mapM_nil, Option.pure_def]
              rw [execOps_nil]
              simp only [Interp.bind_ok, regs_set_apply, String.append_right_inj, String.reduceEq,
                if_true, if_false, Option.bind_some]
              exact done_jump hb (by
                refine RegsAg.trans ?_ hR
                intro t ht
                simp only [regs_set_apply]
                have hX : ∀ u, ¬ t = pre ++ u := fun u he => ht (he ▸ hx.fresh u)
                simp [hX]) (by omega) K hK _ m'
          | poison =>
            simp only []
            cases hS : m.llvmStore pq (RuntimeValue.addr LLVM.Ptr.poison) with
            | fail o' => exact trivial
            | ub o' => rfl
            | ok m' =>
              simp only [Interp.bind_ok, Interp.pure_eq, termExit, hb.done, List.mapM_cons,
                List.mapM_nil, Option.pure_def]
              rw [execOps_nil]
              simp only [Interp.bind_ok, regs_set_apply, String.append_right_inj, String.reduceEq,
                if_true, if_false, Option.bind_some]
              exact done_jump hb (by
                refine RegsAg.trans ?_ hR
                intro t ht
                simp only [regs_set_apply]
                have hX : ∀ u, ¬ t = pre ++ u := fun u he => ht (he ▸ hx.fresh u)
                simp [hX]) (by omega) K hK _ m'
        · simp only [hb1, if_false, hb.slow, List.mapM_nil, Option.pure_def, bindInto, allocBlocks,
            mkBlock, List.getElem_cons_succ, List.getElem_cons_zero]
          rw [runFrom_succ]
          simp only [List.toList_toArray, execOps_cons, execOps_nil, execOp, regs_set_apply,
            String.append_right_inj, String.reduceEq, if_true, if_false, hcn, hRc, List.mapM_cons,
            List.mapM_nil, Interp.pure_eq, Interp.bind_ok, Option.pure_def, Option.bind_some,
            Option.bind_eq_bind]
          have hlt : n < 2 ^ 63 := by unfold allocClasses at hn; omega
          rw [show call (sym "pg_alloc") = raAlloc T slow from funext fun a => funext fun m => halloc a m]
          simp only [raAlloc, List.toList_toArray, bv_ofInt_toNat_of_lt hlt, hn, and_self, if_true,
            hfast, raBump, MemoryState.ptrFromInt, hpq, heq, hLp, hLe, Interp.bind_ok, hpn, hF, hb1, if_false]
          cases hs : slow #[RuntimeValue.int 64 (LLVM.Int.val (BitVec.ofInt 64 ↑n))] m with
          | fail o' => exact trivial
          | ub o' => rfl
          | ok q =>
            obtain ⟨m', rs⟩ := q
            simp only [Interp.bind_ok]
            cases hrs : rs.toList with
            | nil => exact trivial
            | cons rv rest =>
              cases rest with
              | cons _ _ => exact trivial
              | nil =>
                simp only [Interp.bind_ok, Interp.pure_eq, termExit, hb.done, List.mapM_cons,
                  List.mapM_nil, Option.pure_def]
                rw [execOps_nil]
                simp only [Interp.bind_ok, regs_set_apply, String.append_right_inj, String.reduceEq,
                  if_true, if_false, Option.bind_some, Option.bind_eq_bind]
                exact done_jump hb (by
                  refine RegsAg.trans ?_ hR
                  intro t ht
                  simp only [regs_set_apply]
                  have hX : ∀ u, ¬ t = pre ++ u := fun u he => ht (he ▸ hx.fresh u)
                  simp [hX]) (by omega) K hK _ m'
    | _ =>
      simp only [execOps_cons, execOp, regs_set_apply, castSem, String.append_right_inj, String.reduceEq,
        if_true, if_false, Interp.bind_fail, Interp.bind_ok, Interp.pure_eq]
      exact trivial
  | _ =>
    simp only [execOps_cons, execOp, regs_set_apply, castSem, String.append_right_inj, String.reduceEq,
      if_true, if_false, Interp.bind_fail, Interp.bind_ok, Interp.pure_eq]
    exact trivial

set_option maxHeartbeats 4000000 in
/-- **One inline allocation path refines the call it replaces.** -/
theorem allocSite {X : String → Prop} {bs : List MBlock} {pre c o : String} {n : Nat} {D : MBlock}
    (hb : AllocBlocks bs pre c n o D) (hx : AllocFresh X pre c) {slow : AllocFn}
    (halloc : AllocRA T call slow) (hn : 0 < n ∧ (n + 7) / 8 < allocClasses)
    {ri ro : Regs} (hag : RegsAg X ri ro)
    (hc : ro c = some (.int 64 (.val (BitVec.ofInt 64 (n : Int))))) {m : MemoryState}
    (F : Nat) (K : Regs → MemoryState → Interp (RuntimeValue × MemoryState))
    (hK : ∀ G ≤ F, ∀ ri' ro' m', RegsAg X ri' ro' →
      RefR Eq (runFrom T call bs G D.ops.toList D.term ri' m') (K ro' m')) :
    RefR Eq (runFrom T call bs (F + 1) (allocTest pre n) (allocTestTerm pre) ri m)
      (execOp T call (.call o .ptr "pg_alloc" [(c, .i 64)]) (ro, m) >>= fun s => K s.1 s.2) := by
  have hci : ri c = some (.int 64 (.val (BitVec.ofInt 64 (n : Int)))) := (hag c hx.arg).trans hc
  rw [execOp_alloc halloc hn hc]
  have e1 : pre ++ "fl" ≠ pre ++ "af" := str_ne (by decide)
  have e2 : pre ++ "h" ≠ pre ++ "af" := str_ne (by decide)
  have e3 : pre ++ "h" ≠ pre ++ "fl" := str_ne (by decide)
  have e4 : pre ++ "hi" ≠ pre ++ "h" := str_ne (by decide)
  have e5 : pre ++ "hi" ≠ pre ++ "fl" := str_ne (by decide)
  have e6 : pre ++ "hi" ≠ pre ++ "af" := str_ne (by decide)
  have e7 : pre ++ "z" ≠ pre ++ "hi" := str_ne (by decide)
  have e8 : pre ++ "z" ≠ pre ++ "h" := str_ne (by decide)
  have e9 : pre ++ "z" ≠ pre ++ "fl" := str_ne (by decide)
  have e10 : pre ++ "z" ≠ pre ++ "af" := str_ne (by decide)
  have e11 : pre ++ "nil" ≠ pre ++ "z" := str_ne (by decide)
  have e12 : pre ++ "nil" ≠ pre ++ "hi" := str_ne (by decide)
  have e13 : pre ++ "nil" ≠ pre ++ "h" := str_ne (by decide)
  have e14 : pre ++ "nil" ≠ pre ++ "fl" := str_ne (by decide)
  have e15 : pre ++ "nil" ≠ pre ++ "af" := str_ne (by decide)
  have hp0 : LLVM.IntPred.fromNat 0 = some .eq := rfl
  have hp7 : LLVM.IntPred.fromNat 7 = some .ule := rfl
  rw [runFrom_succ]
  simp only [allocTest, allocTestTerm, execOps_cons, execOps_nil, execOp, regs_set_apply, castSem,
    Regs.int, if_true, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, if_false,
    Interp.bind_ok, MemoryState.ptrFromInt, raFast, dite_true]
  generalize hfq : m.decode { toBitVec := BitVec.ofInt 64 (↑allocState + 16 + 8 * ↑((n + 7) / 8)) } = fq
  cases hL : m.llvmLoad fq (T MTy.ptr) with
  | fail o' => exact trivial
  | ub o' => rfl
  | ok v =>
    cases v with
    | addr hp =>
      simp only [Interp.pure_eq, Interp.bind_ok, execOps_cons, execOps_nil, execOp, regs_set_apply,
        castSem, Regs.int, e4, e7.symm, e8, e11, e12, if_true, if_false, dite_true, hp0,
        termExit, Interp.bind_ok, e13, e14, e15]
      cases hI : hp.toInt.icmp (LLVM.Int.val (BitVec.ofInt 64 0)) LLVM.IntPred.eq with
      | poison => simp only [Interp.bind_ub]; rfl
      | val b =>
        simp only [Interp.bind_ok]
        by_cases hb1 : b = 1
        · have hba : ((allocBlocks pre c n)[1]'(by simp [allocBlocks])).args = [] := rfl
          simp only [hb1, if_true, hb.bump, List.mapM_nil, Option.pure_def, hba, bindInto]
          refine bumpSite hb hx halloc hn ?_ ?_ m ?_ F K hK
          · exact (((((((RegsAg.refl X ri).set_left (hx.fresh _) _).set_left (hx.fresh _) _).set_left
              (hx.fresh _) _).set_left (hx.fresh _) _).set_left (hx.fresh _) _).set_left (hx.fresh _) _).trans hag
          · have hcn : ∀ t, (c = pre ++ t) = False := fun t => eq_false (hx.ne t)
            simp only [regs_set_apply, hcn, if_false, hci]
          · simp only [raFast, MemoryState.ptrFromInt, hfq, hL, Interp.bind_ok, hI, hb1, if_true]
        · have hpa : ((allocBlocks pre c n)[0]'(by simp [allocBlocks])).args = [] := rfl
          simp only [hb1, if_false, hb.pop, List.mapM_nil, Option.pure_def, hpa, bindInto]
          refine popSite hb hx ?_ ?_ ?_ m F K hK
          · exact (((((((RegsAg.refl X ri).set_left (hx.fresh _) _).set_left (hx.fresh _) _).set_left
              (hx.fresh _) _).set_left (hx.fresh _) _).set_left (hx.fresh _) _).set_left (hx.fresh _) _).trans hag
          · simp [regs_set_apply, e4, e8, e13]
          · simp [regs_set_apply, e3.symm, e5.symm, e9.symm, e14.symm, e3, e5, e9, e14]
    | _ =>
      simp only [Interp.pure_eq, Interp.bind_ok, execOps_cons, execOp, regs_set_apply, castSem, e4,
        if_true, if_false, Interp.bind_fail]
      exact trivial

/-! ## The emitter's output -/

/-- **The split at a call of `pg_alloc` with a constant size of an inlined class**: the block up to
    the test (`allocTest`, `allocTestTerm`), the blocks `allocBlocks` of the inline path, and the
    split of the rest of the block from the block `pre ++ "done"` with the argument `o`. -/
theorem splitAlloc_call (term : MTerm) (k : Nat) (lbl : String) (args : List MArg)
    (acc rest : List MOp) {o c : String} {v : Int} (hv : constOf c acc = some v)
    (hn : 0 < v.toNat ∧ (v.toNat + 7) / 8 < allocClasses) :
    splitAlloc term k lbl args acc (.call o .ptr "pg_alloc" [(c, .i 64)] :: rest) =
      ((splitAlloc term (k + 1) (s!"rca{k}_" ++ "done") [(o, .ptr)] [] rest).1,
        mkBlock lbl args (acc.reverse ++ allocTest s!"rca{k}_" v.toNat) (allocTestTerm s!"rca{k}_") ::
          allocBlocks s!"rca{k}_" c v.toNat ++
            (splitAlloc term (k + 1) (s!"rca{k}_" ++ "done") [(o, .ptr)] [] rest).2) := by
  simp only [splitAlloc, hv, hn, and_self, if_true]
  rfl

/-- The first block of a split carries the label and the arguments of the block. -/
theorem splitAlloc_head (term : MTerm) : ∀ (ops : List MOp) (k : Nat) (lbl : String)
    (args : List MArg) (acc : List MOp), ∃ q rest, (splitAlloc term k lbl args acc ops).2 = q :: rest ∧
      q.label = lbl ∧ q.args = args
  | [], k, lbl, args, acc => ⟨_, _, rfl, rfl, rfl⟩
  | op :: ops, k, lbl, args, acc => by
    unfold splitAlloc
    split
    · rename_i o c
      split
      · rename_i v hv
        by_cases hc : 0 < v.toNat ∧ (v.toNat + 7) / 8 < allocClasses
        · simp only [hc, and_self, if_true]
          exact ⟨_, _, rfl, rfl, rfl⟩
        · simp only [hc, if_false]
          exact splitAlloc_head term ops k lbl args _
      · exact splitAlloc_head term ops k lbl args _
    · exact splitAlloc_head term ops k lbl args _

/-- **Every `OkOrFail` property of the call and its continuation holds of the inline path.** -/
theorem allocSite_okOrFail {X : String → Prop} {bs : List MBlock} {pre c o : String} {n : Nat}
    {D : MBlock} (hb : AllocBlocks bs pre c n o D) (hx : AllocFresh X pre c) {slow : AllocFn}
    (halloc : AllocRA T call slow) (hn : 0 < n ∧ (n + 7) / 8 < allocClasses)
    {ri ro : Regs} (hag : RegsAg X ri ro)
    (hc : ro c = some (.int 64 (.val (BitVec.ofInt 64 (n : Int))))) {m : MemoryState}
    (F : Nat) (K : Regs → MemoryState → Interp (RuntimeValue × MemoryState))
    (hK : ∀ G ≤ F, ∀ ri' ro' m', RegsAg X ri' ro' →
      RefR Eq (runFrom T call bs G D.ops.toList D.term ri' m') (K ro' m'))
    {Q : RuntimeValue × MemoryState → Prop}
    (hQ : OkOrFail (execOp T call (.call o .ptr "pg_alloc" [(c, .i 64)]) (ro, m) >>= fun s =>
      K s.1 s.2) Q) :
    OkOrFail (runFrom T call bs (F + 1) (allocTest pre n) (allocTestTerm pre) ri m) Q :=
  (allocSite hb hx halloc hn hag hc F K hK).okOrFail hQ

/-- **The allocator clause is satisfiable**: the oracle that runs `raAlloc T slow` at `pg_alloc`
    and `c` elsewhere meets it. -/
theorem allocRA_override (c : CallOracle) (slow : AllocFn) :
    AllocRA T (fun s => if s = sym "pg_alloc" then raAlloc T slow else c s) slow := by
  intro a m
  simp

end PureVeir.Proof
