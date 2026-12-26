module

public import PureVeir.Proof.CTreeLink.Module
public import PureVeir.Proof.SimCfgCases.CompleteGlobals
public import PureVeir.Proof.KnotPrimMask
public import PureVeir.Proof.LinkMask
public import PureVeir.Proof.NoUB
public import PureVeir.Compiler.EmitRC
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# The runtime of the emitted code as handlers of the run's choice tree

The choice-tree tree of a module (`symTree`, `Proof/CTreeLink/Module.lean`) answers a call of a
symbol that is not a function of the module by the module's externals, inlined. This file gives
that tree in Vellvm's organisation: the runtime calls are events, one service per class of runtime
symbol, and a handler per service answers them.

* `RtSvc`, `rtSvc`: the services of the runtime (allocation, release of the counted heap, the
  number entry points, closure application, panic) by symbol, and the fixed order `rtOrder`.
* `Handler`, `liftH`: a handler answers a call event by a tree; `liftH ext` answers it by the
  external `ext s`, as VeIR does (`ub none`, the spin, for a symbol without external).
* `symBodyH`, `symTreeH`: the bodies with the runtime events left to the handler `X`, and their
  knot (`CTree.mrec`). `symTreeH_liftH`: with the handler `liftH ext` this is the choice-tree tree of
  the module with the externals `ext`; `toOut_interpretSym_H`: VeIR's run of that module is the
  outcome of the handled tree.
* `dispatch`: the sum of one handler per service (the composition of the handlers).
* `chkFn`: a runtime function checked against its clause: a return whose results do not conform to
  the entry point's result type, or that does not keep the symbol table and the objects' bases and
  frames (`GPres`), is turned into `fail`; `rtExt T E`: the route's handlers, allocation by VeIR's
  `pgAlloc`, every other service by the checked runtime function of `E`.
* The handlers' theorems: `chkFn_ok` (a return of a checked handler meets the clause),
  `okOrFail_chkFn` (every "fails or returns …" specification of the runtime function holds of the
  checked handler), `chkFn_eq_of` (a runtime function that meets the clause is its checked
  handler), `pgAlloc_handler` (allocation: out of memory or a fresh live heap object, `GPres`),
  `pgFree_handler` (release in the owned-only counted heap: the object is dead, nothing else changes).
-/

@[expose] public section

namespace PureVeir.RtHandlers

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.CTreeLink

variable {ctx : WfIRContext OpCode}

/-! ## The services of the runtime -/

/-- The services of the runtime that the emitted code calls. -/
inductive RtSvc where
  /-- `pg_alloc`: allocation, and out of memory at the heap limit. -/
  | alloc
  /-- `pg_free`, `pg_free_big`: the release of an object of the counted heap (the owned-only development). -/
  | free
  /-- The runtime's number entry points (`rtExterns`). -/
  | num
  /-- `pg_apply_1`, `pg_apply_n`: closure application. -/
  | apply
  /-- `pg_unsupported`: a construct the emitter does not translate (a panic). -/
  | panic
  /-- Any other symbol. -/
  | other
  deriving DecidableEq

/-- The service of a symbol. -/
def rtSvc (s : ByteArray) : RtSvc :=
  if s = sym "pg_alloc" then .alloc
  else if s = sym "pg_free" ∨ s = sym "pg_free_big" then .free
  else if s = sym "pg_apply_1" ∨ s = sym "pg_apply_n" then .apply
  else if s = sym "pg_unsupported" then .panic
  else if (rtTy s).isSome then .num
  else .other

/-- The fixed order of interpretation of the services (Vellvm's `interp_mcfg` interprets the
components of its events one after the other). -/
def rtOrder : List RtSvc := [.alloc, .free, .num, .apply, .panic]

theorem rtSvc_alloc : rtSvc (sym "pg_alloc") = .alloc := by simp [rtSvc]

theorem rtSvc_ne_alloc {s : ByteArray} (h : s ≠ sym "pg_alloc") : rtSvc s ≠ .alloc := by
  unfold rtSvc
  simp only [h, ↓reduceIte]
  repeat' (first | (intro hc; cases hc) | split)

/-! ## Handlers and the handled tree -/

/-- The runtime's external functions, by symbol. -/
abbrev Ext := ByteArray → Option (Array RuntimeValue → MemoryState →
  Interp (MemoryState × Array RuntimeValue))

/-- A handler of runtime events: a call event answered by a tree (which may raise VeIR's error and
UB events). -/
abbrev Handler := (a : CallIn) → FTree (CallA a)

/-- The handler of the externals `ext`: the external's outcome, lifted; `ub none` (the spin) for a
symbol without external, as VeIR's `interpretSym`. -/
def liftH (ext : Ext) : Handler := fun a =>
  match ext a.1 with
  | some e => liftI (e a.2.1 a.2.2)
  | none => liftI (.ub none)

/-- **The body of a call event with the runtime events left to the handler `X`**: the tree of the
function's body for a function of the module, the handler's tree otherwise. -/
def symBodyH (M : ModuleEnv ctx) (X : Handler) (a : CallIn) : FTree (CallA a) :=
  match M.functions[a.1]? with
  | some f => funT (ModuleEnv.funcOp f) a.2.1 a.2.2 f.2.1
  | none => X a

/-- **The handled tree of the call of `s`**: the knot of the bodies, the runtime events answered
by `X`. -/
def symTreeH (M : ModuleEnv ctx) (X : Handler) (s : ByteArray) (args : Array RuntimeValue)
    (mem : MemoryState) : BTree (MemoryState × Array RuntimeValue) :=
  CTree.mrec (symBodyH M X) (s, args, mem)

theorem symBodyH_liftH (M : ModuleEnv ctx) (ext : Ext) :
    symBodyH M (liftH ext) = symBody { M with externals := ext } := by
  funext a
  unfold symBodyH symBody liftH
  cases hf : M.functions[a.1]? <;> cases he : ext a.1 <;> simp only [hf, he] <;> rfl

/-- **The tree with the handler of the externals is the choice-tree tree** of the module with those
externals. -/
theorem symTreeH_liftH (M : ModuleEnv ctx) (ext : Ext) (s : ByteArray) (args : Array RuntimeValue)
    (mem : MemoryState) :
    symTreeH M (liftH ext) s args mem = symTree { M with externals := ext } s args mem := by
  unfold symTreeH symTree
  rw [symBodyH_liftH]

/-- **VeIR's run of the module with the externals `ext` is the outcome of the handled tree.** -/
theorem toOut_interpretSym_H (M : ModuleEnv ctx) (ext : Ext) (s : ByteArray)
    (args : Array RuntimeValue) (mem : MemoryState) :
    (interpretSym { M with externals := ext } s args mem).toOut =
      obs (symTreeH M (liftH ext) s args mem) := by
  rw [symTreeH_liftH]
  exact toOut_interpretSym _ _ _ _

/-- **The composition of the handlers**: one handler per service, the event of a symbol answered
by the handler of its service. -/
def dispatch (hs : RtSvc → Ext) : Ext := fun s => hs (rtSvc s) s

theorem liftH_dispatch (hs : RtSvc → Ext) (a : CallIn) :
    liftH (dispatch hs) a = liftH (hs (rtSvc a.1)) a := rfl

/-! ## The checked handler of a runtime function -/

/-- The clause of a runtime result: the results conform to the entry point's result type, and the
call keeps the symbol table and the bases and frames of the objects. -/
def RtClause (T : MTy → TypeAttr) (s : ByteArray) (m : MemoryState)
    (r : MemoryState × Array RuntimeValue) : Prop :=
  (∃ t, rtTy s = some t ∧ RsConform T t r.2) ∧ GPres m r.1

open Classical in
/-- **The runtime function `f` of the symbol `s`, checked against its clause**: a return that does
not meet `RtClause` is turned into `fail` (as the Lean-runtime model `rtCall` checks the results of the
runtime); the other outcomes are kept. -/
noncomputable def chkFn (T : MTy → TypeAttr) (s : ByteArray)
    (f : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue))
    (a : Array RuntimeValue) (m : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  match f a m with
  | .ok r => if RtClause T s m r then .ok r else .fail none
  | .fail op => .fail op
  | .ub op => .ub op

/-- **A return of a checked handler meets the clause.** -/
theorem chkFn_ok {T : MTy → TypeAttr} {s : ByteArray}
    {f : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)}
    {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : chkFn T s f a m = .ok r) : RtClause T s m r := by
  unfold chkFn at h
  cases hf : f a m with
  | «ok» r' =>
    rw [hf] at h
    by_cases hc : RtClause T s m r'
    · simp only [hc, ↓reduceIte, Interp.ok.injEq] at h
      subst h; exact hc
    · simp only [hc, ↓reduceIte] at h; cases h
  | fail op => rw [hf] at h; cases h
  | ub op => rw [hf] at h; cases h

/-- **Every "fails or returns …" specification of a runtime function holds of its checked
handler.** -/
theorem okOrFail_chkFn {T : MTy → TypeAttr} {s : ByteArray}
    {f : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)}
    {a : Array RuntimeValue} {m : MemoryState} {Q : MemoryState × Array RuntimeValue → Prop}
    (h : OkOrFail (f a m) Q) : OkOrFail (chkFn T s f a m) Q := by
  unfold chkFn
  rcases h with ⟨op, hop⟩ | ⟨r, hr, hq⟩
  · rw [hop]; exact .inl ⟨op, rfl⟩
  · rw [hr]
    by_cases hc : RtClause T s m r
    · simp only [hc, ↓reduceIte]; exact .inr ⟨r, rfl, hq⟩
    · simp only [hc, ↓reduceIte]; exact .inl ⟨none, rfl⟩

/-- **A runtime function that meets the clause is its checked handler.** -/
theorem chkFn_eq_of {T : MTy → TypeAttr} {s : ByteArray}
    {f : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)}
    {a : Array RuntimeValue} {m : MemoryState}
    (h : ∀ r, f a m = .ok r → RtClause T s m r) : chkFn T s f a m = f a m := by
  unfold chkFn
  cases hf : f a m with
  | «ok» r => simp only [h r hf, ↓reduceIte]
  | fail op => rfl
  | ub op => rfl

/-- The checked runtime functions of `E`. -/
noncomputable def chkExt (T : MTy → TypeAttr) (E : Ext) : Ext := fun s => (E s).map (chkFn T s)

/-- **The route's handlers**: allocation by VeIR's `pgAlloc`; release, the number entry points,
closure application, panic and every other symbol by the checked runtime function of `E` (closure
application is code of the module, so its handler is not reached on emitted modules). -/
noncomputable def rtExt (T : MTy → TypeAttr) (E : Ext) : Ext :=
  dispatch fun
    | .alloc => fun _ => some pgAlloc
    | _ => chkExt T E

theorem rtExt_alloc (T : MTy → TypeAttr) (E : Ext) : rtExt T E (sym "pg_alloc") = some pgAlloc := by
  simp [rtExt, dispatch, rtSvc_alloc]

theorem rtExt_ne_alloc (T : MTy → TypeAttr) (E : Ext) {s : ByteArray} (h : s ≠ sym "pg_alloc") :
    rtExt T E s = (E s).map (chkFn T s) := by
  unfold rtExt dispatch
  have := rtSvc_ne_alloc h
  generalize rtSvc s = v at this
  cases v <;> first | exact absurd rfl this | rfl

/-- **A return of the route's handlers at a symbol other than the allocator meets the clause.** -/
theorem rtExt_ok {T : MTy → TypeAttr} {E : Ext} {s : ByteArray} (h : s ≠ sym "pg_alloc")
    {g : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)}
    (hg : rtExt T E s = some g) {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (hr : g a m = .ok r) : RtClause T s m r := by
  rw [rtExt_ne_alloc T E h] at hg
  obtain ⟨f, -, rfl⟩ := Option.map_eq_some_iff.mp hg
  exact chkFn_ok hr

/-! ## The handlers' theorems for allocation and release -/

/-- **The allocation handler** (the runtime-contract allocator clause): on a 64-bit size, `pg_alloc`
runs out of memory, or returns a pointer to a fresh live heap object (the next object of the
memory) and keeps the symbol table and the bases and frames of the existing objects. -/
theorem pgAlloc_handler (m : MemoryState) (n : BitVec 64) :
    (∃ op, pgAlloc #[.int 64 (.val n)] m = .fail op) ∨
      ∃ m' p, pgAlloc #[.int 64 (.val n)] m = .ok (m', #[.addr (.val p)]) ∧ GPres m m' ∧
        ∃ o, m'.objects[m.objects.size]? = some o ∧ o.live = true ∧ o.frame = none ∧
          o.base = p.address := by
  have hdef : pgAlloc #[.int 64 (.val n)] m = (do
      let (m, p) ← m.alloc (UInt64.ofBitVec n) none
      return (m, #[RuntimeValue.addr (.val p)])) := rfl
  cases ha : m.alloc (UInt64.ofBitVec n) none with
  | fail op =>
    left
    exact ⟨op, by rw [hdef, ha]; rfl⟩
  | ub op =>
    exfalso
    revert ha; unfold MemoryState.alloc; intro ha
    by_cases hc : m.nextBase + (UInt64.ofBitVec n).toNat + 1 > 2 ^ 64 ∨
        m.nextBase + (UInt64.ofBitVec n).toNat + 1 > m.heapLimit <;>
      simp only [hc, ↓reduceIte] at ha <;> cases ha
  | ok r =>
    obtain ⟨m', p⟩ := r
    have hok : pgAlloc #[.int 64 (.val n)] m = .ok (m', #[.addr (.val p)]) := by
      rw [hdef, ha]; rfl
    obtain ⟨p', hp', o, ho⟩ := pgAlloc_spec hok
    simp only [Array.mk.injEq, List.cons.injEq, RuntimeValue.addr.injEq, LLVM.Ptr.val.injEq,
      and_true] at hp'
    subst hp'
    exact .inr ⟨m', p, hok, gpres_alloc ha, o, ho⟩

/-- **The release handler of the counted heap** (the owned-only `pg_free`): a return gives the argument
back, marks the object at the address dead, and keeps the symbol table and the bases and frames of
the objects. -/
theorem pgFree_handler {args : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h : pgFreeModel args m = .ok r) :
    r.2 = args ∧ GPres m r.1 ∧ ∃ p : Pointer, args = #[.addr (.val p)] ∧
      ∃ (i : Nat) (o : MemoryObject), m.objects[i]? = some o ∧ o.base = p.address ∧ r.1.objects[i]? = some { o with live := false } := by
  unfold pgFreeModel at h
  split at h
  · rename_i p hargs
    split at h
    · rename_i i hi
      cases h
      have hargs' : args = #[.addr (.val p)] := by
        cases args; simp_all
      obtain ⟨hlt, hpred, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      refine ⟨hargs'.symm, ⟨rfl, fun j o hj => ?_⟩, p, hargs', i, m.objects[i], by simp, ?_, ?_⟩
      · by_cases hij : i = j
        · subst hij
          refine ⟨{ o with live := false }, ?_, rfl, rfl⟩
          simp [Array.getElem?_modify, hj]
        · exact ⟨o, by simp [Array.getElem?_modify, hij, hj], rfl, rfl⟩
      · exact hpred.1.1.1
      · rw [Array.getElem?_modify]
        simp [hlt]
    · cases h
  · cases h

end PureVeir.RtHandlers
