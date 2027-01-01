module

public import PureVeir.WeakForm.Main
public import PureVeir.Proof.StartMem
public import PureVeir.Proof.SimCfgCases.CompleteGlobals
public import PureVeir.Proof.SrcCheckProg
public import PureVeir.Proof.MainProgClo
import all Veir.Interpreter.Memory

/-!
# Runs of the counted knot that are computed

`knotRC` does not compute, for two reasons: it answers by a limit (`rcLim`), and an indirect call finds the symbol of its pointer by a
search through a hash map whose hash function is opaque (`MemoryState.globalAt?`). `runC` computes: `n` levels of the knot, `j`
iterates at each level, a failure for each symbol outside the table, and an indirect call only to a symbol of the table.

`runC_le`: `runC` is below the knot on each memory with well-formed globals, in the order where a failure is below each result. So a
run of `runC` that is evaluated (`decide_cbv`) and succeeds is a run of the knot (`knotRC_of_runC`), for each program, table, runtime
and mode.

`runP` is the same for the knot without counts, `knotCall2`, whose guard is undecidable in general (`knotCall2_of_runP`).
`okThen` is the check on a sequence of runs, and `CW.box` the step of a client that holds one more box.

`startC_ok`: the memory with the given symbols, each with an object of its own, is well formed.
-/

@[expose] public section

namespace PureVeir.WeakForm

open Veir Veir.Data PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcMain.Free (NumM NumRt restRt knotRC)

/-! ## The order -/

/-- `x` is `fail none`, or it is `y`, and a result keeps the symbol table of `m` and the places of its objects. -/
def Lk {α : Type} (m : MemoryState) (μ : α → MemoryState) (x y : Interp α) : Prop :=
  x = .fail none ∨ (x = y ∧ ∀ r, x = .ok r → GPres m (μ r))

theorem Lk.bind {α β : Type} {m : MemoryState} {μ : α → MemoryState} {ν : β → MemoryState} {x y : Interp α}
    {f g : α → Interp β} (h : Lk m μ x y) (hf : ∀ a, GPres m (μ a) → Lk (μ a) ν (f a) (g a)) :
    Lk m ν (x >>= f) (y >>= g) := by
  rcases h with rfl | ⟨rfl, h⟩
  · exact .inl rfl
  · cases x with
    | ok a =>
      have ha := h a rfl
      rcases hf a ha with h1 | ⟨h1, h2⟩
      · exact .inl h1
      · exact .inr ⟨h1, fun r hr => ha.trans (h2 r hr)⟩
    | ub op => exact .inr ⟨rfl, fun _ h => nomatch h⟩
    | fail op => exact .inr ⟨rfl, fun _ h => nomatch h⟩

theorem Lk.of_eq {α : Type} {m : MemoryState} {μ : α → MemoryState} {x y : Interp α} (h : x = y)
    (hx : ∀ r, x = .ok r → GPres m (μ r)) : Lk m μ x y := .inr ⟨h, hx⟩

/-- The oracle `c` is below `d` on the memories with well-formed globals. -/
def OLk (c d : CallOracle) : Prop := ∀ s a m, GlobalsOK m → Lk m (·.1) (c s a m) (d s a m)

/-- The oracle that fails everywhere: the least one. -/
def failC : CallOracle := fun _ _ _ => .fail none

theorem failC_le (c : CallOracle) : OLk failC c := fun _ _ _ _ => .inl rfl

theorem OLk.trans {c d e : CallOracle} (h : OLk c d) (h' : OFLe d e) : OLk c e := fun s a m hm => by
  rcases h s a m hm with h1 | ⟨h1, h2⟩
  · exact .inl h1
  · rcases h' s a m with h3 | h3
    · exact .inl (h1.trans h3)
    · exact .inr ⟨h1.trans h3, h2⟩

/-! ## The operations, with indirect calls to the symbols of a list -/

variable (T : MTy → TypeAttr) (ss : List ByteArray) (c : CallOracle)

/-- `execOp`, where an indirect call finds the symbol of its pointer in the list `ss`. -/
def execOpC (o : MOp) (s : Regs × MemoryState) : Interp (Regs × MemoryState) :=
  match o with
  | .callInd r _ fp args =>
    match s.1 fp, args.mapM (fun a => s.1 a.1) with
    | some (.addr (.val q)), some vs =>
      match ss.find? (fun t => decide (s.2.pointerToGlobal t = some q)) with
      | some t => c t vs.toArray s.2 >>= fun x =>
        match x.2.toList with
        | [rv] => .ok (s.1.set r rv, x.1)
        | _ => .fail none
      | none => .fail none
    | _, _ => .fail none
  | o => execOp T c o s

def execOpsC : List MOp → Regs × MemoryState → Interp (Regs × MemoryState)
  | [], s => .ok s
  | o :: os, s => execOpC T ss c o s >>= execOpsC os

/-- `runFrom` over `execOpC`. -/
def runFromC (bs : List MBlock) : Nat → List MOp → MTerm → Regs → MemoryState → Interp (RuntimeValue × MemoryState)
  | 0, _, _, _, _ => .fail none
  | f + 1, ops, term, regs, m => execOpsC T ss c ops (regs, m) >>= fun s => termExit s.1 term >>= fun e =>
    match e with
    | .inl rv => .ok (rv, s.2)
    | .inr (l, args) =>
      match blockOf bs l, args.mapM (fun a => s.1 a.1) with
      | some b, some vs =>
        match bindInto s.1 b.args vs with
        | some regs' => runFromC bs f b.ops.toList b.term regs' s.2
        | none => .fail none
      | _, _ => .fail none

/-- `runFuncCFG` over `execOpC`. -/
def runFnC (fuel : Nat) (fn : MFunc) (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match fn.blocks with
  | b :: _ =>
    match bindArgs b.args args.toList with
    | some regs => runFromC T ss c fn.blocks fuel b.ops.toList b.term regs { m with depth := m.depth + 1 } >>= fun x =>
      .ok (x.2.popFrame m.depth, #[x.1])
    | none => .fail none
  | [] => .fail none

variable {T ss c} {d : CallOracle}

theorem execOpC_le (h : OLk c d) (o : MOp) (regs : Regs) {m : MemoryState} (hm : GlobalsOK m) :
    Lk m (·.2) (execOpC T ss c o (regs, m)) (execOp T d o (regs, m)) := by
  have key : execOpC T ss c o (regs, m) = execOp T failC o (regs, m) → execOp T failC o (regs, m) = execOp T d o (regs, m) →
      Lk m (·.2) (execOpC T ss c o (regs, m)) (execOp T d o (regs, m)) := fun h1 h2 =>
    .of_eq (h1.trans h2) fun r hr => execOp_gpres (T := T) (c := failC) (fun _ _ _ _ h => nomatch h) o regs m r.1 r.2 (h1.symm.trans hr)
  cases o with
  | call r t f args =>
    simp only [execOpC, execOp]
    split
    · refine Lk.bind (h _ _ _ hm) fun x _ => ?_
      refine .of_eq rfl fun r hr => ?_
      split at hr <;> cases hr
      exact GPres.refl _
    · exact .inl rfl
  | callInd r t fp args =>
    simp only [execOpC, execOp]
    split
    · split
      · rename_i h1 h2 _ t ht
        have hq := List.find?_some ht
        simp only [h1, h2, globalAt_of_globalsOK hm (of_decide_eq_true hq)]
        refine Lk.bind (h _ _ _ hm) fun x _ => ?_
        refine .of_eq rfl fun r hr => ?_
        split at hr <;> cases hr
        exact GPres.refl _
      · exact .inl rfl
    · exact .inl rfl
  | const _ ty _ => cases ty <;> exact key rfl rfl
  | binop _ _ ty _ _ => cases ty <;> exact key rfl rfl
  | icmp _ _ ty _ _ => cases ty <;> exact key rfl rfl
  | _ => exact key rfl rfl

theorem execOpsC_le (h : OLk c d) : ∀ (os : List MOp) (s : Regs × MemoryState), GlobalsOK s.2 →
    Lk s.2 (·.2) (execOpsC T ss c os s) (execOps T d os s)
  | [], s, _ => .of_eq rfl fun r hr => by cases hr; exact GPres.refl _
  | o :: os, (regs, m), hm => by
    rw [execOps_cons]
    exact Lk.bind (execOpC_le h o regs hm) fun s' hs => execOpsC_le h os s' (globalsOK_of_gpres hm hs)

theorem runFromC_le (h : OLk c d) (bs : List MBlock) : ∀ (f : Nat) (ops : List MOp) (term : MTerm) (regs : Regs)
    (m : MemoryState), GlobalsOK m → Lk m (·.2) (runFromC T ss c bs f ops term regs m) (runFrom T d bs f ops term regs m)
  | 0, _, _, _, _, _ => .inl rfl
  | f + 1, ops, term, regs, m, hm => by
    rw [runFrom_succ, runFromC]
    refine Lk.bind (execOpsC_le h ops (regs, m) hm) fun s hs => ?_
    refine Lk.bind (μ := fun _ => s.2) (.of_eq rfl fun _ _ => GPres.refl _) fun e _ => ?_
    split
    · exact .of_eq rfl fun r hr => by cases hr; exact GPres.refl _
    · split
      · rename_i h1 h2
        split
        · rename_i h3
          simp only [h1, h2, h3]
          exact runFromC_le h bs f _ _ _ _ (globalsOK_of_gpres hm hs)
        · exact .inl rfl
      · exact .inl rfl

theorem runFnC_le (h : OLk c d) (fuel : Nat) (fn : MFunc) (a : Array RuntimeValue) {m : MemoryState} (hm : GlobalsOK m) :
    Lk m (·.1) (runFnC T ss c fuel fn a m) (runFuncCFG T d fuel fn a m) := by
  unfold runFnC runFuncCFG
  split
  · rename_i hb
    split
    · rename_i hr
      simp only [hb, hr]
      refine Lk.bind (μ := fun x : RuntimeValue × MemoryState => x.2) ?_ fun x _ => ?_
      rotate_left
      · refine .of_eq rfl fun r hr => ?_
        cases hr; exact gpres_popFrame _ _
      rcases runFromC_le h _ fuel _ _ _ { m with depth := m.depth + 1 } (globalsOK_of_gpres hm (gpres_depth m _)) with h1 | ⟨h1, h2⟩
      · exact .inl h1
      · exact .inr ⟨h1, fun r hr => (gpres_depth m _).trans (h2 r hr)⟩
    · exact .inl rfl
  · exact .inl rfl

theorem pgAlloc_gpres (a : Array RuntimeValue) (m : MemoryState) (r : MemoryState × Array RuntimeValue)
    (h : pgAlloc a m = .ok r) : GPres m r.1 := by
  unfold pgAlloc at h
  split at h
  · obtain ⟨⟨m1, p⟩, ha, h⟩ := Interp.bind_eq_ok h
    cases h; exact gpres_alloc ha
  · cases h
  · cases h

theorem pgFree_gpres (a : Array RuntimeValue) (m : MemoryState) (r : MemoryState × Array RuntimeValue)
    (h : pgFreeModel a m = .ok r) : GPres m r.1 := by
  unfold pgFreeModel at h
  split at h
  · split at h
    · rename_i i _
      cases h
      refine ⟨rfl, fun j o ho => ?_⟩
      simp only [Array.getElem?_modify, ho]
      split
      · exact ⟨_, rfl, rfl, rfl⟩
      · exact ⟨_, rfl, rfl, rfl⟩
    · cases h
  · cases h

/-! ## The knot -/

section
variable [NumM]

/-- One call of `runC`: the runtime of the counts runs with the oracle `c`, the functions of the table with the oracle `d`, and `e`
    answers the other symbols. -/
def stepC (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) (e c d : CallOracle) : CallOracle := fun s a m =>
  if s = sym "pg_inc" then runFnC T [] c (fi + 4) incFnLit a m
  else if s = sym "pg_dec" then runFnC T [] c (fi + 6) RcMain.Free.decM a m
  else if s = sym "pg_free" then pgFreeModel a m
  else if s = sym "pg_alloc" then pgAlloc a m
  else match fns.find? (fun q => q.1 == s) with
    | some q => runFnC T (fns.map (·.1)) d q.2.1 q.2.2 a m
    | none => e s a m

/-- `j` nested calls of `pg_dec` and `pg_inc`, over the functions of the table with the oracle `d`. -/
def iterC (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) (e d : CallOracle) : Nat → CallOracle
  | 0 => failC
  | j + 1 => stepC T fi fns e (iterC T fi fns e d j) d

/-- **`n` nested calls of functions of the table, with `j` nested calls of the runtime of the counts at each level.** `e` answers the
    symbols outside the table: `failC`, or a part of the number runtime that computes (`numC`). It computes if `e` does. -/
def runC (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) (e : CallOracle) (j : Nat) : Nat → CallOracle
  | 0 => failC
  | n + 1 => iterC T fi fns e (runC T fi fns e j n) j

variable {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {e : CallOracle}

/-- The iterates are below the iterates of the knot over an oracle `E` that answers the functions of the table with `d'`. -/
theorem iterC_le {d' E : CallOracle} (h : OLk d d')
    (hE : ∀ s q, fns.find? (fun q => q.1 == s) = some q → ∀ a m, E s a m = runFuncCFG T d' q.2.1 q.2.2 a m)
    (hN : ∀ s, fns.find? (fun q => q.1 == s) = none → ∀ a m, GlobalsOK m → Lk m (·.1) (e s a m) (E s a m)) :
    ∀ j, OLk (iterC T fi fns e d j) (RcMain.Free.rcChain T fi [] E j)
  | 0 => failC_le _
  | j + 1 => fun s a m hm => by
    have ih := iterC_le h hE hN j
    show Lk m _ (stepC T fi fns e _ d s a m) (RcMain.Free.rcF T fi [] E _ s a m)
    simp only [stepC, RcMain.Free.rcF, List.find?_nil]
    split
    · exact runFnC_le ih _ _ _ hm
    split
    · exact runFnC_le ih _ _ _ hm
    split
    · exact .of_eq rfl (pgFree_gpres a m)
    split
    · exact .of_eq rfl (pgAlloc_gpres a m)
    split
    · rename_i q hq; rw [hE s q hq]; exact runFnC_le h _ _ _ hm
    · rename_i hq; exact hN s hq a m hm

/-- **`runC` is below the knot**, if `e` is below the runtime. -/
theorem runC_le [NumRt] (he : OLk e (restRt NumRt.rt)) (j : Nat) : ∀ n, OLk (runC T fi fns e j n) (knotRC T fi fns n)
  | 0 => failC_le _
  | n + 1 => by
    show OLk _ (RcMain.Free.rcLim T fi [] _)
    refine OLk.trans (iterC_le (runC_le he j n) (fun s q hq a m => ?_) (fun s hq a m hm => ?_) j) (RcMain.Free.rcChain_le_lim j)
    · simp only [hq]
    · simp only [hq]; exact he s a m hm

/-- **A computed run that succeeds is a run of the knot.** -/
theorem knotRC_of_runC [NumRt] (he : OLk e (restRt NumRt.rt)) {j n : Nat} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    (hm : GlobalsOK m) {r : MemoryState × Array RuntimeValue} (h : runC T fi fns e j n s a m = .ok r) :
    knotRC T fi fns n s a m = .ok r ∧ GlobalsOK r.1 := by
  rcases runC_le (T := T) (fi := fi) (fns := fns) he j n s a m hm with h1 | ⟨h1, h2⟩
  · rw [h] at h1; cases h1
  · exact ⟨by rw [← h1, h], globalsOK_of_gpres hm (h2 r h)⟩
end

/-! ## The knot without counts -/

/-- `applyOneBody`, where the code pointer finds its symbol in the list `ss`. -/
def applyBodyC (ss : List ByteArray) (call : CallOracle) (ty16 tyPtr : TypeAttr) (c x : Pointer) (m : MemoryState) :
    Interp (MemoryState × RuntimeValue) := do
  let .int 16 (.val ar) ← m.llvmLoad (ptrAt (c.address.toNat + cloArityOff)) ty16 | .ub none
  let .int 16 (.val nf) ← m.llvmLoad (ptrAt (c.address.toNat + cloNumFixedOff)) ty16 | .ub none
  if nf.toNat + 1 < ar.toNat then
    let (m, d) ← m.alloc (UInt64.ofNat (cloObjOff nf.toNat + 8)) none
    let m ← m.memcpy d c (cloObjOff nf.toNat)
    let m ← m.llvmStore (ptrAt (d.address.toNat + cloNumFixedOff)) (.int 16 (.val (BitVec.ofNat 16 (nf.toNat + 1))))
    let m ← m.llvmStore (ptrAt (d.address.toNat + cloObjOff nf.toNat)) (.addr (.val x))
    return (m, .addr (.val d))
  else
    let (m, arr) ← m.alloc (UInt64.ofNat (8 * ar.toNat)) (some m.depth)
    let m ← m.memcpy arr (ptrAt (c.address.toNat + cloObjOff 0)) (8 * nf.toNat)
    let m ← m.llvmStore (ptrAt (arr.address.toNat + 8 * nf.toNat)) (.addr (.val x))
    let .addr (.val fp) ← m.llvmLoad (ptrAt (c.address.toNat + cloFunOff)) tyPtr | .ub none
    let some s := ss.find? (fun t => decide (m.pointerToGlobal t = some fp)) | .fail none
    let (m, rs) ← call s #[.addr (.val arr)] m
    let [r] := rs.toList | .fail none
    return (m, r)

/-- `applyOneFn` over `applyBodyC`. -/
def applyC (ss : List ByteArray) (call : CallOracle) (ty16 tyPtr : TypeAttr) (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val c), .addr (.val x)] => do
    let (m', r) ← applyBodyC ss call ty16 tyPtr c x { m with depth := m.depth + 1 }
    return (m'.popFrame m.depth, #[r])
  | _ => .fail none

theorem applyBodyC_le (h : OLk c d) (ty16 tyPtr : TypeAttr) (p x : Pointer) {m : MemoryState} (hm : GlobalsOK m) :
    Lk m (·.1) (applyBodyC ss c ty16 tyPtr p x m) (applyOneBody d ty16 tyPtr p x m) := by
  have read : ∀ {α : Type} (m : MemoryState) (x : Interp α), Lk m (fun _ => m) x x := fun m _ => .of_eq rfl fun _ _ => GPres.refl m
  have ub : ∀ {α : Type} {m : MemoryState} {μ : α → MemoryState}, Lk m μ (.ub none) (.ub none) := .of_eq rfl fun _ h => nomatch h
  have al : ∀ (m : MemoryState) n fr, Lk m (·.1) (m.alloc n fr) (m.alloc n fr) := fun m _ _ => .of_eq rfl fun _ h => gpres_alloc h
  have st : ∀ (m : MemoryState) p v, Lk m id (m.llvmStore p v) (m.llvmStore p v) := fun m _ _ => .of_eq rfl fun _ h => gpres_store h
  have cp : ∀ (m : MemoryState) p q n, Lk m id (m.memcpy p q n) (m.memcpy p q n) := fun m _ _ _ => .of_eq rfl fun _ h => gpres_memcpy h
  unfold applyBodyC applyOneBody
  refine Lk.bind (read m _) fun v _ => ?_
  split
  · dsimp only
    refine Lk.bind (read m _) fun v _ => ?_
    split
    · change Lk m _ (ite _ _ _) (ite _ _ _)
      split
      · refine Lk.bind (al _ _ _) fun ⟨m1, d⟩ _ => ?_
        refine Lk.bind (cp _ _ _ _) fun m2 _ => ?_
        refine Lk.bind (st _ _ _) fun m3 _ => ?_
        refine Lk.bind (st _ _ _) fun m4 _ => ?_
        exact .of_eq rfl fun r hr => by cases hr; exact GPres.refl _
      · refine Lk.bind (al _ _ _) fun ⟨m1, d⟩ g1 => ?_
        refine Lk.bind (cp _ _ _ _) fun m2 g2 => ?_
        refine Lk.bind (st _ _ _) fun m3 g3 => ?_
        have hm3 : GlobalsOK m3 := globalsOK_of_gpres (globalsOK_of_gpres (globalsOK_of_gpres hm g1) g2) g3
        refine Lk.bind (read m3 _) fun v _ => ?_
        split
        · split
          · rename_i t ht
            have hq := List.find?_some ht
            simp only [globalAt_of_globalsOK hm3 (of_decide_eq_true hq)]
            refine Lk.bind (h _ _ _ hm3) fun ⟨m4, rs⟩ _ => ?_
            refine .of_eq rfl fun r hr => ?_
            split at hr <;> cases hr
            exact GPres.refl _
          · exact .inl rfl
        · rename_i hn
          split
          · exact (hn _ rfl).elim
          · exact ub
    · rename_i hn
      split
      · exact (hn _ rfl).elim
      · exact ub
  · rename_i hn
    split
    · exact (hn _ rfl).elim
    · exact ub

theorem applyC_le (h : OLk c d) (ty16 tyPtr : TypeAttr) (a : Array RuntimeValue) {m : MemoryState} (hm : GlobalsOK m) :
    Lk m (·.1) (applyC ss c ty16 tyPtr a m) (applyOneFn d ty16 tyPtr a m) := by
  unfold applyC applyOneFn
  split
  · rename_i p x ha
    simp only [ha]
    refine Lk.bind (μ := fun x : MemoryState × RuntimeValue => x.1) ?_ fun ⟨m1, r⟩ _ => ?_
    · rcases applyBodyC_le (ss := ss) h ty16 tyPtr p x (m := { m with depth := m.depth + 1 })
        (globalsOK_of_gpres hm (gpres_depth m _)) with h1 | ⟨h1, h2⟩
      · exact .inl h1
      · exact .inr ⟨h1, fun r hr => (gpres_depth m _).trans (h2 r hr)⟩
    · refine .of_eq rfl fun r hr => ?_
      cases hr; exact gpres_popFrame _ _
  · exact .inl rfl

/-- The arguments are as many as the parameters, and of their types. -/
def fitB : List RuntimeValue → List MTy → Bool
  | [], [] => true
  | .addr _ :: vs, .ptr :: ts => fitB vs ts
  | .int w _ :: vs, .i w' :: ts => decide (w = w') && fitB vs ts
  | _, _ => false

theorem fitB_sound (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hT : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩) : ∀ {vs : List RuntimeValue} {ts : List MTy},
    fitB vs ts = true → vs.length = ts.length ∧
      ∀ j (h1 : j < vs.length) (h2 : j < ts.length), (vs[j]).Conforms (T ts[j]) := by
  intro vs ts h
  induction vs generalizing ts with
  | nil => cases ts with
    | nil => exact ⟨rfl, fun j h1 => absurd h1 (Nat.not_lt_zero j)⟩
    | cons _ _ => cases h
  | cons v vs ih =>
    have step : ∀ {t ts}, v.Conforms (T t) → fitB vs ts = true → (v :: vs).length = (t :: ts).length ∧
        ∀ j (h1 : j < (v :: vs).length) (h2 : j < (t :: ts).length), ((v :: vs)[j]).Conforms (T (t :: ts)[j]) := fun hv h =>
      ⟨congrArg (· + 1) (ih h).1, fun j h1 h2 => by
        cases j with
        | zero => exact hv
        | succ j => exact (ih h).2 j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)⟩
    cases ts with
    | nil => cases v <;> cases h
    | cons t ts =>
      cases v with
      | addr p => cases t with
        | ptr =>
          obtain ⟨pa, hp⟩ := hTp
          refine step ?_ h
          generalize T .ptr = t at hp ⊢
          obtain ⟨_, _⟩ := t
          subst hp; trivial
        | i w => cases h
      | int w x => cases t with
        | ptr => cases h
        | i w' =>
          simp only [fitB, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨rfl, h⟩ := h
          obtain ⟨sg, hs⟩ := hT w
          refine step ?_ h
          generalize T (.i w) = t at hs ⊢
          obtain ⟨_, _⟩ := t
          subst hs; exact rfl
      | _ => cases t <;> cases h

/-- **`knotCall2` as a function that computes**: the check of the types of the arguments in place of its guard. -/
def runP (T : MTy → TypeAttr) (fns : List MFunc) : Nat → CallOracle
  | 0 => fun s a m => if s = sym "pg_alloc" then pgAlloc a m else .fail none
  | k + 1 => fun s a m =>
    if s = sym "pg_alloc" then pgAlloc a m
    else if s = sym "pg_apply_1" then applyC (fns.map fun fn => sym fn.name) (runP T fns k) (T (.i 16)) (T .ptr) a m
    else match fns.find? (fun fn => sym fn.name == s) with
      | some fn => if fitB a.toList fn.params then runFnC T (fns.map fun fn => sym fn.name) (runP T fns k) k fn a m else .fail none
      | none => .fail none

/-- **`runP` is below the knot without counts**, with its guard, for a program that passes the check `srcProgB`. -/
theorem runP_le (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hT : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    {ds : List (Lean.Compiler.LCNF.Decl .impure)} (hsrc : srcProgB ds = true) (widths : List ((Lean.Name × Nat) × Nat))
    (fns : List MFunc) : ∀ k, OLk (runP T fns k) (knotCall2 T (rtOf ds widths) (IProg.ofDecls ds) fns k)
  | 0 => fun s a m _ => by
    simp only [runP, knotCall2]
    split
    · exact .of_eq rfl (pgAlloc_gpres a m)
    · exact .inl rfl
  | k + 1 => fun s a m hm => by
    have ih := runP_le hTp hT hsrc widths fns k
    simp only [runP, knotCall2]
    split
    · exact .of_eq rfl (pgAlloc_gpres a m)
    split
    · exact applyC_le ih _ _ _ hm
    split
    · rename_i fn hfn
      split
      · rename_i hf
        obtain ⟨h1, h2⟩ := fitB_sound hTp hT hf
        have hg : CallGuard T (rtOf ds widths) (IProg.ofDecls ds) fn s a m := (callGuard_iff hsrc fn s a m).mpr
          ⟨hm, by simpa using h1, fun j h3 h4 => by rw [← Array.getElem_toList]; exact h2 j (by simpa using h3) h4⟩
        simp only [hfn, hg, ite_true]
        exact runFnC_le ih _ _ _ hm
      · exact .inl rfl
    · exact .inl rfl

/-- **A computed run that succeeds is a run of the knot without counts.** -/
theorem knotCall2_of_runP (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hT : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    {ds : List (Lean.Compiler.LCNF.Decl .impure)} (hsrc : srcProgB ds = true) (widths : List ((Lean.Name × Nat) × Nat))
    {fns : List MFunc} {k : Nat} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState} (hm : GlobalsOK m)
    {r : MemoryState × Array RuntimeValue} (h : runP T fns k s a m = .ok r) :
    knotCall2 T (rtOf ds widths) (IProg.ofDecls ds) fns k s a m = .ok r ∧ GlobalsOK r.1 := by
  rcases runP_le hTp hT hsrc widths fns k s a m hm with h1 | ⟨h1, h2⟩
  · rw [h] at h1; cases h1
  · exact ⟨by rw [← h1, h], globalsOK_of_gpres hm (h2 r h)⟩

/-! ## A check on a sequence of runs -/

/-- The run returns the pointer with the address `a`, and `f` holds for its memory. A check to evaluate: `f` can be the next run. -/
def okThen (x : Interp (MemoryState × Array RuntimeValue)) (a : Nat) (f : MemoryState → Bool) : Bool :=
  match x with
  | .ok r => (match r.2.toList with
    | [.addr (.val p)] => p.address.toNat == a
    | _ => false) && f r.1
  | _ => false

theorem okThen_sound {x : Interp (MemoryState × Array RuntimeValue)} {a : Nat} {f : MemoryState → Bool}
    (h : okThen x a f = true) : ∃ m, x = .ok (m, #[.addr (.val ⟨UInt64.ofNat a⟩)]) ∧ f m = true := by
  unfold okThen at h
  split at h
  · rename_i r
    obtain ⟨m, rs⟩ := r
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    · rename_i p hp
      refine ⟨m, ?_, h2⟩
      have hrs : rs = #[.addr (.val p)] := by
        apply Array.toList_inj.mp; exact hp
      have ha : p.address.toNat = a := by simpa using h1
      subst ha
      rw [hrs, UInt64.ofNat_toNat]
    · cases h1
  · cases h

/-! ## A client with counts that builds a boxed argument -/

/-- **A client can add a reference to a box** `x`: it is no object, so the memory and its view are the same, and the reference uses one
    of the room. -/
theorem CW.box [NumM] [RcMain.Free.LiveB](w : CW) {c x k : Nat} {Tx : List Nat} (hT : w.T = c :: Tx)
    (hb : w.b = k + 1) (hx : x % 2 = 1) :
    ∃ w' : CW, w'.m = w.m ∧ w'.view = w.view ∧ w'.T = c :: x :: Tx ∧ w'.b = k := by
  obtain ⟨v, m, T, b, U, G, D, hv, hinv, hgl, hch, hcl, hbd⟩ := w
  simp only at hT hb
  subst hT hb
  refine ⟨⟨v, m, c :: x :: Tx, k, U, G, D, hv, hinv, hgl, (hch.cons_odd hx).perm (.swap c x Tx), fun p hp => ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
  · simp only [List.cons_append, List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact hcl _ (by simp)
    · exact .inl hx
    · exact hcl p (List.mem_cons_of_mem _ hp)
  · simp only [RcMain.Free.total, List.length_cons] at hbd ⊢; omega

/-! ## A start memory -/

/-- The empty memory with the symbols `ss`, as `MemoryState.ofModule` has those of the functions, and the heap limit `l`. -/
def startC (ss : List ByteArray) (l : Nat) : MemoryState :=
  ss.foldl (fun m s => m.addSymbol s 0) { MemoryState.empty with heapLimit := l }

theorem startC_ok (ss : List ByteArray) (l : Nat) (hb : (startC ss l).nextBase < 2 ^ 64) :
    HeapInv (startC ss l) ∧ GlobalsOK (startC ss l) := by
  obtain ⟨hfr, h0, har, hord, hgl, hinj⟩ : SymInv (startC ss l) := foldl_keys_symInv ss _ (symInv_empty l) hb
  generalize startC ss l = m at hb hfr h0 har hord hgl hinj
  have harena : 0 < MemoryState.arenaSize.toNat := by decide
  refine ⟨⟨fun s i hs => (hgl s i hs).2, fun o ho => ⟨?_, fun hs => ?_⟩⟩, ⟨fun s i hs => ?_, ?_⟩⟩
  · have := nextBase_gt ho; omega
  · obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ho
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · rw [Array.getElem?_eq_getElem hi] at h0
      rw [Option.some.inj h0] at hs; simp at hs
    · have := har i _ hi1 (Array.getElem?_eq_getElem hi); omega
  · obtain ⟨h1, h2⟩ := hgl s i hs
    exact ⟨_, Array.getElem?_eq_getElem h2, hfr i _ (Array.getElem?_eq_getElem h2)⟩
  · intro s i o s' i' o' hs ho hs' ho' hb'
    have hii : i = i' := by
      have h1 := (hgl s i hs).1
      have h2 := (hgl s' i' hs').1
      rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
      · have := hord i i' o o' h1 hlt ho ho'; rw [hb'] at this; omega
      · exact heq
      · have := hord i' i o' o h2 hgt ho' ho; rw [hb'] at this; omega
    subst hii
    exact hinj s s' i hs hs'

end PureVeir.WeakForm
