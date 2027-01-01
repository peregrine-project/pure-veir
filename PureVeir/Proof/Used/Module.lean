module

public import PureVeir.Proof.Used.Iso
public import PureVeir.Proof.StartMem
import all Veir.Interpreter.Basic
import all Veir.Interpreter.Calls
import all Veir.Interpreter.Memory
import all Veir.Interpreter.VariableState
import all Veir.Dialects.LLVM.Module

/-!
# A module and the part of it that a run can reach

`M` is the environment of the whole module, `M'` that of a part of it, in another context (each text is parsed by
itself). `usedB K n M M'` computes that the names `K` are closed: each function of `M` with a name in `K` is in `M'`
with the same body, and its direct calls name symbols of `K`. Nothing is asked of the functions outside `K`.

A call through a pointer calls the symbol of the pointer in the table of the memory. The run never changes this table, so
the condition for these calls is one on the start memory: its global symbols lie in `K` (`GIn K m`). The memory of the
part `M'` meets it if `M'` has only functions with names in `K` (`gin_ofModule`, `onlyB`). The closures of the emitted code
hold such pointers.

* `used_run`: runs of `M` and `M'` from a symbol of `K` have the same outcome: the same memory and results, or both
  fail, or both have undefined behaviour, or neither ends. Only the pointer of the operation to blame differs.
* `used_ok`: the direction that the end theorems need. The externals of `M` may be below those of `M'`.
-/

@[expose] public section

namespace PureVeir.Proof.Used

open Veir Veir.Data PureVeir.Proof Lean.Order

variable {ctx ctx' : WfIRContext OpCode} {K : List ByteArray}

/-! ## The runs of a function -/

theorem cfg_ole {f : Bool} {g g' : CallOracle} (hg : OrLe f K g g') {L : List (ValuePtr × ValuePtr)}
    {B : List (BlockPtr × BlockPtr)} (hL : Vals ctx ctx' L) {n : Nat}
    (hB : ∀ p ∈ B, blockSameB ctx ctx' K L B n p.1 p.2 = true) :
    ∀ (b : BlockPtr) (vs : Array RuntimeValue) (s : InterpreterState ctx) (h : b.InBounds ctx.raw) (b' : BlockPtr)
      (s' : InterpreterState ctx') (h' : b'.InBounds ctx'.raw), (b, b') ∈ B → StRel K L s s' →
      OLe f (OutRel Eq K L) (interpretBlockCFG b vs s h (some g)) (interpretBlockCFG b' vs s' h' (some g')) := by
  refine interpretBlockCFG.fixpoint_induct (some g)
    (fun F => ∀ b vs s h (b' : BlockPtr) (s' : InterpreterState ctx') (h' : b'.InBounds ctx'.raw), (b, b') ∈ B →
      StRel K L s s' → OLe f (OutRel Eq K L) (F b vs s h) (interpretBlockCFG b' vs s' h' (some g'))) ?_ ?_
  · refine admissible_pi_apply (β := fun b => Array RuntimeValue → InterpreterState ctx →
        b.InBounds ctx.raw → Interp (InterpreterState ctx × Array RuntimeValue))
      (fun b fb => ∀ vs s h (b' : BlockPtr) (s' : InterpreterState ctx') (h' : b'.InBounds ctx'.raw), (b, b') ∈ B →
        StRel K L s s' → OLe f (OutRel Eq K L) (fb vs s h) (interpretBlockCFG b' vs s' h' (some g'))) fun b => ?_
    refine admissible_pi_apply (β := fun _ => InterpreterState ctx →
        b.InBounds ctx.raw → Interp (InterpreterState ctx × Array RuntimeValue))
      (fun vs fv => ∀ s h (b' : BlockPtr) (s' : InterpreterState ctx') (h' : b'.InBounds ctx'.raw), (b, b') ∈ B →
        StRel K L s s' → OLe f (OutRel Eq K L) (fv s h) (interpretBlockCFG b' vs s' h' (some g'))) fun vs => ?_
    refine admissible_pi_apply (β := fun _ => b.InBounds ctx.raw → Interp (InterpreterState ctx × Array RuntimeValue))
      (fun s fs => ∀ h (b' : BlockPtr) (s' : InterpreterState ctx') (h' : b'.InBounds ctx'.raw), (b, b') ∈ B →
        StRel K L s s' → OLe f (OutRel Eq K L) (fs h) (interpretBlockCFG b' vs s' h' (some g'))) fun s => ?_
    refine admissible_pi_apply (β := fun _ => Interp (InterpreterState ctx × Array RuntimeValue))
      (fun h fh => ∀ (b' : BlockPtr) (s' : InterpreterState ctx') (h' : b'.InBounds ctx'.raw), (b, b') ∈ B →
        StRel K L s s' → OLe f (OutRel Eq K L) fh (interpretBlockCFG b' vs s' h' (some g'))) fun h => ?_
    exact Interp.admissible_of_ub _ fun _ _ _ _ _ => trivial
  · intro F ih b vs s h b' s' h' hb hs
    rw [interpretBlockCFG.eq_1 (call := some g')]
    have hbl := block_ole hg hL (hB _ hb) h h' vs hs
    dsimp only at hbl ⊢
    revert hbl
    generalize interpretBlock b vs s h (some g) = x
    intro hbl
    cases x with
    | fail e => exact fun hf => by obtain ⟨o, e'⟩ := hbl hf; rw [e']; exact ⟨_, rfl⟩
    | ub e =>
      cases e with
      | none => trivial
      | some e => exact fun hf => by obtain ⟨o, e'⟩ := hbl hf; rw [e']; exact ⟨_, rfl⟩
    | ok r =>
      obtain ⟨t, a⟩ := r
      obtain ⟨⟨t', a'⟩, e', ht, ha⟩ := hbl
      rw [e']
      cases a with
      | «return» rs =>
        cases a' with
        | «return» rs' => cases (show rs = rs' from ha); exact OLe.ok ⟨ht, rfl⟩
        | branch _ _ => exact ha.elim
      | branch rs c =>
        cases a' with
        | «return» _ => exact ha.elim
        | branch rs' c' =>
          obtain ⟨h1, hc⟩ : rs = rs' ∧ (c, c') ∈ B := ha
          subst h1
          have hi := hB _ hc
          simp only [blockSameB, Bool.and_eq_true, decide_eq_true_eq] at hi
          dsimp only
          rw [dite_eq_left hi.1.1.1.1, dite_eq_left hi.1.1.1.2]
          exact ih _ _ _ _ _ _ _ hc ht

theorem gin_of_globals {m m' : MemoryState} (h : GIn K m) (hg : m'.globals = m.globals) : GIn K m' :=
  fun s hs => h s (by rw [← hg]; exact hs)

/-- **The same function in two modules**: the same runs, with oracles that agree on `K`. -/
theorem funcSame_run {f : Bool} {g g' : CallOracle} (hg : OrLe f K g g') {n : Nat} {L : List (ValuePtr × ValuePtr)}
    {B : List (BlockPtr × BlockPtr)} {q : Fn ctx} {q' : Fn ctx'} (h : funcSameLB K n L B q q' = true)
    (a : Array RuntimeValue) {m : MemoryState} (hm : GIn K m) :
    OLe f (fun r r' => r = r' ∧ GIn K r.1) (interpretFunction (ModuleEnv.funcOp q) a m q.2.1 (some g))
      (interpretFunction (ModuleEnv.funcOp q') a m q'.2.1 (some g')) := by
  simp only [funcSameLB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hL := valsB_sound h1
  unfold interpretFunction
  rw [dite_eq_right (by rw [h3]; decide), dite_eq_right (by rw [h4]; decide)]
  refine OLe.bind (R := OutRel (ctx := ctx) (ctx' := ctx') Eq K L) ?_ ?_
  · unfold interpretRegion
    split at h5
    · rename_i b b' e e'
      split
      · rename_i e1
        rw [← RegionPtr.getFirstBlock!_eq_getFirstBlock, ← FunctionOp.getFunctionBody!_eq_getFunctionBody, e] at e1
        cases e1
      · rename_i c e1
        rw [← RegionPtr.getFirstBlock!_eq_getFirstBlock, ← FunctionOp.getFunctionBody!_eq_getFunctionBody, e] at e1
        cases e1
        split
        · rename_i e2
          rw [← RegionPtr.getFirstBlock!_eq_getFirstBlock, ← FunctionOp.getFunctionBody!_eq_getFunctionBody, e'] at e2
          cases e2
        · rename_i c' e2
          rw [← RegionPtr.getFirstBlock!_eq_getFirstBlock, ← FunctionOp.getFunctionBody!_eq_getFunctionBody, e'] at e2
          cases e2
          refine cfg_ole hg hL h2 _ _ _ _ _ _ _ (of_decide_eq_true h5) ⟨fun x y _ => ?_, rfl, gin_of_globals hm rfl⟩
          simp [VariableState.getVar?, VariableState.empty]
    · cases h5
  · rintro ⟨s, rs⟩ ⟨s', rs'⟩ ⟨hs, e⟩
    cases (show rs = rs' from e)
    exact OLe.ok ⟨congrArg (fun x : MemoryState => (x.popFrame m.depth, rs)) hs.mem.symm, gin_of_globals hs.glob rfl⟩

/-! ## The runs of a module -/

/-- The external functions of a module as an oracle. -/
def extO (M : ModuleEnv ctx) : CallOracle := fun s a m =>
  match M.externals s with
  | some g => g a m
  | none => .ub none

/-- The externals of `M` with names in `K` are related to those of `M'`, and add no global symbol outside `K`. -/
def ExtLe (f : Bool) (K : List ByteArray) (M : ModuleEnv ctx) (M' : ModuleEnv ctx') : Prop :=
  ∀ s ∈ K, M.functions[s]? = none → ∀ a m, GIn K m →
    OLe f (fun r r' => r = r' ∧ GIn K r.1) (extO M s a m) (extO M' s a m)

/-- The pairs of blocks of two functions, by their order. -/
def blockPairs (n : Nat) (f : Fn ctx) (f' : Fn ctx') : List (BlockPtr × BlockPtr) :=
  (blocksFrom ctx.raw n (((ModuleEnv.funcOp f).getFunctionBody!).getFirstBlock! ctx.raw)).zip
    (blocksFrom ctx'.raw n (((ModuleEnv.funcOp f').getFunctionBody!).getFirstBlock! ctx'.raw))

/-- The pairs of values of two functions: block arguments and results, by their order. -/
def valPairs (n : Nat) (f : Fn ctx) (f' : Fn ctx') : List (ValuePtr × ValuePtr) :=
  (blockPairs n f f').flatMap fun p =>
    (List.range (p.1.getNumArguments! ctx.raw)).map (fun i =>
      (ValuePtr.blockArgument (p.1.getArgument i), ValuePtr.blockArgument (p.2.getArgument i))) ++
    ((opsFrom ctx.raw n (p.1.getFirstOp! ctx.raw)).zip (opsFrom ctx'.raw n (p.2.getFirstOp! ctx'.raw))).flatMap fun o =>
      (List.range (o.1.getNumResults! ctx.raw)).map fun i =>
        (ValuePtr.opResult (o.1.getResult i), ValuePtr.opResult (o.2.getResult i))

/-- Two functions are the same, and their direct calls name symbols of `K`. A block has at most `n` operations, a function
    at most `n` blocks. -/
def funcSameB (K : List ByteArray) (n : Nat) (f : Fn ctx) (f' : Fn ctx') : Bool :=
  funcSameLB K n (valPairs n f f') (blockPairs n f f') f f'

/-- **The check**: the names `K` are closed in `M`, and `M'` has the functions of `M` with names in `K`, with the same
    bodies. -/
def usedB (K : List ByteArray) (n : Nat) (M : ModuleEnv ctx) (M' : ModuleEnv ctx') : Bool :=
  K.all fun s => match M.functions[s]?, M'.functions[s]? with
    | some f, some f' => funcSameB K n f f'
    | none, none => true
    | _, _ => false

theorem used_ole {f : Bool} {M : ModuleEnv ctx} {M' : ModuleEnv ctx'} {n : Nat} (h : usedB K n M M' = true)
    (hE : ExtLe f K M M') : OrLe f K (interpretSym M) (interpretSym M') := by
  refine interpretSym.fixpoint_induct M (fun F => OrLe f K F (interpretSym M')) ?_ ?_
  · refine admissible_pi_apply (β := fun _ => Array RuntimeValue → MemoryState →
        Interp (MemoryState × Array RuntimeValue))
      (fun s fs => s ∈ K → ∀ a m, GIn K m → OLe f (fun r r' => r = r' ∧ GIn K r.1) (fs a m) (interpretSym M' s a m))
      fun s => ?_
    refine admissible_pi _ fun _ => ?_
    refine admissible_pi_apply (β := fun _ => MemoryState → Interp (MemoryState × Array RuntimeValue))
      (fun a fa => ∀ m, GIn K m → OLe f (fun r r' => r = r' ∧ GIn K r.1) (fa m) (interpretSym M' s a m)) fun a => ?_
    refine admissible_pi_apply (β := fun _ => Interp (MemoryState × Array RuntimeValue))
      (fun m fm => GIn K m → OLe f (fun r r' => r = r' ∧ GIn K r.1) fm (interpretSym M' s a m)) fun m => ?_
    exact Interp.admissible_of_ub _ fun _ => trivial
  · intro F ih s hs a m hm
    have hk := List.all_eq_true.mp h s hs
    rw [interpretSym.eq_1 M']
    dsimp only
    cases e : M.functions[s]? with
    | some q =>
      cases e' : M'.functions[s]? with
      | some q' => rw [e, e'] at hk; exact funcSame_run ih hk a hm
      | none => rw [e, e'] at hk; cases hk
    | none =>
      cases e' : M'.functions[s]? with
      | some q' => rw [e, e'] at hk; cases hk
      | none =>
        have := hE s hs e a m hm
        unfold extO at this
        cases h1 : M.externals s <;> cases h2 : M'.externals s <;> rw [h1, h2] at this <;> exact this

/-! ## The statements -/

/-- A run of an external of `M` with a name in `K` is a run of the external of `M'`, and changes no global symbol. -/
def ExtBelow (K : List ByteArray) (M : ModuleEnv ctx) (M' : ModuleEnv ctx') : Prop :=
  ∀ s ∈ K, M.functions[s]? = none → ∀ a m r, extO M s a m = .ok r → extO M' s a m = .ok r ∧ r.1.globals = m.globals

/-- The externals of `M` and `M'` with names in `K` are the same, and change no global symbol. -/
def ExtSame (K : List ByteArray) (M : ModuleEnv ctx) (M' : ModuleEnv ctx') : Prop :=
  ∀ s ∈ K, M.functions[s]? = none → M'.externals s = M.externals s ∧
    ∀ a m r, extO M s a m = .ok r → r.1.globals = m.globals

/-- **The runs of the whole module that return are runs of the part `M'`**, with the same memory and results. -/
theorem used_ok {M : ModuleEnv ctx} {M' : ModuleEnv ctx'} {n : Nat} (h : usedB K n M M' = true) (hE : ExtBelow K M M')
    {s : ByteArray} (hs : s ∈ K) {a : Array RuntimeValue} {m : MemoryState} (hm : GIn K m)
    {r : MemoryState × Array RuntimeValue} (hr : interpretSym M s a m = .ok r) : interpretSym M' s a m = .ok r := by
  have hE' : ExtLe false K M M' := fun s hs hn a m hm => by
    cases e : extO M s a m with
    | ok r => exact ⟨r, (hE s hs hn a m r e).1, rfl, gin_of_globals hm (hE s hs hn a m r e).2⟩
    | fail o => exact fun h => by cases h
    | ub o =>
      cases o with
      | none => trivial
      | some o => exact fun h => by cases h
  have := used_ole h hE' s hs a m hm
  rw [hr] at this
  obtain ⟨r', h1, h2, -⟩ := this
  rw [h1, ← h2]

/-- Two outcomes that differ in the operation to blame only. (`ub none` is a run that does not end, or a call of an
    unknown symbol.) -/
def SameOut {α : Type} : Interp α → Interp α → Prop
  | .ok a, .ok b => a = b
  | .fail _, .fail _ => True
  | .ub (some _), .ub (some _) => True
  | .ub none, .ub none => True
  | _, _ => False

theorem extLe_same {M : ModuleEnv ctx} {M' : ModuleEnv ctx'} (hE : ExtSame K M M') : ExtLe true K M M' :=
  fun s hs hn a m hm => by
    have e : extO M' s a m = extO M s a m := by unfold extO; rw [(hE s hs hn).1]
    rw [e]
    cases h : extO M s a m with
    | ok r => exact ⟨r, rfl, rfl, gin_of_globals hm ((hE s hs hn).2 a m r h)⟩
    | fail o => exact fun _ => ⟨_, rfl⟩
    | ub o =>
      cases o with
      | none => trivial
      | some o => exact fun _ => ⟨_, rfl⟩

theorem fun_iff {M : ModuleEnv ctx} {M' : ModuleEnv ctx'} {n : Nat} (h : usedB K n M M' = true) {s : ByteArray}
    (hs : s ∈ K) : M.functions[s]? = none ↔ M'.functions[s]? = none := by
  have hk := List.all_eq_true.mp h s hs
  cases e : M.functions[s]? <;> cases e' : M'.functions[s]? <;> rw [e, e'] at hk <;> simp at hk ⊢

/-- **A module and the part that a run can reach have the same runs**: the same memory and results, or both fail, or both
    have undefined behaviour, or neither returns. The check runs in the two directions. -/
theorem used_run {M : ModuleEnv ctx} {M' : ModuleEnv ctx'} {n : Nat} (h : usedB K n M M' = true)
    (h' : usedB K n M' M = true) (hE : ExtSame K M M') {s : ByteArray} (hs : s ∈ K) (a : Array RuntimeValue)
    {m : MemoryState} (hm : GIn K m) : SameOut (interpretSym M s a m) (interpretSym M' s a m) := by
  have h1 := used_ole h (extLe_same hE) s hs a m hm
  have hE' : ExtSame K M' M := fun s hs hn => by
    obtain ⟨e, hg⟩ := hE s hs ((fun_iff h hs).mpr hn)
    exact ⟨e.symm, fun a m r hr => hg a m r (by unfold extO at hr ⊢; rw [← e]; exact hr)⟩
  have h2 := used_ole h' (extLe_same hE') s hs a m hm
  revert h1 h2
  generalize interpretSym M s a m = x
  generalize interpretSym M' s a m = y
  intro h1 h2
  cases x with
  | ok r => obtain ⟨r', e, h3, -⟩ := h1; rw [e]; exact h3
  | fail o => obtain ⟨o', e⟩ := h1 rfl; rw [e]; trivial
  | ub o =>
    cases o with
    | some o => obtain ⟨o', e⟩ := h1 rfl; rw [e]; trivial
    | none =>
      cases y with
      | ok r => obtain ⟨r', e, -⟩ := h2; cases e
      | fail o => obtain ⟨o', e⟩ := h2 rfl; cases e
      | ub o =>
        cases o with
        | none => trivial
        | some o => obtain ⟨o', e⟩ := h2 rfl; cases e

/-! ## The start memory -/

/-- The functions and global variables of `M` have names in `K`. -/
def onlyB (K : List ByteArray) (M : ModuleEnv ctx) : Bool :=
  M.functions.keys.all (fun s => decide (s ∈ K)) && M.globals.all fun g => decide (g.1 ∈ K)

theorem gin_addSymbol {m : MemoryState} (h : GIn K m) {s : ByteArray} (hs : s ∈ K) (size : Nat) :
    GIn K (m.addSymbol s size) := fun t ht => by
  simp only [MemoryState.addSymbol, Std.HashMap.mem_insert, beq_iff_eq] at ht
  rcases ht with rfl | ht
  · exact hs
  · exact h t ht

/-- **The memory of the part `M'` has global symbols in `K` only.** -/
theorem gin_ofModule {M : ModuleEnv ctx} (h : onlyB K M = true) (l : Nat) : GIn K (MemoryState.ofModule M l) := by
  simp only [onlyB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  simp only [MemoryState.ofModule]
  refine List.foldlRecOn (motive := GIn K) _ _ (List.foldlRecOn (motive := GIn K) _ _ ?_ fun m hm s hs =>
    gin_addSymbol hm (h.1 s hs) 0) fun m hm g hg => gin_of_globals (gin_addSymbol hm (h.2 g hg) g.2.size) rfl
  intro s hs
  simp [MemoryState.empty] at hs

end PureVeir.Proof.Used
