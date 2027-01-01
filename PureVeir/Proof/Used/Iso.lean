module

public import PureVeir.Proof.Used.Op
import all Veir.Interpreter.Basic
import all Veir.Interpreter.Calls
import all Veir.Interpreter.Memory
import all Veir.Interpreter.VariableState
import all Veir.Dialects.LLVM.OpInfo
import all Veir.GlobalOpInfo

/-!
# A function in two modules

`funcSameB K f f'` compares the functions `f` and `f'` of two parsed modules, in two contexts: the same blocks,
operations, properties, types and value flow, up to the numbering of the pointers, and each call and each `addressof` names a
symbol of `K`.
The pairs of values and of blocks are computed from the order of the blocks and operations (`valPairs`, `blockPairs`); the
soundness does not depend on this.

`funcSame_run`: with call oracles that agree on `K` (`OrLe`), the two functions have the same runs in a memory whose
global symbols lie in `K`. A call through a pointer calls the symbol that the memory gives for the pointer (`globalAt?`),
so it stays in `K` for the reason that every global symbol of the memory does.
-/

@[expose] public section

namespace PureVeir.Proof.Used

open Veir Veir.Data PureVeir.Proof Lean.Order

variable {ctx ctx' : WfIRContext OpCode}

/-- The global symbols of the memory lie in `K`. -/
def GIn (K : List ByteArray) (m : MemoryState) : Prop := ∀ s, s ∈ m.globals → s ∈ K

/-- Oracles that agree on the symbols of `K`, in memories whose global symbols lie in `K`; and they keep that. -/
def OrLe (f : Bool) (K : List ByteArray) (g g' : CallOracle) : Prop :=
  ∀ s ∈ K, ∀ a m, GIn K m → OLe f (fun r r' => r = r' ∧ GIn K r.1) (g s a m) (g' s a m)

/-! ## The check -/

/-- The lists have the same length and paired entries. -/
def allPairs {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: l, b :: l' => p a b && allPairs p l l'
  | _, _ => false

/-- A direct call names a symbol of `K`, and so does an operation that takes the address of a symbol. The theorems on two runs
    from one memory need the calls only: without the symbol both runs fail. With the addresses, the memory of the part has
    every symbol whose address a function of the part takes and that is a function of the whole module (`fun_iff`). -/
def calleeInB (K : List ByteArray) : (o : OpCode) → propertiesOf o → Bool
  | .llvm .mlir__addressof, p =>
    match p.global_name.getName? with
    | some s => decide (s ∈ K)
    | none => true
  | .llvm .call, p =>
    match p.callee with
    | some ref => match ref.getName? with
      | some s => decide (s ∈ K)
      | none => true
    | none => true
  | _, _ => true

/-- Two operations that differ in their pointers only. -/
def opSameB (ctx ctx' : WfIRContext OpCode) (K : List ByteArray) (L : List (ValuePtr × ValuePtr))
    (B : List (BlockPtr × BlockPtr)) (o o' : OperationPtr) : Bool :=
  decide (o.InBounds ctx.raw) && decide (o'.InBounds ctx'.raw) &&
  decide (o'.getOpType! ctx'.raw = o.getOpType! ctx.raw) && keepOp (o.getOpType! ctx.raw) &&
  decide (o'.getProperties! ctx'.raw (o.getOpType! ctx.raw) = o.getProperties! ctx.raw (o.getOpType! ctx.raw)) &&
  decide (o'.getResultTypes! ctx'.raw = o.getResultTypes! ctx.raw) &&
  decide (o'.getNumResults! ctx'.raw = o.getNumResults! ctx.raw) &&
  (List.range (o.getNumResults! ctx.raw)).all (fun i =>
    decide ((ValuePtr.opResult (o.getResult i), ValuePtr.opResult (o'.getResult i)) ∈ L)) &&
  allPairs (fun v v' => decide ((v, v') ∈ L)) (o.getOperands! ctx.raw).toList (o'.getOperands! ctx'.raw).toList &&
  allPairs (fun b b' => decide ((b, b') ∈ B)) (o.getSuccessors! ctx.raw).toList (o'.getSuccessors! ctx'.raw).toList &&
  calleeInB K (o.getOpType! ctx.raw) (o.getProperties! ctx.raw (o.getOpType! ctx.raw))

/-- The chains of operations from `o` and from `o'`, of at most `n` operations. -/
def chainSameB (ctx ctx' : WfIRContext OpCode) (K : List ByteArray) (L : List (ValuePtr × ValuePtr))
    (B : List (BlockPtr × BlockPtr)) : Nat → OperationPtr → OperationPtr → Bool
  | 0, _, _ => false
  | n + 1, o, o' => opSameB ctx ctx' K L B o o' &&
    match o.getNextOp! ctx.raw, o'.getNextOp! ctx'.raw with
    | some q, some q' => chainSameB ctx ctx' K L B n q q'
    | none, none => true
    | _, _ => false

/-- Two blocks, with at most `n` operations. -/
def blockSameB (ctx ctx' : WfIRContext OpCode) (K : List ByteArray) (L : List (ValuePtr × ValuePtr))
    (B : List (BlockPtr × BlockPtr)) (n : Nat) (b b' : BlockPtr) : Bool :=
  decide (b.InBounds ctx.raw) && decide (b'.InBounds ctx'.raw) &&
  decide (b'.getNumArguments! ctx'.raw = b.getNumArguments! ctx.raw) &&
  (List.range (b.getNumArguments! ctx.raw)).all (fun i =>
    decide ((ValuePtr.blockArgument (b.getArgument i), ValuePtr.blockArgument (b'.getArgument i)) ∈ L)) &&
  match b.getFirstOp! ctx.raw, b'.getFirstOp! ctx'.raw with
  | some o, some o' => chainSameB ctx ctx' K L B n o o'
  | _, _ => false

/-- The pairs of values are a partial bijection that keeps the types. -/
def valsB (ctx ctx' : WfIRContext OpCode) (L : List (ValuePtr × ValuePtr)) : Bool :=
  decide ((L.map (·.1)).Nodup) && decide ((L.map (·.2)).Nodup) &&
    L.all fun p => decide (p.2.getType! ctx'.raw = p.1.getType! ctx.raw)

/-- The functions of a module, as `ModuleEnv` has them. -/
abbrev Fn (ctx : WfIRContext OpCode) := {op : OperationPtr // op.InBounds ctx.raw ∧ (FunctionOp.of? op ctx.raw).isSome}

/-- Two functions, with given pairs of values and blocks. -/
def funcSameLB (K : List ByteArray) (n : Nat) (L : List (ValuePtr × ValuePtr)) (B : List (BlockPtr × BlockPtr))
    (f : Fn ctx) (f' : Fn ctx') : Bool :=
  valsB ctx ctx' L && B.all (fun p => blockSameB ctx ctx' K L B n p.1 p.2) &&
  decide (f.1.getNumRegions ctx.raw f.2.1 = 1) && decide (f'.1.getNumRegions ctx'.raw f'.2.1 = 1) &&
  match ((ModuleEnv.funcOp f).getFunctionBody!).getFirstBlock! ctx.raw,
      ((ModuleEnv.funcOp f').getFunctionBody!).getFirstBlock! ctx'.raw with
  | some b, some b' => decide ((b, b') ∈ B)
  | _, _ => false

/-! ## Soundness -/

theorem allPairs_get {α β : Type} {p : α → β → Bool} : ∀ {l : List α} {l' : List β}, allPairs p l l' = true →
    l.length = l'.length ∧ ∀ (i : Nat) (a : α) (b : β), l[i]? = some a → l'[i]? = some b → p a b = true
  | [], [], _ => ⟨rfl, fun i a b h => by simp at h⟩
  | a :: l, b :: l', h => by
    simp only [allPairs, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := allPairs_get h.2
    refine ⟨by simp [h1], fun i x y hx hy => ?_⟩
    cases i with
    | zero => cases hx; cases hy; exact h.1
    | succ i => exact h2 i x y (by simpa using hx) (by simpa using hy)
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem nodup_fst_eq {α β : Type} : ∀ {L : List (α × β)}, (L.map (·.1)).Nodup →
    ∀ {a : α} {b b' : β}, (a, b) ∈ L → (a, b') ∈ L → b = b'
  | [], _, _, _, _, h, _ => by simp at h
  | (x, y) :: L, hnd, a, b, b', h1, h2 => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h1 with e1 | h1 <;> rcases List.mem_cons.mp h2 with e2 | h2
    · cases e1; cases e2; rfl
    · cases e1; exact absurd ⟨_, h2, rfl⟩ hnd.1
    · cases e2; exact absurd ⟨_, h1, rfl⟩ hnd.1
    · exact nodup_fst_eq hnd.2 h1 h2

/-- What `valsB` says. -/
structure Vals (ctx ctx' : WfIRContext OpCode) (L : List (ValuePtr × ValuePtr)) : Prop where
  left : ∀ {a b b'}, (a, b) ∈ L → (a, b') ∈ L → b = b'
  right : ∀ {a a' b}, (a, b) ∈ L → (a', b) ∈ L → a = a'
  ty : ∀ {a b}, (a, b) ∈ L → b.getType! ctx'.raw = a.getType! ctx.raw

theorem valsB_sound {L : List (ValuePtr × ValuePtr)} (h : valsB ctx ctx' L = true) : Vals ctx ctx' L := by
  simp only [valsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨nodup_fst_eq h.1.1, nodup_snd_eq h.1.2, fun hm => h.2 _ hm⟩

/-- The variables of two states agree on the pairs `L`. -/
def VRel (L : List (ValuePtr × ValuePtr)) (v : VariableState ctx) (v' : VariableState ctx') : Prop :=
  ∀ a b, (a, b) ∈ L → v'.getVar? b = v.getVar? a

/-- Related states of the interpreter. -/
structure StRel (K : List ByteArray) (L : List (ValuePtr × ValuePtr)) (s : InterpreterState ctx)
    (s' : InterpreterState ctx') : Prop where
  vars : VRel L s.variables s'.variables
  mem : s'.memory = s.memory
  glob : GIn K s.memory

/-- Related optional states. -/
def ORel (L : List (ValuePtr × ValuePtr)) : Option (VariableState ctx) → Option (VariableState ctx') → Prop
  | some v, some v' => VRel L v v'
  | none, none => True
  | _, _ => False

theorem setVar_rel {L : List (ValuePtr × ValuePtr)} (hL : Vals ctx ctx' L) {v : VariableState ctx}
    {v' : VariableState ctx'} (hv : VRel L v v') {a b : ValuePtr} (hab : (a, b) ∈ L) (x : RuntimeValue)
    (h : a.InBounds ctx.raw) (h' : b.InBounds ctx'.raw) : ORel L (v.setVar? a x h) (v'.setVar? b x h') := by
  by_cases hc : x.Conforms (a.getType! ctx.raw)
  · have hc' : x.Conforms (b.getType! ctx'.raw) := by rw [hL.ty hab]; exact hc
    rw [VariableState.setVar?_eq_some_setVar hc, VariableState.setVar?_eq_some_setVar hc']
    intro c d hcd
    rw [VariableState.getVar?_of_setVar, VariableState.getVar?_of_setVar]
    by_cases e : c = a
    · subst e
      rw [ite_eq_left rfl, ite_eq_left (hL.left hcd hab)]
    · have e' : d ≠ b := fun e' => e (hL.right hcd (by rw [e']; exact hab))
      rw [ite_eq_right e, ite_eq_right e', hv c d hcd]
  · have hc' : ¬ x.Conforms (b.getType! ctx'.raw) := by rw [hL.ty hab]; exact hc
    simp [VariableState.setVar?, hc, hc', ORel]

theorem setResults_loop {L : List (ValuePtr × ValuePtr)} (hL : Vals ctx ctx' L) {o o' : OperationPtr}
    (h : o.InBounds ctx.raw) (h' : o'.InBounds ctx'.raw) (rs : Array RuntimeValue)
    (hs : rs.size = o.getNumResults! ctx.raw) (hs' : rs.size = o'.getNumResults! ctx'.raw)
    (hp : ∀ i, i < o.getNumResults! ctx.raw → (ValuePtr.opResult (o.getResult i), ValuePtr.opResult (o'.getResult i)) ∈ L) :
    ∀ (i : Nat) (hi : i ≤ o.getNumResults! ctx.raw) (hi' : i ≤ o'.getNumResults! ctx'.raw) (v : VariableState ctx)
      (v' : VariableState ctx'), VRel L v v' →
      ORel L (v.setResultValues?_loop o rs i h hi hs) (v'.setResultValues?_loop o' rs i h' hi' hs')
  | 0, _, _, v, v', hv => hv
  | i + 1, hi, hi', v, v', hv => by
    simp only [VariableState.setResultValues?_loop]
    have hr := setVar_rel hL hv (hp i hi) rs[i] (by grind) (by grind)
    revert hr
    generalize v.setVar? _ _ _ = x
    generalize v'.setVar? _ _ _ = x'
    intro hr
    cases x <;> cases x' <;> try exact hr.elim
    · trivial
    · exact setResults_loop hL h h' rs hs hs' hp i _ _ _ _ hr

theorem setResults_rel {L : List (ValuePtr × ValuePtr)} (hL : Vals ctx ctx' L) {o o' : OperationPtr}
    (h : o.InBounds ctx.raw) (h' : o'.InBounds ctx'.raw) (hn : o'.getNumResults! ctx'.raw = o.getNumResults! ctx.raw)
    (hp : ∀ i, i < o.getNumResults! ctx.raw → (ValuePtr.opResult (o.getResult i), ValuePtr.opResult (o'.getResult i)) ∈ L)
    (rs : Array RuntimeValue) {v : VariableState ctx} {v' : VariableState ctx'} (hv : VRel L v v') :
    ORel L (v.setResultValues? o rs h) (v'.setResultValues? o' rs h') := by
  unfold VariableState.setResultValues?
  by_cases hs : rs.size = o.getNumResults! ctx.raw
  · rw [dite_eq_left hs, dite_eq_left (hs.trans hn.symm)]
    have := setResults_loop hL h h' rs hs (hs.trans hn.symm) hp (o.getNumResults! ctx.raw) (Nat.le_refl _)
      (Nat.le_of_eq hn.symm) v v' hv
    simpa only [hn] using this
  · rw [dite_eq_right hs, dite_eq_right fun e => hs (e.trans hn)]; trivial

theorem setArgs_loop {L : List (ValuePtr × ValuePtr)} (hL : Vals ctx ctx' L) {b b' : BlockPtr}
    (h : b.InBounds ctx.raw) (h' : b'.InBounds ctx'.raw) (vs : Array RuntimeValue)
    (hp : ∀ i, i < b.getNumArguments! ctx.raw →
      (ValuePtr.blockArgument (b.getArgument i), ValuePtr.blockArgument (b'.getArgument i)) ∈ L) :
    ∀ (i : Nat) (hi : i ≤ b.getNumArguments! ctx.raw) (hi' : i ≤ b'.getNumArguments! ctx'.raw) (v : VariableState ctx)
      (v' : VariableState ctx'), VRel L v v' →
      ORel L (v.setArgumentValues?_loop b vs i h hi) (v'.setArgumentValues?_loop b' vs i h' hi')
  | 0, _, _, v, v', hv => hv
  | i + 1, hi, hi', v, v', hv => by
    simp only [VariableState.setArgumentValues?_loop]
    have hr := setVar_rel hL hv (hp i hi) vs[i]! (by grind) (by grind)
    revert hr
    generalize v.setVar? _ _ _ = x
    generalize v'.setVar? _ _ _ = x'
    intro hr
    cases x <;> cases x' <;> try exact hr.elim
    · trivial
    · exact setArgs_loop hL h h' vs hp i _ _ _ _ hr

theorem setArgs_rel {L : List (ValuePtr × ValuePtr)} (hL : Vals ctx ctx' L) {b b' : BlockPtr}
    (h : b.InBounds ctx.raw) (h' : b'.InBounds ctx'.raw)
    (hn : b'.getNumArguments! ctx'.raw = b.getNumArguments! ctx.raw)
    (hp : ∀ i, i < b.getNumArguments! ctx.raw →
      (ValuePtr.blockArgument (b.getArgument i), ValuePtr.blockArgument (b'.getArgument i)) ∈ L)
    (vs : Array RuntimeValue) {v : VariableState ctx} {v' : VariableState ctx'} (hv : VRel L v v') :
    ORel L (v.setArgumentValues? b vs h) (v'.setArgumentValues? b' vs h') := by
  unfold VariableState.setArgumentValues?
  by_cases hs : vs.size = b.getNumArguments! ctx.raw
  · rw [ite_eq_left hs, ite_eq_left (hs.trans hn.symm)]
    have := setArgs_loop hL h h' vs hp (b.getNumArguments! ctx.raw) (Nat.le_refl _) (Nat.le_of_eq hn.symm) v v' hv
    simpa only [hn] using this
  · rw [ite_eq_right hs, ite_eq_right fun e => hs (e.trans hn)]; trivial

theorem mapM_rel {L : List (ValuePtr × ValuePtr)} {v : VariableState ctx} {v' : VariableState ctx'} (hv : VRel L v v') :
    ∀ (l l' : List ValuePtr), allPairs (fun a b => decide ((a, b) ∈ L)) l l' = true →
      l'.mapM v'.getVar? = l.mapM v.getVar?
  | [], [], _ => rfl
  | a :: l, b :: l', h => by
    simp only [allPairs, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.mapM_cons, List.mapM_cons, hv a b h.1, mapM_rel hv l l' h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- What `opSameB` says. -/
structure OpSame (ctx ctx' : WfIRContext OpCode) (K : List ByteArray) (L : List (ValuePtr × ValuePtr))
    (B : List (BlockPtr × BlockPtr)) (o o' : OperationPtr) : Prop where
  i : o.InBounds ctx.raw
  i' : o'.InBounds ctx'.raw
  ty : o'.getOpType! ctx'.raw = o.getOpType! ctx.raw
  keep : keepOp (o.getOpType! ctx.raw) = true
  props : o'.getProperties! ctx'.raw (o.getOpType! ctx.raw) = o.getProperties! ctx.raw (o.getOpType! ctx.raw)
  res : o'.getResultTypes! ctx'.raw = o.getResultTypes! ctx.raw
  num : o'.getNumResults! ctx'.raw = o.getNumResults! ctx.raw
  ress : ∀ i, i < o.getNumResults! ctx.raw →
    (ValuePtr.opResult (o.getResult i), ValuePtr.opResult (o'.getResult i)) ∈ L
  ops : allPairs (fun v v' => decide ((v, v') ∈ L)) (o.getOperands! ctx.raw).toList (o'.getOperands! ctx'.raw).toList = true
  succ : SuccRel (fun b b' => (b, b') ∈ B) (o.getSuccessors! ctx.raw) (o'.getSuccessors! ctx'.raw)
  callee : calleeInB K (o.getOpType! ctx.raw) (o.getProperties! ctx.raw (o.getOpType! ctx.raw)) = true

variable {K : List ByteArray} {L : List (ValuePtr × ValuePtr)} {B : List (BlockPtr × BlockPtr)}

theorem opSameB_sound {o o' : OperationPtr} (h : opSameB ctx ctx' K L B o o' = true) : OpSame ctx ctx' K L B o o' := by
  simp only [opSameB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, h11⟩
  obtain ⟨h12, h13⟩ := allPairs_get h10
  exact ⟨by simpa using h12, fun i b b' hb hb' => by
    simpa using h13 i b b' (by simpa using hb) (by simpa using hb')⟩

theorem operands_rel {o o' : OperationPtr} (h : OpSame ctx ctx' K L B o o') {v : VariableState ctx}
    {v' : VariableState ctx'} (hv : VRel L v v') : v'.getOperandValues o' = v.getOperandValues o := by
  unfold VariableState.getOperandValues
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList, mapM_rel hv _ _ h.ops]

/-- The name to which a callee resolves lies in `K`. -/
theorem resolve_in (o : OpCode) (hk : keepOp o = true) (p : propertiesOf o) (hc : calleeInB K o p = true)
    {I : CallOpInterface (propertiesOf o)} (hI : HasOpInfo.callOpInterface? o = some I) {ops : Array RuntimeValue}
    {m : MemoryState} (hm : GIn K m) {s : ByteArray} {a : Array RuntimeValue}
    (h : resolveCallee I p ops m = .ok (s, a)) : s ∈ K := by
  have ho : o = .llvm .call := by
    match o, hk with
    | .llvm o, _ => cases o <;> first | rfl | cases hI
  subst ho
  cases hI
  unfold resolveCallee at h
  simp only [Llvm.callInterface] at h
  simp only [calleeInB] at hc
  split at h
  · rename_i ref hr
    split at hr
    · rename_i ref' hp
      cases hr
      rw [hp] at hc
      split at h
      · rename_i n hn
        cases h
        simp only [hn, decide_eq_true_eq] at hc
        exact hc
      · cases h
    · cases hx : ops[0]? <;> rw [hx] at hr <;> cases hr
  · split at h
    · rename_i n hn
      cases h
      unfold MemoryState.globalAt? at hn
      exact hm _ (Std.HashMap.mem_keys.mp (List.mem_of_find?_eq_some hn))
    · cases h
  · cases h
  · cases h

/-- The relation of the results of an operation and of a chain. -/
def OutRel {γ : Type} (A : γ → γ → Prop) (K : List ByteArray) (L : List (ValuePtr × ValuePtr))
    (r : InterpreterState ctx × γ) (r' : InterpreterState ctx' × γ) : Prop := StRel K L r.1 r'.1 ∧ A r.2 r'.2

theorem set_same {o o' : OperationPtr} (h : OpSame ctx ctx' K L B o o') (hL : Vals ctx ctx' L)
    {v : VariableState ctx} {v' : VariableState ctx'} (hv : VRel L v v') (rs : Array RuntimeValue) :
    Same (fun a b => VRel L a b) (v.setResultValues? o rs h.i : Interp (VariableState ctx))
      (v'.setResultValues? o' rs h.i' : Interp (VariableState ctx')) := by
  have := setResults_rel hL h.i h.i' h.num h.ress rs hv
  revert this
  generalize v.setResultValues? o rs h.i = x
  generalize v'.setResultValues? o' rs h.i' = x'
  intro hr
  cases x <;> cases x' <;> first | exact hr.elim | rfl | exact hr

/-- `interpretOp` with the opcode as a variable. -/
theorem interpretOp_eq {o : OperationPtr} {t : OpCode} (ht : o.getOpType! ctx.raw = t) (s : InterpreterState ctx)
    (h : o.InBounds ctx.raw) :
    interpretOp o s h = Interp.withBlame o (((s.variables.getOperandValues o : Option _) : Interp _) >>= fun ops =>
      interpretOp' t (o.getProperties! ctx.raw t) (o.getResultTypes! ctx.raw) ops (o.getSuccessors! ctx.raw) s.memory >>=
        fun r => (s.variables.setResultValues? o r.1 h : Interp _) >>= fun v => .ok (⟨v, r.2.1⟩, r.2.2)) := by
  subst ht
  unfold interpretOp
  cases s.variables.getOperandValues o <;> rfl

/-- `interpretOpWith` with the opcode as a variable. -/
theorem interpretOpWith_eq (c : CallOracle) {o : OperationPtr} {t : OpCode} (ht : o.getOpType! ctx.raw = t)
    (s : InterpreterState ctx) (h : o.InBounds ctx.raw) :
    interpretOpWith (some c) o s h = match HasOpInfo.callOpInterface? t with
      | some I => interpretCallWith c I (o.getProperties! ctx.raw t) o s h
      | none => interpretOp o s h := by
  subst ht
  simp only [interpretOpWith]
  cases HasOpInfo.callOpInterface? (o.getOpType! ctx.raw) <;> rfl

theorem op_ole {f : Bool} {g g' : CallOracle} (hg : OrLe f K g g') (hL : Vals ctx ctx' L) {o o' : OperationPtr}
    (h : OpSame ctx ctx' K L B o o') {s : InterpreterState ctx} {s' : InterpreterState ctx'} (hs : StRel K L s s') :
    OLe f (OutRel (ActRel fun b b' => (b, b') ∈ B) K L) (interpretOpWith (some g) o s h.i)
      (interpretOpWith (some g') o' s' h.i') := by
  obtain ⟨hv, hm, hG⟩ := hs
  rw [interpretOpWith_eq g rfl, interpretOpWith_eq g' h.ty]
  split
  · rename_i I hI
    unfold interpretCallWith
    rw [operands_rel h hv, h.props, hm]
    cases s.variables.getOperandValues o with
    | none => exact fun _ => ⟨_, rfl⟩
    | some ops =>
      dsimp only
      refine OLe.bind (R := fun a b => a = b ∧ a.1 ∈ K)
        (Same.ole (Same.rfl' fun a ha => ⟨rfl, resolve_in _ h.keep _ h.callee hI hG ha⟩) f o o') ?_
      rintro ⟨n, args⟩ _ ⟨rfl, hn⟩
      refine (hg n hn args s.memory hG).bind ?_
      rintro ⟨m, rs⟩ _ ⟨rfl, hG'⟩
      refine ((set_same h hL hv rs).ole f o o').bind fun a b hab => ?_
      exact OLe.ok ⟨⟨hab, rfl, hG'⟩, trivial⟩
  · rw [interpretOp_eq rfl, interpretOp_eq h.ty, operands_rel h hv, h.props, h.res, hm]
    refine Same.ole ?_ f o o'
    refine Same.bind (R := Eq) (Same.rfl' fun _ _ => rfl) ?_
    rintro ops _ rfl
    refine (interp_same h.succ _ h.keep _ _ _ _ _).bind ?_
    rintro ⟨rs, m, a⟩ ⟨rs', m', a'⟩ ⟨h1, h2, h3, h4⟩
    cases h1; cases h2
    refine (set_same h hL hv rs).bind fun x y hxy => ?_
    exact ⟨⟨hxy, rfl, fun n hn => hG n (by rw [← h3]; exact hn)⟩, h4⟩

/-- The actions at the end of a block. -/
def EndRel (B : List (BlockPtr × BlockPtr)) : ControlFlowAction → ControlFlowAction → Prop :=
  fun a a' => ActRel (fun b b' => (b, b') ∈ B) (some a) (some a')

theorem chain_ole {f : Bool} {g g' : CallOracle} (hg : OrLe f K g g') (hL : Vals ctx ctx' L) :
    ∀ (n : Nat) {o o' : OperationPtr} (_ : chainSameB ctx ctx' K L B n o o' = true) (hi : o.InBounds ctx.raw)
      (hi' : o'.InBounds ctx'.raw) {s : InterpreterState ctx} {s' : InterpreterState ctx'}, StRel K L s s' →
      OLe f (OutRel (EndRel B) K L) (interpretOpChain o s hi (some g)) (interpretOpChain o' s' hi' (some g'))
  | 0, _, _, h, _, _, _, _, _ => by cases h
  | n + 1, o, o', h, hi, hi', s, s', hs => by
    simp only [chainSameB, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [interpretOpChain.eq_1, interpretOpChain.eq_1]
    refine (op_ole hg hL (opSameB_sound h1) hs).bind ?_
    rintro ⟨t, a⟩ ⟨t', a'⟩ ⟨ht, ha⟩
    cases a with
    | some a =>
      cases a' with
      | some a' => exact OLe.ok ⟨ht, ha⟩
      | none => cases a <;> exact ha.elim
    | none =>
      cases a' with
      | some a' => exact ha.elim
      | none =>
        dsimp only
        rw [OperationPtr.getNextOp!_eq_getNextOp hi, OperationPtr.getNextOp!_eq_getNextOp hi'] at h2
        split
        · rename_i e
          split
          · exact fun _ => ⟨_, rfl⟩
          · rename_i e'; rw [e, e'] at h2; cases h2
        · rename_i q e
          split
          · rename_i e'; rw [e, e'] at h2; cases h2
          · rename_i q' e'
            rw [e, e'] at h2
            exact chain_ole hg hL n h2 _ _ ht

theorem block_ole {f : Bool} {g g' : CallOracle} (hg : OrLe f K g g') (hL : Vals ctx ctx' L) {n : Nat}
    {b b' : BlockPtr} (h : blockSameB ctx ctx' K L B n b b' = true) (hi : b.InBounds ctx.raw) (hi' : b'.InBounds ctx'.raw)
    (vs : Array RuntimeValue) {s : InterpreterState ctx} {s' : InterpreterState ctx'} (hs : StRel K L s s') :
    OLe f (OutRel (EndRel B) K L) (interpretBlock b vs s hi (some g)) (interpretBlock b' vs s' hi' (some g')) := by
  simp only [blockSameB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := h
  rw [BlockPtr.getFirstOp!_eq_getFirstOp hi, BlockPtr.getFirstOp!_eq_getFirstOp hi'] at h3
  unfold interpretBlock
  have := setArgs_rel hL hi hi' h1 h2 vs hs.vars
  revert this
  generalize s.variables.setArgumentValues? b vs hi = x
  generalize s'.variables.setArgumentValues? b' vs hi' = x'
  intro hr
  cases x with
  | none =>
    cases x' with
    | none => exact fun _ => ⟨_, rfl⟩
    | some x' => exact hr.elim
  | some x =>
    cases x' with
    | none => exact hr.elim
    | some x' =>
      show OLe f _ _ _
      split
      · rename_i e; rw [e] at h3; cases h3
      · rename_i o e
        split
        · rename_i e'; rw [e, e'] at h3; cases h3
        · rename_i o' e'
          rw [e, e'] at h3
          exact chain_ole hg hL n h3 _ _ ⟨hr, hs.mem, hs.glob⟩

end PureVeir.Proof.Used
