module

public import PureVeir.Proof.ShapesB

/-!
# Shapes with the operations of `pg_apply_1` (`ApplyLink`)

`opShapedA` extends `opShapedB` by the four operations that `pg_apply_1` uses (`gepDyn`,
`alloca`, `memcpy`, the indirect call), for which the control-flow simulation `OpShaped` has cases since the whole-program development. The
indirect call's result conformance is asked of every symbol, so the soundness lemmas take
`∀ s, ty s = some .ptr` (the masked oracle of `pg_apply_1`, whose callees, `pg_alloc` and the
companions, return pointers). The chain, block and function checks are those of `ShapesB.lean`
with `opShapedA`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

variable {vctx : WfIRContext OpCode}

def opShapedA (T : MTy → TypeAttr) (ty : ByteArray → Option MTy) (vm : VMap) (o : OperationPtr) :
    MOp → Bool
  | .gepDyn r b i =>
    decide (o.getOpType! vctx.raw = .llvm .getelementptr) && resultIsB (vctx := vctx) vm o r &&
      operandsB (vctx := vctx) vm o [b, i] && decide (o.getResultTypes! vctx.raw = #[T .ptr]) &&
      isPtrTyB (T .ptr) &&
      decide ((o.getProperties! vctx.raw (OpCode.llvm Llvm.getelementptr)).elem_type.val =
        Attribute.of IntegerType ⟨8, .signless⟩) &&
      decide ((o.getProperties! vctx.raw (OpCode.llvm Llvm.getelementptr)).rawConstantIndices.values =
        #[-2147483648])
  | .alloca r n =>
    decide (o.getOpType! vctx.raw = .llvm .alloca) && resultIsB (vctx := vctx) vm o r &&
      operandsB (vctx := vctx) vm o [n] && decide (o.getResultTypes! vctx.raw = #[T .ptr]) &&
      isPtrTyB (T .ptr) &&
      decide ((o.getProperties! vctx.raw (OpCode.llvm Llvm.alloca)).elem_type.val =
        Attribute.of IntegerType ⟨8, .signless⟩)
  | .memcpy d s n =>
    decide (o.getOpType! vctx.raw = .llvm .intr__memcpy) && decide (o.getNumResults! vctx.raw = 0) &&
      operandsB (vctx := vctx) vm o [d, s, n]
  | .callInd r rty fp args =>
    resultIsB (vctx := vctx) vm o r && operandsB (vctx := vctx) vm o (fp :: args.map (·.1)) &&
      decide (o.callee? vctx.raw = some .indirect) && decide (o.getResultTypes! vctx.raw = #[T rty]) &&
      decide (rty = .ptr)
  | mop => opShapedB (vctx := vctx) T ty vm o mop

theorem opShapedA_sound {T : MTy → TypeAttr} {ty : ByteArray → Option MTy} {vm : VMap}
    {o : OperationPtr} {c : CallOracle} (hc : OracleConforms T ty c)
    (hall : ∀ s, ty s = some .ptr) :
    ∀ {mop : MOp}, opShapedA (vctx := vctx) T ty vm o mop = true →
      OpShaped (vctx := vctx) T c vm o mop
  | .gepDyn r b i, h => by
    simp only [opShapedA, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    exact .gepDyn h1 (resultIsB_sound h2) (operandsB_sound h3) h4 (isPtrTyB_sound h5) h6 h7
  | .alloca r n, h => by
    simp only [opShapedA, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact .alloca h1 (resultIsB_sound h2) (operandsB_sound h3) h4 (isPtrTyB_sound h5) h6
  | .memcpy d s n, h => by
    simp only [opShapedA, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .memcpy h.1.1 h.1.2 (operandsB_sound h.2)
  | .callInd r rty fp args, h => by
    simp only [opShapedA, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, rfl⟩ := h
    exact .callInd (resultIsB_sound h1) (operandsB_sound h2) h3 h4
      fun s vs m m' rv hcl => hc s .ptr vs m m' #[rv] (hall s) hcl rv (by simp)
  | .const r t v, h => opShapedB_sound hc h
  | .binop r op t a b, h => opShapedB_sound hc h
  | .icmp r p t a b, h => opShapedB_sound hc h
  | .cast r op s d a, h => opShapedB_sound hc h
  | .gep r b off, h => opShapedB_sound hc h
  | .load r t p, h => opShapedB_sound hc h
  | .store v t p, h => opShapedB_sound hc h
  | .call r t f a, h => opShapedB_sound hc h
  | .addressof r s, h => opShapedB_sound hc h

def opsShapedA (T : MTy → TypeAttr) (ty : ByteArray → Option MTy) (vm : VMap)
    (ptr : String → Option BlockPtr) : OperationPtr → List MOp → MTerm → Bool
  | o, [], term => decide (o.InBounds vctx.raw) && termShapedB (vctx := vctx) vm ptr o term
  | o, mop :: ops, term =>
    if ho : o.InBounds vctx.raw then
      opShapedA (vctx := vctx) T ty vm o mop &&
        (match o.getNextOp vctx.raw ho with
          | some o' => opsShapedA T ty vm ptr o' ops term
          | none => false)
    else false

theorem opsShapedA_sound {T : MTy → TypeAttr} {ty : ByteArray → Option MTy} {vm : VMap}
    {ptr : String → Option BlockPtr} {c : CallOracle} (hc : OracleConforms T ty c)
    (hall : ∀ s, ty s = some .ptr) :
    ∀ (ops : List MOp) (o : OperationPtr) (term : MTerm),
      opsShapedA (vctx := vctx) T ty vm ptr o ops term = true →
      OpsShaped (vctx := vctx) T c vm ptr o ops term
  | [], o, term, h => by
    simp only [opsShapedA, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, termShapedB_sound h.2⟩
  | mop :: ops, o, term, h => by
    simp only [opsShapedA] at h
    split at h
    · rename_i ho
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      split at h2
      · rename_i o' hn
        exact ⟨ho, opShapedA_sound hc hall h1, o', hn, opsShapedA_sound hc hall ops o' term h2⟩
      · cases h2
    · cases h

def blockShapedA (T : MTy → TypeAttr) (ty : ByteArray → Option MTy) (vm : VMap)
    (ptr : String → Option BlockPtr) (b : MBlock) : Bool :=
  match ptr b.label with
  | some β =>
    if hβ : β.InBounds vctx.raw then
      argsAreB (vctx := vctx) vm β b.args && decide ((b.args.map (·.1)).Nodup) &&
        (match β.getFirstOp vctx.raw hβ with
          | some o0 => opsShapedA (vctx := vctx) T ty vm ptr o0 b.ops.toList b.term
          | none => false)
    else false
  | none => false

theorem blocksShapedA_sound' {T : MTy → TypeAttr} {ty : ByteArray → Option MTy} {vm : VMap}
    {ptr : String → Option BlockPtr} {bs : List MBlock}
    (h : bs.all (blockShapedA (vctx := vctx) T ty vm ptr) = true) {c : CallOracle}
    (hc : OracleConforms T ty c) (hall : ∀ s, ty s = some .ptr) :
    BlocksShapedA (vctx := vctx) T c vm bs ptr := by
  intro l b hb
  have hmem : b ∈ bs := List.mem_of_find?_eq_some hb
  have hl : b.label = l := by
    have := List.find?_some hb; simpa using this
  have hb' := List.all_eq_true.mp h b hmem
  unfold blockShapedA at hb'
  rw [hl] at hb'
  split at hb'
  · rename_i β hβp
    split at hb'
    · rename_i hβ
      simp only [argsAreB, Bool.and_eq_true, decide_eq_true_eq] at hb'
      obtain ⟨⟨⟨ha1, ha2⟩, hnd⟩, hops⟩ := hb'
      refine ⟨β, hβp, hβ, ⟨ha1, ha2⟩, hnd, ?_⟩
      split at hops
      · rename_i o0 ho0; exact ⟨o0, ho0, opsShapedA_sound hc hall _ _ _ hops⟩
      · cases hops
    · cases hb'
  · cases hb'

/-- `funcShapedB` with the operations of `pg_apply_1`. -/
def funcShapedA (M : ModuleEnv vctx) (T : MTy → TypeAttr) (ty : ByteArray → Option MTy) (fn : MFunc)
    (L : List (String × ValuePtr)) (P : List (String × BlockPtr)) : Bool :=
  decide ((L.map (·.2)).Nodup) && fn.blocks.all (blockShapedA (vctx := vctx) T ty (vmL L) (ptrL P)) &&
    match M.functions[sym fn.name]? with
    | some f => decide (f.1.getNumRegions vctx.raw f.2.1 = 1) &&
        (match fn.blocks with
          | b0 :: _ =>
            match ptrL P b0.label with
            | some β0 => decide (β0.InBounds vctx.raw) &&
                decide (((ModuleEnv.funcOp f).getFunctionBody!).getFirstBlock! vctx.raw = some β0) &&
                decide (∀ j (h : j < fn.params.length),
                  (ValuePtr.blockArgument (β0.getArgument j)).getType! vctx.raw = T fn.params[j])
            | none => false
          | [] => false)
    | none => false


theorem funcShapedA_sound {M : ModuleEnv vctx} {T : MTy → TypeAttr} {ty : ByteArray → Option MTy}
    {fn : MFunc} {L : List (String × ValuePtr)} {P : List (String × BlockPtr)}
    (hall : ∀ s, ty s = some .ptr) (h : funcShapedA M T ty fn L P = true) :
    FuncShapedC M T ty fn := by
  simp only [funcShapedA, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hnd, hbs⟩, hf⟩ := h
  split at hf
  · rename_i f hfs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨hreg, hb⟩ := hf
    split at hb
    · rename_i b0 more hbl
      split at hb
      · rename_i β0 hp0
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨⟨h0, hfirst⟩, hty⟩ := hb
        have hrel : ∀ m : MemoryState, RegsRel (vmL L) (fun _ => none)
            (⟨VariableState.empty vctx, { m with depth := m.depth + 1 }⟩ : InterpreterState vctx) :=
          fun _ _ _ hv => absurd hv (by simp)
        exact ⟨vmL L, ptrL P, f, b0, more, β0, vmL_inj hnd,
          fun c hc => blocksShapedA_sound' hbs hc hall, hfs, hreg, hbl, hp0, h0, hfirst, hrel, hty⟩
      · cases hb
    · cases hb
  · cases hf


/-- The result types of the masked oracle for `pg_apply_1`: its callees (`pg_alloc` and the
    companions) return pointers. -/
def tyPtrAll : ByteArray → Option MTy := fun _ => some .ptr

/-- The masked link of a function that uses the operations of `pg_apply_1`, from its shapes:
    a terminating run of the model with the oracle that masks non-pointer results is VeIR's run.
    With `fn` the emitted `pg_apply_1`, this is the link part of `ApplyLink`; what remains is that
    the model's run agrees with the run-time model `applyOneFn`. -/
theorem funcLinkMask_of_shapedA {M : ModuleEnv vctx} {T : MTy → TypeAttr} {fn : MFunc}
    {L : List (String × ValuePtr)} {P : List (String × BlockPtr)}
    (h : funcShapedA M T tyPtrAll fn L P = true) : FuncLinkMask M T tyPtrAll fn :=
  funcLinkMask_of_shaped (funcShapedA_sound (fun _ => rfl) h)

end PureVeir.Proof
