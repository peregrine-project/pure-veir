module

public import PureVeir.Proof.SimCfgCases.ModelFuel
public import PureVeir.Proof.LinkMask
import all Init.Internal.Order.Basic
import all Veir.Interpreter.Basic
import all Veir.Interpreter.Calls

/-!
# Completeness of the model for results

The Lean-runtime model `knotCall2SE T (interpretSym M) fns` is sound for VeIR's run of the module
(`knotCall2CE_le_mask`: a result of the model at a fuel is VeIR's result). This file proves the
converse for results, in three layers, each by a fixpoint induction on a `partial_fixpoint` of
VeIR's interpreter (results are admissible: the predicate "a result `ok r` is reached by the
model" holds at `ub none`, the least element):

* the calls (`reachOk_interpretSym`, `reachOk_knot`): a result of `interpretSym M` at a call that
  the guard `G` admits is the model's result at some fuel, given the step for the bodies of the
  module's functions against an oracle whose results the model reaches;
* the blocks (`cfgRev_of_blockRev`): a result of VeIR's `interpretBlockCFG` from a block related
  to a model block is the model's `runFrom` result from that block at every large oracle index
  and block fuel, given the converse link of single blocks (`BlockRev`);
* the functions (`funcRev_of_blockRev`): the same for `interpretFunction` and `runFuncCFG`, from
  the structure of the parsed function (`FuncShapedC`'s entry facts).

The register relation in this direction is `RegsRelB`: `RegsRel` and its converse (a VeIR value
that holds a value is the image of a register of the model that holds it), since VeIR reads the
operands that the model must also hold.

The order of the model's iterates (`fail none` below everything, the owned-only `FLe`) makes a result
reached at one fuel stay at every larger fuel (`ok_stays`, `runFrom_ok_mono`,
`runFuncCFG_ok_mono`, `knot_ok_mono`), so the fuels found for the parts of a run combine.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean.Order

variable {vctx : WfIRContext OpCode}

/-! ## Results that stay -/

theorem FLe.ok_of {α : Type} {x y : Interp α} {r : α} (h : FLe x y) (hx : x = .ok r) :
    y = .ok r := by
  rcases h with h | h
  · rw [hx] at h; cases h
  · rw [← h, hx]

theorem ok_stays {α : Type} {x : Nat → Interp α} (hx : ∀ k, FLe (x k) (x (k + 1))) {k₀ : Nat}
    {r : α} (h : x k₀ = .ok r) : ∀ k, k₀ ≤ k → x k = .ok r := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => exact h
  | succ d ih => exact (hx (k₀ + d)).ok_of (ih (Nat.le_add_right _ _))

theorem knot_ofle_add (T : MTy → TypeAttr) (E : CallOracle) (fns : List MFunc) {i j : Nat}
    (h : i ≤ j) : OFLe (knotCall2SE T E fns i) (knotCall2SE T E fns j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact fun s a m => knotCall2SE_fle_add T E fns i d s a m

theorem knot_ok_mono {T : MTy → TypeAttr} {E : CallOracle} {fns : List MFunc} {i j : Nat}
    (h : i ≤ j) {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (hr : knotCall2SE T E fns i s a m = .ok r) :
    knotCall2SE T E fns j s a m = .ok r :=
  (knot_ofle_add T E fns h s a m).ok_of hr

/-- A result of `runFrom` with the model at oracle index `i` and block fuel `f` stays at every
larger index and fuel. -/
theorem runFrom_ok_mono {T : MTy → TypeAttr} {E : CallOracle} {fns : List MFunc}
    {bs : List MBlock} {ops : List MOp} {term : MTerm} {regs : Regs} {m : MemoryState}
    {r : RuntimeValue × MemoryState} {i f : Nat}
    (h : runFrom T (knotCall2SE T E fns i) bs f ops term regs m = .ok r) :
    ∀ i' f', i ≤ i' → f ≤ f' → runFrom T (knotCall2SE T E fns i') bs f' ops term regs m = .ok r := by
  intro i' f' hi hf
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hf
  have h1 : FLe (runFrom T (knotCall2SE T E fns i) bs f ops term regs m)
      (runFrom T (knotCall2SE T E fns i) bs (f + d) ops term regs m) :=
    runFrom_fuel T (knotCall2SE T E fns i) bs f d ops term regs m
  have h1' : runFrom T (knotCall2SE T E fns i) bs (f + d) ops term regs m = .ok r := h1.ok_of h
  exact (runFrom_fle (knot_ofle_add T E fns hi) bs (f + d) ops term regs m).ok_of h1'

theorem execOps_ok_mono {T : MTy → TypeAttr} {E : CallOracle} {fns : List MFunc}
    {ops : List MOp} {s : Regs × MemoryState} {r : Regs × MemoryState} {i : Nat}
    (h : execOps T (knotCall2SE T E fns i) ops s = .ok r) :
    ∀ i', i ≤ i' → execOps T (knotCall2SE T E fns i') ops s = .ok r :=
  fun _ hi => (execOps_fle (knot_ofle_add T E fns hi) ops s).ok_of h

theorem runFuncCFG_ok_mono {T : MTy → TypeAttr} {E : CallOracle} {fns : List MFunc}
    {fn : MFunc} {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} {i f : Nat}
    (h : runFuncCFG T (knotCall2SE T E fns i) f fn a m = .ok r) :
    ∀ i' f', i ≤ i' → f ≤ f' → runFuncCFG T (knotCall2SE T E fns i') f' fn a m = .ok r := by
  intro i' f' hi hf
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hf
  have h1 := (runFuncCFG_fuel_fle T (knotCall2SE T E fns i) f d fn a m).ok_of h
  exact (runFuncCFG_fle (knot_ofle_add T E fns hi) (f + d) fn a m).ok_of h1

/-! ## The calls -/

/-- **The model `K` reaches the results of the oracle `g`** at the calls that `G` admits. -/
def ReachOk (G : ByteArray → Array RuntimeValue → MemoryState → Prop) (K : Nat → CallOracle)
    (g : CallOracle) : Prop :=
  ∀ s a m r, G s a m → g s a m = .ok r → ∃ k, K k s a m = .ok r

/-- One unfolding of `interpretSym M` with the oracle `g` at the calls of the bodies. -/
def symStep (M : ModuleEnv vctx) (g : CallOracle) (s : ByteArray) (a : Array RuntimeValue)
    (m : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  match M.functions[s]?, M.externals s with
  | some f, _ => interpretFunction (ModuleEnv.funcOp f) a m f.2.1 (some g)
  | none, some e => e a m
  | none, none => .ub none

theorem interpretSym_eq_symStep (M : ModuleEnv vctx) (s : ByteArray) (a : Array RuntimeValue)
    (m : MemoryState) : interpretSym M s a m = symStep M (interpretSym M) s a m := by
  rw [interpretSym.eq_1]; rfl

theorem symStep_le (M : ModuleEnv vctx) {g : CallOracle}
    (hle : ∀ s a m, g s a m ⊑ interpretSym M s a m) (s : ByteArray) (a : Array RuntimeValue)
    (m : MemoryState) : symStep M g s a m ⊑ interpretSym M s a m := by
  rw [interpretSym_eq_symStep]
  unfold symStep
  cases M.functions[s]? with
  | some f => exact interpretFunction_rel hle _ _ _ _
  | none =>
    cases M.externals s with
    | some e => exact PartialOrder.rel_refl
    | none => exact PartialOrder.rel_refl

theorem symStep_ok {M : ModuleEnv vctx} {g : CallOracle}
    (hle : ∀ s a m, g s a m ⊑ interpretSym M s a m) {s : ByteArray} {a : Array RuntimeValue}
    {m : MemoryState} {r : MemoryState × Array RuntimeValue} (h : symStep M g s a m = .ok r) :
    interpretSym M s a m = .ok r := by
  rcases Interp.rel_iff.mp (symStep_le M hle s a m) with h' | h'
  · rw [h] at h'; cases h'
  · rw [← h', h]

/-- **Completeness at the calls, by fixpoint induction on `interpretSym`**: if every unfolding
against an oracle below `interpretSym M` whose results the model reaches has its results reached
by the model, then so has `interpretSym M`. -/
theorem reachOk_interpretSym {M : ModuleEnv vctx}
    {G : ByteArray → Array RuntimeValue → MemoryState → Prop} {K : Nat → CallOracle}
    (hstep : ∀ g : CallOracle, (∀ s a m, g s a m ⊑ interpretSym M s a m) → ReachOk G K g →
      ReachOk G K (symStep M g)) :
    ReachOk G K (interpretSym M) := by
  have key : ∀ s a m, interpretSym M s a m ⊑ interpretSym M s a m ∧
      ∀ r, G s a m → interpretSym M s a m = .ok r → ∃ k, K k s a m = .ok r := by
    refine interpretSym.fixpoint_induct M (fun F => ∀ s a m, F s a m ⊑ interpretSym M s a m ∧
      ∀ r, G s a m → F s a m = .ok r → ∃ k, K k s a m = .ok r) ?_ ?_
    · refine admissible_pi_apply (β := fun _ => Array RuntimeValue → MemoryState →
          Interp (MemoryState × Array RuntimeValue))
        (fun s fs => ∀ a m, fs a m ⊑ interpretSym M s a m ∧
          ∀ r, G s a m → fs a m = .ok r → ∃ k, K k s a m = .ok r) fun s => ?_
      refine admissible_pi_apply (β := fun _ => MemoryState →
          Interp (MemoryState × Array RuntimeValue))
        (fun a fa => ∀ m, fa m ⊑ interpretSym M s a m ∧
          ∀ r, G s a m → fa m = .ok r → ∃ k, K k s a m = .ok r) fun a => ?_
      refine admissible_pi_apply (β := fun _ => Interp (MemoryState × Array RuntimeValue))
        (fun m fm => fm ⊑ interpretSym M s a m ∧
          ∀ r, G s a m → fm = .ok r → ∃ k, K k s a m = .ok r) fun m => ?_
      exact Interp.admissible_of_ub _ ⟨Interp.rel_iff.mpr (.inl rfl), fun r _ h => by cases h⟩
    · intro F hF s a m
      have hle : ∀ s a m, F s a m ⊑ interpretSym M s a m := fun s a m => (hF s a m).1
      have hR : ReachOk G K F := fun s a m r hG h => (hF s a m).2 r hG h
      exact ⟨symStep_le M hle s a m, fun r hG h => hstep F hle hR s a m r hG h⟩
  intro s a m r hG h
  exact (key s a m).2 r hG h

/-! ## The calls of the model -/

/-- The hypotheses of completeness at the calls of the model `knotCall2SE T (interpretSym M) fns`,
for an oracle `g` below `interpretSym M` whose results the model reaches at the calls `G` admits:
the allocator is VeIR's, `pg_apply_1` and the emitted functions are reached (with the model's
guards and result checks), and a runtime entry point's result conforms to its type. -/
structure KnotRevStep (M : ModuleEnv vctx) (T : MTy → TypeAttr) (fns : List MFunc)
    (G : ByteArray → Array RuntimeValue → MemoryState → Prop) (g : CallOracle) : Prop where
  alloc : ∀ a m, symStep M g (sym "pg_alloc") a m = pgAlloc a m
  apply : ∀ a m r, G (sym "pg_apply_1") a m → symStep M g (sym "pg_apply_1") a m = .ok r →
    ∃ k, RtHandlers.applyOneFnP (knotCall2SE T (interpretSym M) fns k) (T (.i 16)) (T .ptr) a m = .ok r ∧
      RsConform T .ptr r.2
  fn : ∀ fn s a m r, s ≠ sym "pg_alloc" → s ≠ sym "pg_apply_1" →
    fns.find? (fun fn => sym fn.name == s) = some fn → G s a m → symStep M g s a m = .ok r →
    (GlobalsOK m ∧ ArgsFitM T fn a) ∧
      ∃ k, runFuncCFG T (knotCall2SE T (interpretSym M) fns k) k fn a m = .ok r ∧
        RsConform T fn.ret r.2
  rt : ∀ s a m r, s ≠ sym "pg_alloc" → s ≠ sym "pg_apply_1" →
    fns.find? (fun fn => sym fn.name == s) = none → G s a m → interpretSym M s a m = .ok r →
    ∃ t, rtTy s = some t ∧ RsConform T t r.2

/-- **Completeness at the calls of the model**: under the hypotheses `KnotRevStep` for every
oracle below `interpretSym M` whose results the model reaches, a result of VeIR's
`interpretSym M` at a call admitted by `G` is the model's result at some fuel. -/
theorem reachOk_knot {M : ModuleEnv vctx} {T : MTy → TypeAttr} {fns : List MFunc}
    {G : ByteArray → Array RuntimeValue → MemoryState → Prop}
    (hstep : ∀ g : CallOracle, (∀ s a m, g s a m ⊑ interpretSym M s a m) →
      ReachOk G (knotCall2SE T (interpretSym M) fns) g → KnotRevStep M T fns G g) :
    ReachOk G (knotCall2SE T (interpretSym M) fns) (interpretSym M) := by
  refine reachOk_interpretSym fun g hle hR s a m r hG h => ?_
  have H := hstep g hle hR
  by_cases h1 : s = sym "pg_alloc"
  · subst h1
    refine ⟨0, ?_⟩
    rw [H.alloc] at h
    simp only [knotCall2SE, ite_true]
    exact h
  by_cases h2 : s = sym "pg_apply_1"
  · subst h2
    obtain ⟨k, hk, hc⟩ := H.apply a m r hG h
    refine ⟨k + 1, ?_⟩
    simp only [knotCall2SE, if_neg h1, ite_true]
    rw [hk]
    simp only
    rw [if_pos hc]
  cases hf : fns.find? (fun fn => sym fn.name == s) with
  | some fn =>
    obtain ⟨hg, k, hk, hc⟩ := H.fn fn s a m r h1 h2 hf hG h
    refine ⟨k + 1, ?_⟩
    simp only [knotCall2SE, if_neg h1, if_neg h2, hf]
    rw [if_pos hg, hk]
    simp only
    rw [if_pos hc]
  | none =>
    have hI := symStep_ok hle h
    obtain ⟨t, ht, hc⟩ := H.rt s a m r h1 h2 hf hG hI
    refine ⟨1, ?_⟩
    simp only [knotCall2SE, if_neg h1, if_neg h2, hf]
    unfold rtCall
    rw [ht]
    simp only
    rw [hI]
    simp only
    rw [if_pos hc]

/-! ## The blocks -/

/-- Register files and VeIR states, both ways: `RegsRel`, and a VeIR value of a name that holds a
value is held by the register of that name. -/
def RegsRelB (vm : VMap) (regs : Regs) (st : InterpreterState vctx) : Prop :=
  RegsRel vm regs st ∧ ∀ s p v, vm s = some p → st.variables.getVar? p = some v → regs s = some v

/-- **The converse link of single blocks**: every block of `bs` has a VeIR block `ptr l`; when
VeIR's `interpretBlock` of it with the oracle `g` ends, from a state related to the model's
registers, the model binds the arguments, its operations end at every large index of the
model's oracles `K` in the same memory, and its exit is VeIR's action: a return of one value that
satisfies `retOK`, or a branch to a block of `bs` with the values of the branch fitting it and
the states related. -/
def BlockRev (g : CallOracle) (K : Nat → CallOracle) (T : MTy → TypeAttr) (Rel : Regs → InterpreterState vctx → Prop)
    (bs : List MBlock) (ptr : String → Option BlockPtr) (retOK : RuntimeValue → Prop) : Prop :=
  ∀ l b, blockOf bs l = some b → ∃ β, ptr l = some β ∧ ∃ hβ : β.InBounds vctx.raw,
    ∀ regs (st : InterpreterState vctx) (vals : Array RuntimeValue) st1 act,
      Rel regs st → ArgsFit (vctx := vctx) β vals.toList →
      interpretBlock β vals st hβ (some g) = .ok (st1, act) →
      ∃ regs' regs1 e, bindInto regs b.args vals.toList = some regs' ∧
        (∃ k₀, ∀ k, k₀ ≤ k → execOps T (K k) b.ops.toList (regs', st.memory) = .ok (regs1, st1.memory)) ∧
        termExit regs1 b.term = .ok e ∧
        (∀ rs, act = .return rs → ∃ rv, rs = #[rv] ∧ e = .inl rv ∧ retOK rv) ∧
        (∀ vs β', act = .branch vs β' → ∃ l' args b', e = .inr (l', args) ∧
          args.mapM (fun a => regs1 a.1) = some vs.toList ∧ ptr l' = some β' ∧
          blockOf bs l' = some b' ∧ Rel regs1 st1 ∧ ArgsFit (vctx := vctx) β' vs.toList)

/-- The conclusion of the converse link of a CFG run from a block. -/
def CfgRevAt (K : Nat → CallOracle) (T : MTy → TypeAttr) (Rel : Regs → InterpreterState vctx → Prop) (bs : List MBlock)
    (ptr : String → Option BlockPtr) (retOK : RuntimeValue → Prop) (β : BlockPtr)
    (vals : Array RuntimeValue) (st : InterpreterState vctx)
    (x : Interp (InterpreterState vctx × Array RuntimeValue)) : Prop :=
  ∀ st' rs, x = .ok (st', rs) →
    ∀ l b regs, blockOf bs l = some b → ptr l = some β → Rel regs st →
      ArgsFit (vctx := vctx) β vals.toList →
      ∃ regs' rv, bindInto regs b.args vals.toList = some regs' ∧ rs = #[rv] ∧ retOK rv ∧
        ∃ i₀ f₀, ∀ i f, i₀ ≤ i → f₀ ≤ f →
          runFrom T (K i) bs f b.ops.toList b.term regs' st.memory = .ok (rv, st'.memory)

/-- **Completeness for the CFG of a function, by fixpoint induction on `interpretBlockCFG`.** -/
theorem cfgRev_of_blockRev {T : MTy → TypeAttr} {E : CallOracle} {fns : List MFunc}
    {g : CallOracle} {Rel : Regs → InterpreterState vctx → Prop} {bs : List MBlock} {ptr : String → Option BlockPtr}
    {retOK : RuntimeValue → Prop}
    (hb : BlockRev (vctx := vctx) g (knotCall2SE T E fns) T Rel bs ptr retOK) :
    ∀ (β : BlockPtr) (vals : Array RuntimeValue) (st : InterpreterState vctx)
      (hβ : β.InBounds vctx.raw),
      CfgRevAt (knotCall2SE T E fns) T Rel bs ptr retOK β vals st
        (interpretBlockCFG β vals st hβ (some g)) := by
  refine interpretBlockCFG.fixpoint_induct (some g)
    (fun F => ∀ β vals st hβ, CfgRevAt (knotCall2SE T E fns) T Rel bs ptr retOK β vals st
      (F β vals st hβ)) ?_ ?_
  · refine admissible_pi_apply (β := fun b => Array RuntimeValue → InterpreterState vctx →
        b.InBounds vctx.raw → Interp (InterpreterState vctx × Array RuntimeValue))
      (fun b fb => ∀ vals st hβ, CfgRevAt (knotCall2SE T E fns) T Rel bs ptr retOK b vals st
        (fb vals st hβ)) fun b => ?_
    refine admissible_pi_apply (β := fun _ => InterpreterState vctx →
        b.InBounds vctx.raw → Interp (InterpreterState vctx × Array RuntimeValue))
      (fun vals fv => ∀ st hβ, CfgRevAt (knotCall2SE T E fns) T Rel bs ptr retOK b vals st
        (fv st hβ)) fun vals => ?_
    refine admissible_pi_apply (β := fun _ =>
        b.InBounds vctx.raw → Interp (InterpreterState vctx × Array RuntimeValue))
      (fun st fs => ∀ hβ, CfgRevAt (knotCall2SE T E fns) T Rel bs ptr retOK b vals st (fs hβ))
      fun st => ?_
    refine admissible_pi_apply (β := fun _ => Interp (InterpreterState vctx × Array RuntimeValue))
      (fun hβ fh => CfgRevAt (knotCall2SE T E fns) T Rel bs ptr retOK b vals st fh) fun hβ => ?_
    exact Interp.admissible_of_ub _ fun st' rs h => by cases h
  · intro F hF β vals st hβ st' rs h l b regs hbl hp hrel hfit
    obtain ⟨β₂, hp₂, hβ₂, hstep⟩ := hb l b hbl
    rw [hp] at hp₂; cases hp₂
    dsimp only at h
    cases hI : interpretBlock β vals st hβ (some g) with
    | ub op => rw [hI] at h; cases h
    | fail op => rw [hI] at h; cases h
    | ok x =>
      obtain ⟨st1, act⟩ := x
      rw [hI] at h
      obtain ⟨regs', regs1, e, hbind, ⟨k₀, hex⟩, hte, hret, hbr⟩ :=
        hstep regs st vals st1 act hrel hfit hI
      cases act with
      | «return» res =>
        simp only [Interp.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rv, rfl, rfl, hok⟩ := hret res rfl
        refine ⟨regs', rv, hbind, rfl, hok, k₀, 1, fun i f hi hf => ?_⟩
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        rw [runFrom_succ, hex i hi]
        simp only [Interp.bind_ok]
        rw [hte]
        rfl
      | branch vs succ =>
        dsimp only at h
        split at h
        · rename_i hsucc
          obtain ⟨l', args, b', rfl, hmap, hp', hb', hrel1, hfit1⟩ := hbr vs succ rfl
          obtain ⟨regs2, rv, hbind2, hrs, hok, i₁, f₁, hrun⟩ :=
            hF succ vs st1 hsucc st' rs h l' b' regs1 hb' hp' hrel1 hfit1
          refine ⟨regs', rv, hbind, hrs, hok, max k₀ i₁, f₁ + 1, fun i f hi hf => ?_⟩
          obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
          rw [runFrom_succ, hex i (by omega)]
          simp only [Interp.bind_ok]
          rw [hte]
          simp only [Interp.bind_ok]
          rw [hb', hmap]
          simp only
          rw [hbind2]
          exact hrun i f' (by omega) (by omega)
        · cases h

/-! ## From operations to blocks -/

/-- The converse link of one operation that is no terminator: when VeIR's step of `o` with the
oracle `g` ends from a state related to the registers, it has no control-flow action, and the
model's step of `mop` ends at every large index of `K` in the same memory with related states. -/
def OpRev (g : CallOracle) (K : Nat → CallOracle) (T : MTy → TypeAttr) (Rel : Regs → InterpreterState vctx → Prop)
    (o : OperationPtr) (ho : o.InBounds vctx.raw) (mop : MOp) : Prop :=
  ∀ regs (st : InterpreterState vctx) st1 act, Rel regs st →
    interpretOpWith (some g) o st ho = .ok (st1, act) →
    act = none ∧ ∃ regs1, (∃ k₀, ∀ k, k₀ ≤ k →
      execOp T (K k) mop (regs, st.memory) = .ok (regs1, st1.memory)) ∧ Rel regs1 st1

/-- The converse link of a terminator: VeIR's step ends with a control-flow action, the memory
unchanged, and the model's exit is that action (`BlockRev`'s two cases). -/
def TermRev (g : CallOracle) (Rel : Regs → InterpreterState vctx → Prop) (bs : List MBlock) (ptr : String → Option BlockPtr)
    (retOK : RuntimeValue → Prop) (o : OperationPtr) (ho : o.InBounds vctx.raw) (term : MTerm) :
    Prop :=
  ∀ regs (st : InterpreterState vctx) st1 act, Rel regs st →
    interpretOpWith (some g) o st ho = .ok (st1, act) →
    ∃ cf e, act = some cf ∧ termExit regs term = .ok e ∧ st1.memory = st.memory ∧
      (∀ rs, cf = .return rs → ∃ rv, rs = #[rv] ∧ e = .inl rv ∧ retOK rv) ∧
      (∀ vs β', cf = .branch vs β' → ∃ l' args b', e = .inr (l', args) ∧
        args.mapM (fun a => regs a.1) = some vs.toList ∧ ptr l' = some β' ∧
        blockOf bs l' = some b' ∧ Rel regs st1 ∧ ArgsFit (vctx := vctx) β' vs.toList)

/-- The converse link of the chain of VeIR operations from `o`: the operations `ops`, then the
terminator `term`. -/
def OpChainRev (g : CallOracle) (K : Nat → CallOracle) (T : MTy → TypeAttr) (Rel : Regs → InterpreterState vctx → Prop)
    (bs : List MBlock) (ptr : String → Option BlockPtr) (retOK : RuntimeValue → Prop) :
    OperationPtr → List MOp → MTerm → Prop
  | o, [], term => ∃ ho : o.InBounds vctx.raw, TermRev g Rel bs ptr retOK o ho term
  | o, mop :: ops, term => ∃ ho : o.InBounds vctx.raw, OpRev g K T Rel o ho mop ∧
      ∃ o', o.getNextOp vctx.raw ho = some o' ∧ OpChainRev g K T Rel bs ptr retOK o' ops term

theorem OpChainRev.inBounds {g : CallOracle} {K : Nat → CallOracle} {T : MTy → TypeAttr}
    {Rel : Regs → InterpreterState vctx → Prop} {bs : List MBlock} {ptr : String → Option BlockPtr} {retOK : RuntimeValue → Prop}
    {o : OperationPtr} {ops : List MOp} {term : MTerm}
    (h : OpChainRev (vctx := vctx) g K T Rel bs ptr retOK o ops term) : o.InBounds vctx.raw := by
  cases ops with
  | nil => exact h.1
  | cons _ _ => exact h.1

/-- **The converse link of a chain of operations.** -/
theorem interpretOpChain_rev {g : CallOracle} {T : MTy → TypeAttr} {E : CallOracle}
    {fns : List MFunc} {Rel : Regs → InterpreterState vctx → Prop} {bs : List MBlock} {ptr : String → Option BlockPtr}
    {retOK : RuntimeValue → Prop} {term : MTerm} :
    ∀ (ops : List MOp) (o : OperationPtr) (ho : o.InBounds vctx.raw),
      OpChainRev (vctx := vctx) g (knotCall2SE T E fns) T Rel bs ptr retOK o ops term →
      ∀ regs st st1 cf, Rel regs st → interpretOpChain o st ho (some g) = .ok (st1, cf) →
      ∃ regs1 e, (∃ k₀, ∀ k, k₀ ≤ k →
          execOps T (knotCall2SE T E fns k) ops (regs, st.memory) = .ok (regs1, st1.memory)) ∧
        termExit regs1 term = .ok e ∧
        (∀ rs, cf = .return rs → ∃ rv, rs = #[rv] ∧ e = .inl rv ∧ retOK rv) ∧
        (∀ vs β', cf = .branch vs β' → ∃ l' args b', e = .inr (l', args) ∧
          args.mapM (fun a => regs1 a.1) = some vs.toList ∧ ptr l' = some β' ∧
          blockOf bs l' = some b' ∧ Rel regs1 st1 ∧ ArgsFit (vctx := vctx) β' vs.toList)
  | [], o, ho, hc, regs, st, st1, cf, hrel, h => by
    obtain ⟨ho', ht⟩ := hc
    rw [interpretOpChain] at h
    obtain ⟨⟨st2, act⟩, hop, h⟩ := Interp.bind_eq_ok h
    obtain ⟨cf', e, rfl, hte, hm, hret, hbr⟩ := ht regs st st2 act hrel hop
    simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨regs, e, ⟨0, fun k _ => ?_⟩, hte, hret, hbr⟩
    rw [execOps_nil, hm]
  | mop :: ops, o, ho, hc, regs, st, st1, cf, hrel, h => by
    obtain ⟨ho', hstep, o', hnext, hc'⟩ := hc
    rw [interpretOpChain] at h
    obtain ⟨⟨st2, act⟩, hop, h⟩ := Interp.bind_eq_ok h
    obtain ⟨rfl, regsA, ⟨kA, hA⟩, hrA⟩ := hstep regs st st2 act hrel hop
    dsimp only at h
    split at h
    · cases h
    · rename_i n hn
      have hnext' : o.getNextOp vctx.raw ho = some o' := hnext
      rw [hnext'] at hn; cases hn
      have ho'' := hc'.inBounds
      obtain ⟨regs1, e, ⟨kB, hB⟩, hte, hret, hbr⟩ :=
        interpretOpChain_rev ops o' ho'' hc' regsA st2 st1 cf hrA h
      refine ⟨regs1, e, ⟨max kA kB, fun k hk => ?_⟩, hte, hret, hbr⟩
      rw [execOps_cons, hA k (by omega)]
      simp only [Interp.bind_ok]
      exact hB k (by omega)

/-- The converse link of the blocks by their parts: the binding of the arguments (VeIR's
`setArgumentValues?` ends, then the model's `bindInto` ends, with related states) and the chain
of operations from the first operation. -/
def BlockOpsRev (g : CallOracle) (K : Nat → CallOracle) (T : MTy → TypeAttr) (Rel : Regs → InterpreterState vctx → Prop)
    (bs : List MBlock) (ptr : String → Option BlockPtr) (retOK : RuntimeValue → Prop) : Prop :=
  ∀ l b, blockOf bs l = some b → ∃ β, ptr l = some β ∧ ∃ hβ : β.InBounds vctx.raw,
    (∀ regs (st : InterpreterState vctx) (vals : Array RuntimeValue) vars, Rel regs st →
      ArgsFit (vctx := vctx) β vals.toList →
      st.variables.setArgumentValues? β vals hβ = some vars →
      ∃ regs', bindInto regs b.args vals.toList = some regs' ∧
        Rel regs' ⟨vars, st.memory⟩) ∧
    ∃ o0, β.getFirstOp vctx.raw hβ = some o0 ∧
      OpChainRev (vctx := vctx) g K T Rel bs ptr retOK o0 b.ops.toList b.term

/-- **`BlockRev` from the converse link of arguments and operations.** -/
theorem blockRev_of_ops {g : CallOracle} {T : MTy → TypeAttr} {E : CallOracle}
    {fns : List MFunc} {Rel : Regs → InterpreterState vctx → Prop} {bs : List MBlock} {ptr : String → Option BlockPtr}
    {retOK : RuntimeValue → Prop}
    (h : BlockOpsRev (vctx := vctx) g (knotCall2SE T E fns) T Rel bs ptr retOK) :
    BlockRev (vctx := vctx) g (knotCall2SE T E fns) T Rel bs ptr retOK := by
  intro l b hb
  obtain ⟨β, hp, hβ, harg, o0, hfirst, hch⟩ := h l b hb
  refine ⟨β, hp, hβ, fun regs st vals st1 act hrel hfit hI => ?_⟩
  unfold interpretBlock at hI
  cases hset : st.variables.setArgumentValues? β vals hβ with
  | none => rw [hset] at hI; cases hI
  | some vars =>
    rw [hset] at hI
    simp only [Interp.liftOption_some, Interp.bind_ok] at hI
    split at hI
    · cases hI
    · rename_i o hh
      rw [hfirst] at hh; cases hh
      obtain ⟨regs', hbind, hrel'⟩ := harg regs st vals vars hrel hfit hset
      obtain ⟨regs1, e, hex, hte, hret, hbr⟩ :=
        interpretOpChain_rev _ o0 hch.inBounds hch regs' ⟨vars, st.memory⟩ st1 act hrel' hI
      exact ⟨regs', regs1, e, hbind, hex, hte, hret, hbr⟩

/-! ## The functions -/

/-- **Completeness for a function**: from the converse link of its blocks and the entry facts of
the parsed function (`FuncShapedC`'s), a result of VeIR's `interpretFunction` with the oracle `g`
at arguments that fit the parameters is the result of the model's `runFuncCFG` at every large
oracle index and block fuel, a single value that satisfies `retOK`. -/
theorem funcRev_of_blockRev {T : MTy → TypeAttr} {E : CallOracle} {fns : List MFunc}
    {g : CallOracle} {Rel : Regs → InterpreterState vctx → Prop} {fn : MFunc} {ptr : String → Option BlockPtr}
    {retOK : RuntimeValue → Prop}
    (hb : BlockRev (vctx := vctx) g (knotCall2SE T E fns) T Rel fn.blocks ptr retOK)
    {f : {op : OperationPtr // op.InBounds vctx.raw ∧ (FunctionOp.of? op vctx.raw).isSome}}
    (hreg : f.1.getNumRegions vctx.raw f.2.1 = 1)
    {b0 : MBlock} {more : List MBlock} (hbs : fn.blocks = b0 :: more) {β0 : BlockPtr}
    (hp0 : ptr b0.label = some β0) (h0 : β0.InBounds vctx.raw)
    (hfirst : ((ModuleEnv.funcOp f).getFunctionBody!).getFirstBlock! vctx.raw = some β0)
    {m : MemoryState}
    (hrel0 : Rel (fun _ => none) ⟨VariableState.empty vctx, { m with depth := m.depth + 1 }⟩)
    (hfit0 : ∀ args : Array RuntimeValue, ArgsFitM T fn args →
      ArgsFit (vctx := vctx) β0 args.toList)
    {a : Array RuntimeValue} {r : MemoryState × Array RuntimeValue}
    (hfit : ArgsFitM T fn a)
    (h : interpretFunction (ModuleEnv.funcOp f) a m f.2.1 (some g) = .ok r) :
    (∃ rv, r.2 = #[rv] ∧ retOK rv) ∧ ∃ i₀ f₀, ∀ i fu, i₀ ≤ i → f₀ ≤ fu →
      runFuncCFG T (knotCall2SE T E fns i) fu fn a m = .ok r := by
  unfold interpretFunction at h
  rw [dif_neg (by rw [hreg]; decide)] at h
  unfold interpretRegion at h
  split at h
  · rename_i hh
    rw [← RegionPtr.getFirstBlock!_eq_getFirstBlock,
      ← FunctionOp.getFunctionBody!_eq_getFunctionBody] at hh
    rw [hfirst] at hh; cases hh
  · rename_i blk hh
    rw [← RegionPtr.getFirstBlock!_eq_getFirstBlock,
      ← FunctionOp.getFunctionBody!_eq_getFunctionBody] at hh
    rw [hfirst] at hh; cases hh
    dsimp only at h
    obtain ⟨⟨st', rs⟩, hcfg, hret⟩ := Interp.bind_eq_ok h
    cases hret
    have hb0 : blockOf fn.blocks b0.label = some b0 := by
      rw [hbs]; simp [blockOf]
    obtain ⟨regs', rv, hbind, hrs, hok, i₀, f₀, hrun⟩ :=
      cfgRev_of_blockRev hb β0 a _ h0 st' rs hcfg b0.label b0 (fun _ => none) hb0 hp0 hrel0
        (hfit0 a hfit)
    subst hrs
    refine ⟨⟨rv, rfl, hok⟩, i₀, f₀, fun i fu hi hf => ?_⟩
    unfold runFuncCFG
    rw [hbs]
    simp only
    rw [bindArgs_eq_bindInto, hbind]
    simp only
    rw [show b0 :: more = fn.blocks from hbs.symm, hrun i fu hi hf]
    rfl

end PureVeir.Proof
