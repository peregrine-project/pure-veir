module

public import PureVeir.Proof.RcMain.PrimKnot
public import PureVeir.Proof.RCCloN
public import PureVeir.Compiler.EmitRC
public meta import Lean.Elab.Tactic.Basic
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic
import all Init.Prelude
import all Init.Core
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Basic
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.ByteArray.Basic
import all Init.Data.Array.Basic

/-!
# The functions the emitter adds, as literals

The knot's table (`tableC`) holds literal functions: `applyRCLit`, the companions `cloLitN`, the
builtins `primLit`. Here they are proved to be what the emitter emits, for every program:

* `applyFnRC_eq`, `applyFn_ok`, `incFn_ok`, `decFn_ok`, `compileBuiltin_eq`: by evaluation in the
  kernel (`kernel_refl`; the program occurs only in the context, which these generators do not read);
* `compileClo_eq`: `compileClo` emits `cloLitN` for every number `n ≥ 1` of object parameters.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

/-- Close an equation by reflexivity, checked by the kernel only. -/
elab "kernel_refl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t ← Lean.instantiateMVars (← g.getType)
  let some (_, l, _) := t.eq? | throwError "kernel_refl: not an equation"
  g.assign (← Lean.Meta.mkEqRefl l)

theorem applyFnRC_eq (P : IProg) : applyFnRC P = .ok applyRCLit := by kernel_refl

/-- The names of the functions that the module has besides those of the program. -/
def okName (s : String) : Except CompileError MFunc → Bool
  | .ok fn => fn.name == s
  | .error _ => false

theorem okName_sound {s : String} {r : Except CompileError MFunc} (h : okName s r = true) :
    ∃ fn, r = .ok fn ∧ fn.name = s := by
  cases r with
  | ok fn => exact ⟨fn, rfl, by simpa [okName] using h⟩
  | error e => cases h

theorem applyFn_name (P : IProg) : okName "pg_apply_1" (applyFn P) = true := by kernel_refl
theorem incFn_name (P : IProg) : okName "pg_inc" (incFn P) = true := by kernel_refl
theorem decFn_name (P : IProg) : okName "pg_dec" (decFn P) = true := by kernel_refl

/-- The builtins of `natPrimsN` are not fixed-width operations. (From Lean 4.37 on the kernel does not
    evaluate `uintOp?`.) -/
theorem uintOp?_natPrimsN {f : Name} (hf : f ∈ natPrimsN) : uintOp? f = none := by
  revert f
  simp only [natPrimsN, natPrimsI, natCalls, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> simp [uintOp?, uintWidth?]

/-- The emitted function of each operation on words is its literal: one evaluation for each name of the list. -/
theorem compileBuiltin_word (P : IProg) : ∀ f ∈ PureVeir.Proof.Word.natPrimsW, compileBuiltin P f = .ok ((primLit f).getD default) := by
  simp only [PureVeir.Proof.Word.natPrimsW, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
    List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> (simp only [compileBuiltin, uintOp?, uintWidth?, Option.map_some]; kernel_refl)

/-- **The emitted function of each builtin of `natPrimsC` is its literal.** -/
theorem compileBuiltin_eq (P : IProg) {f : Name} (hf : f ∈ natPrimsC) :
    compileBuiltin P f = .ok ((primLit f).getD default) := by
  rcases List.mem_append.mp hf with h | h
  case inr => exact compileBuiltin_word P f h
  unfold compileBuiltin
  rw [uintOp?_natPrimsN h]
  clear hf
  revert f
  simp only [natPrimsN, natPrimsI, natCalls, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> kernel_refl

theorem builtinSig_natPrimsC {f : Name} (hf : f ∈ natPrimsC) : (builtinSig f).isSome = true := by
  refine natPrimsC_cases (P := fun f => (builtinSig f).isSome = true) ?_
    (fun e he => by rw [builtinSig_call e he]; rfl) (fun h => by rw [h.sig]; rfl) hf
  simp only [natPrimsI, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> rfl

/-! ## The companions -/

variable {ctx : FnCtx}

/-- A run of a bind from the run of its first part. -/
theorem bind_run {α β : Type} {g : GenM α} {f : α → GenM β} {fs fs' : FnState} {ms ms' : ModState}
    {a : α} (h : g ctx fs ms = .ok ((a, fs'), ms')) : (g >>= f) ctx fs ms = f a ctx fs' ms' := by
  change (do let ((a, fs'), ms') ← g ctx fs ms; f a ctx fs' ms') = _
  rw [h]; rfl

/-- A loop whose steps run through the states `A k`, `F k`. -/
theorem forIn'_run {σ : Type} {ms : ModState} (A : Nat → σ) (F : Nat → FnState) :
    ∀ (len s : Nat) (f : (k : Nat) → k ∈ List.range' s len → σ → GenM (ForInStep σ)),
      (∀ k h, f k h (A k) ctx (F k) ms = .ok ((.yield (A (k + 1)), F (k + 1)), ms)) →
      (forIn' (List.range' s len) (A s) f) ctx (F s) ms = .ok ((A (s + len), F (s + len)), ms)
  | 0, s, f, _ => by simp only [List.range'_zero, List.forIn'_nil]; rfl
  | len + 1, s, f, h => by
    simp only [List.range'_succ, List.forIn'_cons]
    rw [bind_run (h s (by simp))]
    have := forIn'_run A F len (s + 1) (fun k hk st => f k (by simp only [List.range'_succ]; exact List.mem_cons_of_mem _ hk) st)
      (fun k hk => h k _)
    rw [show s + 1 + len = s + (len + 1) by omega] at this
    exact this

/-- The counter after the loads of `k` words. -/
def cloNext (k : Nat) : Nat := if k = 0 then 1 else 2 * k

/-- The state of the companion's generator after the loads of `k` words. -/
def cloState (k : Nat) : FnState :=
  { next := cloNext k, curArgs := [("x0", .ptr)], ops := (cloLoads k).toArray }

theorem cloLoad_run (ms : ModState) (k : Nat) :
    (loadAt .ptr "x0" (8 * k)) ctx (cloState k) ms = .ok ((cloV k, cloState (k + 1)), ms) := by
  cases k with
  | zero => rfl
  | succ k =>
    have h0 : ((8 * (k + 1) == 0) : Bool) = false := by simp
    unfold loadAt at_
    simp only [h0]
    have e1 : cloNext (k + 1) = 2 * (k + 1) := by simp [cloNext]
    have e2 : cloNext (k + 1 + 1) = 2 * (k + 1) + 1 + 1 := by simp [cloNext]; omega
    unfold cloState
    rw [e1, e2]
    have e3 : (cloLoads (k + 1 + 1)).toArray = ((cloLoads (k + 1)).toArray.push
        (MOp.gep (cloA (k + 1)) "x0" ((8 * (k + 1) : Nat) : Int))).push
        (MOp.load (cloV (k + 1)) MTy.ptr (cloA (k + 1))) := by
      apply Array.toList_inj.1
      rw [cloLoads]
      simp [cloLoad]
    rw [e3]
    rfl

/-- **The companion `compileClo` emits is `cloLitN`**, for `n ≥ 1` object parameters and an object
    result; the module state does not change. -/
theorem compileClo_eq {P : IProg} {f : Name} {d : Decl .impure} {ps : List RTy}
    (hs : SigT P f d ps .obj) (hobj : ∀ t ∈ ps, t = .obj) (hn : 0 < ps.length) (ms : ModState) :
    compileClo P ms f = .ok (cloLitN (mangle (nameStr f)) ps.length, ms) := by
  have hrun : ∀ (g : GenM Unit) (fs' : FnState),
      g (dummyCtx P f) { curArgs := [("x0", .ptr)] } ms = .ok (((), fs'), ms) →
      runFn (dummyCtx P f) ms [("x0", .ptr)] g = .ok (fs'.blocks.toList, ms) := by
    intro g fs' h
    change (do let ((_, fs), ms) ← g (dummyCtx P f) { curArgs := [("x0", .ptr)] } ms
               pure (fs.blocks.toList, ms)) = _
    rw [h]; rfl
  unfold compileClo
  dsimp only
  let fin : FnState :=
    FnState.mk (2 * ps.length + 1) #[cloBlockN (mangle (nameStr f)) ps.length] "dead" [] #[]
  rw [hrun _ fin ?_]
  · rfl
  · rw [bind_run (sigOf_runT (ctx := dummyCtx P f) rfl hs _ _)]
    dsimp only
    rw [bind_run (fresh_run _ _ _)]
    have hloop := forIn'_run (ctx := dummyCtx P f) (ms := ms) (fun k => (cloArgs k).toArray) cloState
      ps.length 0 (fun k hk vs => loadAt .ptr "x0" (8 * k) >>= fun l =>
        coerce l .obj (ps[k]'(by simpa using hk)) >>= fun c =>
          pure (.yield (vs.push (c, (ps[k]'(by simpa using hk)).mty)))) (by
        intro k hk
        have hk' : k < ps.length := by simpa using hk
        have ho : ps[k] = .obj := hobj _ (List.getElem_mem hk')
        rw [bind_run (cloLoad_run ms k)]
        simp only [ho]
        show Except.ok _ = _
        simp [cloArgs, RTy.mty])
    simp only [Nat.zero_add] at hloop
    have hnext : cloNext ps.length = 2 * ps.length := by unfold cloNext; rw [ite_eq_right (by omega)]
    have hrng : ∀ (F : (k : Nat) → k ∈ [:ps.length] → Array MArg → GenM (ForInStep (Array MArg))),
        forIn' [:ps.length] #[] F = forIn' (List.range' 0 ps.length) #[]
          (fun k hk vs => F k (Std.Legacy.Range.mem_of_mem_range' (by simpa using hk)) vs) := by
      intro F
      rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
      simp [Std.Legacy.Range.size]
    rw [hrng]
    refine (bind_run (a := (cloArgs ps.length).toArray) (fs' := cloState ps.length) (ms' := ms) hloop).trans ?_
    show Except.ok _ = _
    simp [cloState, hnext, fin, cloBlockN, nm, RTy.mty]
    rfl

end PureVeir.Proof.RcMain
