module

public import PureVeir.Proof.Arena.HmEval
public import PureVeir.Proof.Arena.Start
public import PureVeir.Proof.RcEval.Sound
import all Veir.Interpreter.Memory

/-!
# The premise `hm` by the evaluator of the kernel-evaluator development

`runM` searches all objects that ever existed at every access. `evalM` runs the same functions on the
memory `KM` of `RcEval/Eval.lean`, which keeps the live objects only. If it returns, `runM` does
(`evalM_sound`), so the premise `hm` holds (`hm_of_eval`), for every start memory `m` with the address
`m.nextBase` of the first new object. It has no `addressof`, `alloca`, `memcpy` and no call of a pointer, so
it returns `none` at the creation and at the application of a closure.
-/

@[expose] public section

namespace PureVeir.Proof.ArenaHm

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcLink PureVeir.Proof.RcEval
open PureVeir.Proof.Arena (runG runM modelMem ovfSym modelMem_nb modelMem_inv modelMem_dead hm_of_run)

/-- The linked multiplication. -/
def evalOvf (args : List KV) (k : KM) : Option (KV × KM) :=
  match args with
  | [.i 64 x, .i 64 y] => if x * y < 2 ^ 63 then some (.p (boxWord (x * y)), k) else none
  | _ => none

/-- The run `runM`, on the memory `KM`. -/
def evalM (F : Nat) (t : List (ByteArray × MFunc)) : Nat → KCall
  | 0 => fun _ _ _ => none
  | n + 1 => fun f a k =>
    if sym f = sym "pg_dec" then evalFn (evalM F t n) (F + 6) decFnLit a k
    else if sym f = sym "pg_inc" then evalFn (evalM F t n) (F + 4) incFnLit a k
    else if sym f = sym "pg_free" then match a with
      | [.p a] => match k.free a with
        | some k => some (.p a, k)
        | none => none
      | _ => none
    else if sym f = sym "pg_alloc" then match a with
      | [.i 64 s] => match k.alloc s with
        | some (k, a) => some (.p a, k)
        | none => none
      | _ => none
    else match t.find? (fun q => q.1 == sym f) with
      | some q => evalFn (evalM F t n) F q.2 a k
      | none => if sym f = ovfSym then evalOvf a k else none

variable {n₀ d₀ B : Nat} {k k' : KM} {m : MemoryState} {T : MTy → TypeAttr} {F : Nat}
  {t : List (ByteArray × MFunc)}

theorem fnTy_none (fn : MFunc) : fnTy (fun _ => none) fn = true := by
  simp only [fnTy, List.all_eq_true]
  intro b _ o _
  cases o <;> rfl

/-- A returning run of a function is a run with the oracle. -/
theorem evalFn_run (hT : TOK T) {call : KCall} {oc : CallOracle} (hc : CallOk n₀ d₀ B (fun _ => none) call oc)
    {fn : MFunc} {args : List KV} {v : KV} {rvs : List RuntimeValue} (h : evalFn call F fn args k = some (v, k'))
    (hv : VRs args rvs) (hm : MR n₀ d₀ B k m) (hd : d₀ ≤ m.depth) :
    ∃ m' rv, runFuncCFG T oc F fn rvs.toArray m = .ok (m', #[rv]) ∧ VR v rv ∧ MR n₀ d₀ B k' m' ∧
      m'.depth = m.depth := by
  have hf := fnTy_none fn
  unfold evalFn at h
  split at h
  · rename_i b more hbs
    split at h
    · split at h
      · rename_i e he
        split at h
        · rename_i v1 k1 hrun
          split at h
          · cases h
            obtain ⟨regs, h1, h2⟩ := bindK_sound (ER.nil fun _ => none) he hv
            obtain ⟨rv, m1, h3, h4, h5, h6⟩ := evalFrom_sound hT hc hf
              (List.all_eq_true.mp hf b (by rw [hbs]; exact List.mem_cons_self)) hrun h2 (hm.depth (m.depth + 1))
              (Nat.le_succ_of_le hd)
            refine ⟨m1.popFrame m.depth, rv, ?_, h4, h5.popFrame hd, rfl⟩
            unfold runFuncCFG
            rw [hbs]
            simp only [bindArgs_eq_bindInto, h1]
            rw [← hbs, h3]; rfl
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- **If the evaluator returns, the model returns the same.** -/
theorem evalM_sound (hT : TOK T) : ∀ {n : Nat} {f : String} {args : List KV} {k k' : KM} {v : KV}
    {rvs : List RuntimeValue} {m : MemoryState}, evalM F t n f args k = some (v, k') → VRs args rvs →
    MR n₀ d₀ B k m → d₀ ≤ m.depth →
    ∃ m' rv, runM T F t n (sym f) rvs.toArray m = .ok (m', #[rv]) ∧ VR v rv ∧ MR n₀ d₀ B k' m' ∧
      m'.depth = m.depth
  | 0, _, _, _, _, _, _, _, h, _, _, _ => by cases h
  | n + 1, f, args, k, k', v, rvs, m, h, hv, hm, hd => by
    have hc : CallOk n₀ d₀ B (fun _ => none) (evalM F t n) (runM T F t n) :=
      fun h1 _ _ h4 h5 h6 => evalM_sound hT h1 h4 h5 h6
    simp only [evalM] at h
    simp only [runM, runG]
    split at h
    · rename_i h1; rw [ite_eq_left h1]; exact evalFn_run hT hc h hv hm hd
    rename_i h1; rw [ite_eq_right h1]
    split at h
    · rename_i h2; rw [ite_eq_left h2]; exact evalFn_run hT hc h hv hm hd
    rename_i h2; rw [ite_eq_right h2]
    split at h
    · rename_i h3; rw [ite_eq_left h3]
      split at h
      · obtain ⟨_, _, rfl, ⟨hs, rfl⟩, hv1⟩ := hv.cons
        obtain rfl := hv1.nil
        split at h
        · rename_i k1 ha
          cases h
          obtain ⟨m', g2, g3, g4⟩ := hm.free ha
          exact ⟨m', _, g2, ⟨hs, rfl⟩, g3, g4⟩
        · cases h
      · cases h
    rename_i h3; rw [ite_eq_right h3]
    split at h
    · rename_i h4; rw [ite_eq_left h4]
      split at h
      · obtain ⟨_, _, rfl, ⟨hs, rfl⟩, hv1⟩ := hv.cons
        obtain rfl := hv1.nil
        split at h
        · rename_i k1 a ha
          cases h
          obtain ⟨g1, m', g2, g3, g4⟩ := hm.alloc ha hs
          exact ⟨m', _, g2, ⟨g1, rfl⟩, g3, g4⟩
        · cases h
      · cases h
    rename_i h4; rw [ite_eq_right h4]
    split at h
    · rename_i q hq
      rw [hq]; exact evalFn_run hT hc h hv hm hd
    · rename_i hq
      rw [hq]
      split at h
      · rename_i h5
        simp only [ite_eq_left h5]
        unfold evalOvf at h
        split at h
        · rename_i x y
          obtain ⟨_, _, rfl, ⟨hx, rfl⟩, hv1⟩ := hv.cons
          obtain ⟨_, _, rfl, ⟨hy, rfl⟩, hv2⟩ := hv1.cons
          obtain rfl := hv2.nil
          split at h
          · rename_i hs
            cases h
            refine ⟨m, .addr (.val (ptrAt (boxWord (x * y)))), ?_, ⟨by unfold boxWord; omega, rfl⟩, hm, rfl⟩
            have := ovfMulModel_small (x := BitVec.ofNat 64 x) (y := BitVec.ofNat 64 y)
              (by rw [ofNat_toNat_lt hx, ofNat_toNat_lt hy]; exact hs) m
            rw [ofNat_toNat_lt hx, ofNat_toNat_lt hy] at this
            exact this
          · cases h
        · cases h
      · cases h

/-- The start memory of the evaluator: no object, the next address `b`. -/
def startK (b : Nat) : KM := ⟨b, b, 2 ^ 62, 0, []⟩

/-- **The premise `hm` from a returning evaluation**: `j = 0` for the borrowing emitter, `j = 4` for the reuse
    emitter. -/
theorem hm_of_eval (hT : TOK T) {m : MemoryState} (hinv : HeapInv m) {j n : Nat} {f : String}
    (h : (evalM (F + j) t n f [] (startK m.nextBase)).isSome = true) :
    ∃ fi f' n' r, @knotRC OvfRt.model T fi (fueled (f' + j) t) n' (sym f) #[] (modelMem (2 ^ 62) m) = .ok r := by
  obtain ⟨⟨v, k'⟩, h⟩ := Option.isSome_iff_exists.mp h
  have hs := mr_start (m := modelMem (2 ^ 62) m) (modelMem_inv hinv) modelMem_nb
    (lim := 2 ^ 62) (by decide) (Nat.le_refl _) (fun o ho _ _ _ => modelMem_dead ho)
  obtain ⟨m', rv, h1, -⟩ := evalM_sound hT (rvs := []) h trivial hs (Nat.le_refl _)
  exact hm_of_run h1

end PureVeir.Proof.ArenaHm
