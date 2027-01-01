module

public import PureVeir.Proof.RcRet.Base
public import PureVeir.Proof.Mpn.KaraVal
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Rules for runs in two modes

The runtime has two theorems for each function: a run **fails or returns** with the property (`Mpn/Rules.lean`), at every fuel; and a run
**returns** with it (`RcRet/Rules.lean`), without fuel. Here `tot : Bool` says which of the two is meant, `true` for the second, so that a
function of the transform is proved once.

* `Runs tot x Q`, `runFn tot`: the property of a run, and the run of a function. `Runs false` is `OkOrFail` of `Proof`, `Runs true` that of
  `RcRet` (`runs_false`, `runs_true`).
* `Safe`, `Enters`, `Exits`, `Safe.step`, `Enters.hop`, `Safe.func`, `runs_call`, `Safe.loop`: the rules, with the text of the two files.
* `arr`, `mix`: arrays as functions of the index, and the array of which the first `j` words are done (`load_arr`, `store_mix`).
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle} {tot : Bool}

/-! ## Two modes -/

/-- The run returns with `Q` (`tot = true`), or it fails or returns with `Q`. -/
def Runs {α : Type} (tot : Bool) (x : Interp α) (Q : α → Prop) : Prop :=
  match tot with
  | true => RcRet.OkOrFail x Q
  | false => OkOrFail x Q

theorem runs_false {α : Type} {x : Interp α} {Q : α → Prop} : Runs false x Q ↔ OkOrFail x Q := Iff.rfl
theorem runs_true {α : Type} {x : Interp α} {Q : α → Prop} : Runs true x Q ↔ RcRet.OkOrFail x Q := Iff.rfl

theorem Runs.ok {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Runs tot (.ok a) Q := by
  cases tot
  · exact OkOrFail.ok h
  · exact RcRet.OkOrFail.ok h

/-- A run that is known to return, as in the models of the kernels, serves in both modes. -/
theorem Runs.of_eq {α : Type} {x : Interp α} {Q : α → Prop} {a : α} (e : x = .ok a) (h : Q a) : Runs tot x Q := by
  subst e; exact .ok h

theorem Runs.bind {γ δ : Type} {x : Interp γ} {f : γ → Interp δ} {Q : γ → Prop} {R : δ → Prop}
    (hx : Runs tot x Q) (hf : ∀ a, Q a → Runs tot (f a) R) : Runs tot (x >>= f) R := by
  cases tot
  · exact OkOrFail.bind hx hf
  · exact RcRet.OkOrFail.bind hx hf

theorem Runs.mono {α : Type} {x : Interp α} {Q Q' : α → Prop} (h : Runs tot x Q) (hq : ∀ a, Q a → Q' a) :
    Runs tot x Q' := by
  cases tot
  · exact OkOrFail.mono h hq
  · exact RcRet.OkOrFail.mono h hq

/-- The run of blocks: at the fuel `F`, or without fuel. -/
noncomputable def runBl (tot : Bool) (T : MTy → TypeAttr) (call : CallOracle) (bs : List MBlock) (F : Nat) (ops : List MOp)
    (term : MTerm) (regs : Regs) (m : MemoryState) : Interp (RuntimeValue × MemoryState) :=
  match tot with
  | true => RcRet.runFrom T call bs F ops term regs m
  | false => runFrom T call bs F ops term regs m

/-- The run of a function: at the fuel `F`, or without fuel. -/
noncomputable def runFn (tot : Bool) (T : MTy → TypeAttr) (call : CallOracle) (F : Nat) (fn : MFunc) : Ext :=
  match tot with
  | true => RcRet.runFuncCFG T call F fn
  | false => runFuncCFG T call F fn

/-! ## Runs of blocks -/

variable {bs : List MBlock} {Q : RuntimeValue × MemoryState → Prop}

/-- Every run from here has the property. -/
def Safe (tot : Bool) (T : MTy → TypeAttr) (call : CallOracle) (bs : List MBlock)
    (Q : RuntimeValue × MemoryState → Prop) (ops : List MOp) (term : MTerm) (regs : Regs) (m : MemoryState) : Prop :=
  ∀ F, Runs tot (runBl tot T call bs F ops term regs m) Q

/-- A jump to the block `l` with the arguments `args`. -/
def Enters (tot : Bool) (T : MTy → TypeAttr) (call : CallOracle) (bs : List MBlock)
    (Q : RuntimeValue × MemoryState → Prop) (regs : Regs) (m : MemoryState) (l : String) (args : List MArg) : Prop :=
  match blockOf bs l, args.mapM (fun a => regs a.1) with
  | some b, some vs =>
    match bindInto regs b.args vs with
    | some regs' => Safe tot T call bs Q b.ops.toList b.term regs' m
    | none => False
  | _, _ => False

/-- The run from the terminator. A condition is a truth value `argBit p`. -/
def Exits (tot : Bool) (T : MTy → TypeAttr) (call : CallOracle) (bs : List MBlock)
    (Q : RuntimeValue × MemoryState → Prop) (regs : Regs) (m : MemoryState) : MTerm → Prop
  | .ret (v, _) => ∃ rv, regs v = some rv ∧ Q (rv, m)
  | .br l args => Enters tot T call bs Q regs m l args
  | .condBr c t ta e ea => ∃ (p : Prop) (_ : Decidable p), regs c = some (argBit p) ∧
      (p → Enters tot T call bs Q regs m t ta) ∧ (¬ p → Enters tot T call bs Q regs m e ea)
  | .switch _ _ _ _ => False
  | .unreachable => False

theorem Enters.jump {regs : Regs} {m : MemoryState} {l : String} {args : List MArg}
    (h : Enters tot T call bs Q regs m l args) (F : Nat) :
    Runs tot (match blockOf bs l, args.mapM (fun a => regs a.1) with
      | some b, some vs =>
        match bindInto regs b.args vs with
        | some regs' => runBl tot T call bs F b.ops.toList b.term regs' m
        | none => .fail none
      | _, _ => .fail none) Q := by
  unfold Enters at h
  split at h
  · split at h
    · exact h F
    · exact h.elim
  · exact h.elim

/-- The equation of one block, for both modes: at the fuel 0 the weak run fails. -/
theorem runBl_step {ops : List MOp} {term : MTerm} {regs : Regs} {m : MemoryState}
    (h : ∀ F, Runs tot (execOps T call ops (regs, m) >>= fun s =>
      termExit s.1 term >>= fun e => match e with
        | .inl rv => .ok (rv, s.2)
        | .inr (l, args) =>
          match blockOf bs l, args.mapM (fun a => s.1 a.1) with
          | some b, some vs =>
            match bindInto s.1 b.args vs with
            | some regs' => runBl tot T call bs F b.ops.toList b.term regs' s.2
            | none => .fail none
          | _, _ => .fail none) Q) : Safe tot T call bs Q ops term regs m := by
  intro F
  cases tot with
  | true =>
    have := h F
    unfold runBl at this ⊢
    simp only at this ⊢
    rw [RcRet.runFrom_succ T call bs F F]; exact this
  | false =>
    unfold runBl at h ⊢
    simp only at h ⊢
    cases F with
    | zero => exact .inl ⟨none, by simp [runFrom]⟩
    | succ F => rw [runFrom_succ]; exact h F

/-- **One block**: its operations end in a state from which the terminator has the property. -/
theorem Safe.step {ops : List MOp} {term : MTerm} {regs : Regs} {m : MemoryState}
    (h : Runs tot (execOps T call ops (regs, m)) fun s => Exits tot T call bs Q s.1 s.2 term) :
    Safe tot T call bs Q ops term regs m := by
  refine runBl_step fun F => h.bind fun s hs => ?_
  obtain ⟨r, m'⟩ := s
  cases term with
  | ret v =>
    obtain ⟨v, t⟩ := v
    obtain ⟨rv, h1, h2⟩ := hs
    have h1 : r v = some rv := h1
    simp only [termExit, h1, Interp.bind_ok]
    exact .ok h2
  | br l args => exact Enters.jump hs F
  | condBr c t ta e ea =>
    obtain ⟨p, hd, h1, h2, h3⟩ := hs
    have h1 : r c = some (argBit p) := h1
    have he : termExit r (.condBr c t ta e ea) = .ok (.inr (if p then (t, ta) else (e, ea))) := by
      simp only [termExit, h1, argBit]
      by_cases hp : p <;> simp [hp]
    dsimp only
    rw [he, Interp.bind_ok]
    by_cases hp : p
    · rw [ite_eq_left hp]; exact Enters.jump (h2 hp) F
    · rw [ite_eq_right hp]; exact Enters.jump (h3 hp) F
  | switch v ty d cases => exact hs.elim
  | unreachable => exact hs.elim

theorem Enters.hop {regs : Regs} {m : MemoryState} {l t : String} {args : List MArg}
    (hb : blockOf bs l = some (hopBlock l t args)) (h : Enters tot T call bs Q regs m t args) :
    Enters tot T call bs Q regs m l [] := by
  simp only [Enters, hb, List.mapM_nil]
  exact Safe.step (.of_eq (a := (regs, m)) rfl h)

/-- **A call**: the entry block, one frame deeper. -/
theorem Safe.func {fn : MFunc} {b : MBlock} {rest : List MBlock} {args : Array RuntimeValue} {m : MemoryState} {regs : Regs}
    {P : MemoryState × Array RuntimeValue → Prop} (hb : fn.blocks = b :: rest) (hr : bindArgs b.args args.toList = some regs)
    (h : Safe tot T call fn.blocks (fun r => P (r.2.popFrame m.depth, #[r.1])) b.ops.toList b.term regs (enter m)) (F : Nat) :
    Runs tot (runFn tot T call F fn args m) P := by
  cases tot
  · show OkOrFail (runFuncCFG T call F fn args m) P
    unfold runFuncCFG
    rw [hb] at h ⊢
    simp only [hr]
    exact OkOrFail.bind (h F) fun r hr => .ok hr
  · show RcRet.OkOrFail (RcRet.runFuncCFG T call F fn args m) P
    unfold RcRet.runFuncCFG
    rw [hb] at h ⊢
    simp only [hr]
    exact RcRet.OkOrFail.bind (h F) fun r hr => .ok hr

/-- **A call in a block**: from the specification `P` of the callee on the arguments. -/
theorem runs_call {r : String} {t : MTy} {f : String} {args : List MArg} {os : List MOp} {regs : Regs} {m : MemoryState}
    {P : MemoryState × Array RuntimeValue → Prop} {R : Regs × MemoryState → Prop} (vs : List RuntimeValue)
    (hv : args.mapM (fun a => regs a.1) = some vs) (hc : Runs tot (call (sym f) vs.toArray m) P)
    (h : ∀ m' rs, P (m', rs) → ∃ v, rs = #[v] ∧ Runs tot (execOps T call os (regs.set r v, m')) R) :
    Runs tot (execOps T call (.call r t f args :: os) (regs, m)) R := by
  rw [execOps_cons]
  simp only [execOp, hv]
  rw [Interp.bind_assoc']
  refine hc.bind fun s hs => ?_
  obtain ⟨m', rs⟩ := s
  obtain ⟨v, rfl, h2⟩ := h m' rs hs
  exact h2

/-- **The loop rule.** `I k` is the invariant at the head with `k` iterations left. -/
theorem Safe.loop {ops : List MOp} {term : MTerm} {I : Nat → Regs → MemoryState → Prop}
    (h0 : ∀ regs m, I 0 regs m → Safe tot T call bs Q ops term regs m)
    (hs : ∀ k, (∀ regs m, I k regs m → Safe tot T call bs Q ops term regs m) →
      ∀ regs m, I (k + 1) regs m → Safe tot T call bs Q ops term regs m) :
    ∀ k regs m, I k regs m → Safe tot T call bs Q ops term regs m
  | 0 => h0
  | k + 1 => hs k (Safe.loop h0 hs k)

/-! ## Arrays as functions -/

/-- `n` words, the word `i` is `g i`. -/
def arr (n : Nat) (g : Nat → Nat) : List Nat := (List.range n).map g

@[simp] theorem arr_length (n : Nat) (g : Nat → Nat) : (arr n g).length = n := by simp [arr]

theorem arr_get {n : Nat} {g : Nat → Nat} {i : Nat} (h : i < (arr n g).length) : (arr n g)[i] = g i := by simp [arr]

theorem arr_congr {n : Nat} {g h : Nat → Nat} (e : ∀ i, i < n → g i = h i) : arr n g = arr n h :=
  List.map_congr_left fun i hi => e i (List.mem_range.mp hi)

theorem arr_getD (n : Nat) (g : Nat → Nat) (i : Nat) (h : i < n) : (arr n g).getD i 0 = g i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h), Option.getD_some, arr_get]

/-- Every list is an array. -/
theorem arr_self (as : List Nat) : arr as.length (as.getD · 0) = as :=
  List.ext_getElem (by simp) fun i h1 h2 => by
    rw [arr_get, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

theorem arr_eq {n : Nat} {as : List Nat} (h : as.length = n) : as = arr n (as.getD · 0) := by
  subst h; exact (arr_self as).symm

theorem arr_add (j k : Nat) (g : Nat → Nat) : arr (j + k) g = arr j g ++ arr k (fun i => g (j + i)) := by
  simp only [arr, List.range_add, List.map_append, List.map_map]; rfl

theorem arr_succ (n : Nat) (g : Nat → Nat) : arr (n + 1) g = arr n g ++ [g n] := by
  simp [arr, List.range_succ]

theorem limbs_arr {n : Nat} {g : Nat → Nat} (h : ∀ i, i < n → g i < 2 ^ 64) : Limbs (arr n g) := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact h i (List.mem_range.mp hi)

/-- The first `j` words are those of `f`, the others those of `g`. -/
def mix (n j : Nat) (f g : Nat → Nat) : List Nat := arr n fun i => if i < j then f i else g i

@[simp] theorem mix_length (n j : Nat) (f g : Nat → Nat) : (mix n j f g).length = n := by simp [mix]

theorem mix_zero (n : Nat) (f g : Nat → Nat) : mix n 0 f g = arr n g := arr_congr fun i _ => by simp
theorem mix_self (n : Nat) (f g : Nat → Nat) : mix n n f g = arr n f := arr_congr fun i h => by simp [h]

theorem mix_split {n j : Nat} (h : j < n) (f g : Nat → Nat) :
    mix n j f g = arr j f ++ (g j :: arr (n - (j + 1)) fun i => g (j + 1 + i)) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = j + 1 + d := ⟨n - (j + 1), by omega⟩
  unfold mix
  rw [arr_add, arr_succ, List.append_assoc, Nat.add_sub_cancel_left]
  congr 1
  · exact arr_congr fun i h => by simp [h]
  · simp only [Nat.lt_irrefl, if_false, List.cons_append, List.nil_append]
    congr 1
    exact arr_congr fun i _ => if_neg (by omega)

section
variable {m m' : MemoryState}

/-- An `i64` load of a word of an array. -/
theorem load_arr {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (hinv : HeapInv m) {a n k : Nat}
    {g : Nat → Nat} (h : WordsAt m a (arr n g)) (hk : k < n) :
    m.llvmLoad (ptrAt (a + 8 * k)) (T (.i 64)) = .ok (.int 64 (.val (BitVec.ofNat 64 (g k)))) := by
  have := load_limb hT hinv h (k := k) (by simpa using hk)
  rwa [arr_get] at this

theorem load_mix {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (hinv : HeapInv m) {a n k : Nat}
    {f g : Nat → Nat} (h : WordsAt m a (mix n k f g)) (hk : k < n) :
    m.llvmLoad (ptrAt (a + 8 * k)) (T (.i 64)) = .ok (.int 64 (.val (BitVec.ofNat 64 (g k)))) := by
  have := load_arr hT hinv h hk
  simpa using this

theorem arr_word {a n k : Nat} {g : Nat → Nat} (h : WordsAt m a (arr n g)) (hk : k < n) : g k < 2 ^ 64 := by
  have := h.2.1 ((arr n g)[k]'(by simpa using hk)) (List.getElem_mem _)
  rwa [arr_get] at this

/-- **A store of the next word** of an array that is changed in place. -/
theorem store_mix (hinv : HeapInv m) {a n j w : Nat} {f g : Nat → Nat} (h : WordsAt m a (mix n j f g)) (hj : j < n)
    (hw : w < 2 ^ 64) (e : w = f j) :
    ∃ m', m.llvmStore (ptrAt (a + 8 * j)) (.int 64 (.val (BitVec.ofNat 64 w))) = .ok m' ∧ Writes m m' (a + 8 * j) 8 ∧
      WordsAt m' a (mix n (j + 1) f g) := by
  subst e
  have hl : LiveHolds m a (8 * n) := by simpa using h.1
  obtain ⟨m', h1, h2, h3⟩ := store_limb hinv (p := a + 8 * j) (hl.sub (by omega) (by omega)) hw
  refine ⟨m', h1, h2, ?_⟩
  have hf := mix_split hj f g
  rw [hf] at h
  obtain ⟨w1, w2⟩ := wordsAt_append h
  rw [arr_length] at w2
  obtain ⟨-, w3⟩ := wordsAt_append (xs := [g j]) w2
  have e : mix n (j + 1) f g = arr j f ++ ([f j] ++ arr (n - (j + 1)) fun i => g (j + 1 + i)) := by
    obtain ⟨d, rfl⟩ : ∃ d, n = j + 1 + d := ⟨n - (j + 1), by omega⟩
    unfold mix
    rw [arr_add, ← List.append_assoc, ← arr_succ, Nat.add_sub_cancel_left]
    congr 1
    · exact arr_congr fun i h => if_pos h
    · exact arr_congr fun i _ => if_neg (by omega)
  rw [e]
  have hl' := h2.live hl
  refine wordsAt_join (hl'.sub (Nat.le_refl _) (by simp; omega)) (h2.wordsAt w1 (.inl (by simp))) ?_
  rw [arr_length]
  refine wordsAt_join (hl'.sub (by omega) (by simp; omega)) h3 (h2.wordsAt w3 (.inr ?_))
  simp
end

end PureVeir.Proof.Mpn.Fft
