module

public import PureVeir.WeakForm.RcPass
public import PureVeir.Proof.KnotClo
import all Veir.Interpreter.Memory

/-!
# λpure to memory, on the route without counts

A world is a memory with `HeapInv`; a later world is an extension of the memory (`Extends`). The application of `c` to `x` is
the call of `pg_apply_1`. No object is freed on this route, so no count and no ownership is in the statement.

* `memStr call`: this structure, for a call oracle.
* `memMor`: with the specification `ApplySpec` of `pg_apply_1` at each fuel, `RObj` is a morphism from λpure. The closure
  may be any partial application of a declaration with code, also one that the program got as an argument or made.
* `knotRun`: for a linked program (`KnotLinked2`), at each nesting bound `k`.
* `main_apply`: the theorem that a reader wants: if the source program returns a function, then `pg_apply_1` on the
  result of the emitted program, in each memory where it still represents the function and on each representation of an argument,
  gives the result of the source, if it succeeds.
* `weak_form`: a chain of passes down to λpure, then this one.
* `Linked.nil`, `run_nil_fails`: the statement does not say that the code is there or that a run returns.
* `apply_reflects_of_result`: if the source has a result, each result of the target represents it.
* `memMor_not_reflects`: the morphism does not reflect application, since the word 1 represents three values.
-/

@[expose] public section

namespace PureVeir.WeakForm

open Veir Veir.Data Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof

/-- What a call that succeeds returns: one pointer, in an extension of the memory with the invariant, and `Q`. -/
def RetIn (m : MemoryState) (Q : {m : MemoryState // HeapInv m} → Pointer → Prop)
    (r : MemoryState × Array RuntimeValue) : Prop :=
  Extends m r.1 ∧ ∃ (h : HeapInv r.1) (p : Pointer), r.2 = #[.addr (.val p)] ∧ Q ⟨r.1, h⟩ p

theorem RetIn.mono {m : MemoryState} {Q Q' : {m : MemoryState // HeapInv m} → Pointer → Prop}
    (hQ : ∀ w r, Q w r → Q' w r) {r : MemoryState × Array RuntimeValue} (h : RetIn m Q r) : RetIn m Q' r :=
  let ⟨h1, h2, p, h3, h4⟩ := h
  ⟨h1, h2, p, h3, hQ _ _ h4⟩

/-- **The memory as a structure with worlds**: application is the call of `pg_apply_1`. -/
abbrev memStr (call : CallOracle) : KStr.{0, 0} where
  W := {m : MemoryState // HeapInv m}
  V := Pointer
  le m m' := Extends m.1 m'.1
  refl m := Extends.refl m.1
  trans := Extends.trans
  app m _ c x Q := OkOrFail (call (sym "pg_apply_1") #[.addr (.val c), .addr (.val x)] m.1) (RetIn m.1 Q)
  mono hQ h := h.mono fun _ h => h.mono hQ

/-- The emitted program with the symbol `s`, without arguments. -/
abbrev memRun (call : CallOracle) (s : ByteArray) : KRun.{0, 0} where
  str := memStr call
  main m _ Q := OkOrFail (call s #[] m.1) (RetIn m.1 Q)
  mono hQ h := h.mono fun _ h => h.mono hQ

/-- Only a partial application can be applied. -/
theorem applyVal_one_inv {P : IProg} {n : Nat} {f a v : IVal} (h : applyVal P n f [a] = .ok v) :
    ∃ k g us ar, n = k + 1 ∧ f = .pap g us ∧ P.arity? g = some ar := by
  cases n with
  | zero => simp [applyVal] at h
  | succ k =>
    cases f with
    | pap g us =>
      cases har : P.arity? g with
      | none => simp [applyVal, har] at h
      | some ar => exact ⟨k, g, us, ar, rfl, rfl, har⟩
    | _ => simp [applyVal] at h

section
variable {R : RtCtx} {P : IProg} {call : CallOracle}

/-- **The value relation is a morphism from λpure to the memory**, for every closure. -/
def memMor (hS : ∀ n, ApplySpec R P call n) (har : ∀ g ar, P.arity? g = some ar → R.arity g = ar) :
    KMor (pureStr P) (memStr call) where
  γ m v p := RObj R m.1 v p.address.toNat
  later h := RObj_mono_ext h _ _
  cost _ _ B := B = 0
  compat := by
    rintro ⟨m, hm⟩ f c a x r hf ha ⟨n, h⟩
    obtain ⟨k, g, us, ar, rfl, rfl, hg⟩ := applyVal_one_inv h
    have hlt : us.length < R.arity g := by
      have h1 := hf
      rw [RObj] at h1
      exact h1.2.2
    refine ⟨0, rfl, (hS k m g us a r c x hm hf ha hlt (by rw [hg, har g ar hg]) h).mono ?_⟩
    rintro ⟨m', rs⟩ ⟨he, hi, rv, hr, hv⟩
    obtain ⟨p, rfl⟩ := rv_obj_addr hv
    exact ⟨he, hi, p, hr, he, hv⟩

/-- **Reflection fails**: a pointer represents more than one value. The word 1 is the erased value, the number 0 and each
    constructor of index 0 without fields. If the application of `f` to the number 0 runs in the target and the source has no
    result on the erased value, the result of the target on (`f`, erased) comes from no result of the source. -/
theorem memMor_not_reflects {hS : ∀ n, ApplySpec R P call n} {har : ∀ g ar, P.arity? g = some ar → R.arity g = ar}
    {m : {m : MemoryState // HeapInv m}} {f : IVal} {c x : Pointer} (hc : (memMor hS har).γ m f c)
    (hx : x.address.toNat = boxWord 0) (hsrc : ∀ v, ¬ (pureStr P).app f .erased v)
    {r : MemoryState × Array RuntimeValue} (hrun : call (sym "pg_apply_1") #[.addr (.val c), .addr (.val x)] m.1 = .ok r) :
    (memMor hS har).γ m .erased x ∧ (memMor hS har).γ m (.num 0) x ∧
      ¬ ∀ {f c a x r}, (memMor hS har).γ m f c → (memMor hS har).γ m a x →
        call (sym "pg_apply_1") #[.addr (.val c), .addr (.val x)] m.1 = .ok r → ∃ v, (pureStr P).app f a v := by
  have h1 : (memMor hS har).γ m .erased x := by
    show RObj R m.1 .erased _
    rw [RObj]; exact hx
  refine ⟨h1, ?_, fun h => ?_⟩
  · show RObj R m.1 (.num 0) _
    rw [RObj]; exact .inl ⟨by decide, hx⟩
  · obtain ⟨v, hv⟩ := h hc h1 hrun
    exact hsrc v hv
end

/-! ## The emitted program -/

/-- What the instance needs of the emitted program: the premises of `pure_veir_correct2` that speak of the model. -/
structure Linked (T : MTy → TypeAttr) (R : RtCtx) (P : IProg) (fns : List MFunc) : Prop where
  tptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa
  tint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩
  rar : ∀ g ar, P.arity? g = some ar → R.arity g = ar
  rclo : ∀ f d, ObjSig P f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo")
  arAll : ∀ g ar, P.arity? g = some ar → ar < 2 ^ 16
  linked : KnotLinked2 R P fns

section
variable {T : MTy → TypeAttr} {R : RtCtx} {P : IProg} {fns : List MFunc}

/-- `pg_apply_1` has its specification at each nesting bound and each fuel. -/
theorem Linked.applySpec (H : Linked T R P fns) (k n : Nat) : ApplySpec R P (knotCall2 T R P fns k) n := by
  obtain ⟨pa, hT⟩ := H.tptr
  obtain ⟨sg8, hT8⟩ := H.tint 8
  obtain ⟨sg16, hT16⟩ := H.tint 16
  obtain ⟨sg32, hT32⟩ := H.tint 32
  obtain ⟨sg64, hT64⟩ := H.tint 64
  intro m f us v w c x hinv hc hx hlt hP hsrc
  have hne : sym "pg_apply_1" ≠ sym "pg_alloc" := fun h => by
    have := sym_inj h; simp at this
  cases k with
  | zero => exact .inl ⟨none, by simp [knotCall2, hne]⟩
  | succ k =>
    simp only [knotCall2, hne, ite_false, ite_true]
    exact (pg_apply_1_total hT16 hT hinv hc hx hlt (H.arAll f _ hP) hP
      ((knot2 hT hT8 hT64 hT16 hT32 H.rar H.rclo H.arAll H.linked n).2 k f) hsrc).mono
      fun r ⟨he, hi, q, hq, hr⟩ => ⟨he, hi, .addr (.val q), hq, hr⟩

/-- **The emitter without counts as a pass in the weak form**, at each nesting bound `k`. -/
noncomputable def knotRun (H : Linked T R P fns) {main : Name} {d : Decl .impure} (hsig : SigT P main d [] .obj) (k : Nat) :
    KRunMor (pureRun P main) (memRun (knotCall2 T R P fns k) (sym (mangle (nameStr main)))) where
  toKMor := memMor (H.applySpec k) H.rar
  costMain _ B := B = 0
  run := by
    rintro v ⟨n, h⟩ ⟨m, hm⟩
    obtain ⟨pa, hT⟩ := H.tptr
    obtain ⟨sg8, hT8⟩ := H.tint 8
    obtain ⟨sg16, hT16⟩ := H.tint 16
    obtain ⟨sg32, hT32⟩ := H.tint 32
    obtain ⟨sg64, hT64⟩ := H.tint 64
    have hcd : callDecl P (n + 1) main [] = .ok v := by
      obtain ⟨hd, ⟨b, hb⟩, hps, -⟩ := hsig
      have hp : d.params.size = 0 := by
        have := mapM_rtyOf_length _ _ hps; simp at this; exact this.symm
      exact callDecl_of_evalDecl hd hb hp h
    refine ⟨0, rfl, ((knot2 hT hT8 hT64 hT16 hT32 H.rar H.rclo H.arAll H.linked (n + 1)).1 k main d [] .obj hsig m
      [] [] v hm ⟨rfl, rfl, fun j h1 => absurd h1 (Nat.not_lt_zero _)⟩ hcd).mono ?_⟩
    rintro ⟨m', rs⟩ ⟨he, hi, rv, hr, hv⟩
    obtain ⟨p, rfl⟩ := rv_obj_addr hv
    exact ⟨he, hi, p, hr, he, hv⟩

/-- **A program that returns a function, and applications of the result.** The source `main` returns `f`, and `f`
    applied to `a` returns `v`. The emitted program ran from `m₀` and returned `(m₁, c)`. In each memory `m₂` where `c` still
    represents `f` and `x` represents `a`, the call of `pg_apply_1` on `c` and `x` fails or returns a representation of `v`.
    `c` still represents `f` in an extension of `m₁` (`RObj_mono_ext`), and also if the client writes to or frees objects that `c`
    does not reach (`RObj_keepsOn` in `Foot.lean`). -/
theorem main_apply (H : Linked T R P fns) {main : Name} {d : Decl .impure} (hsig : SigT P main d [] .obj)
    {n n' : Nat} {f a v : IVal} (hmain : evalDecl P n main = .ok f) (happ : applyVal P n' f [a] = .ok v)
    {k : Nat} {m₀ m₁ : MemoryState} {rs : Array RuntimeValue} (h₀ : HeapInv m₀)
    (hrun : knotCall2 T R P fns k (sym (mangle (nameStr main))) #[] m₀ = .ok (m₁, rs)) :
    ∃ c, rs = #[.addr (.val c)] ∧ RObj R m₁ f c.address.toNat ∧
      ∀ {j : Nat} {m₂ : MemoryState} {x : Pointer}, HeapInv m₂ → RObj R m₂ f c.address.toNat → RObj R m₂ a x.address.toNat →
      OkOrFail (knotCall2 T R P fns j (sym "pg_apply_1") #[.addr (.val c), .addr (.val x)] m₂) fun r =>
        Extends m₂ r.1 ∧ HeapInv r.1 ∧ ∃ p : Pointer, r.2 = #[.addr (.val p)] ∧ RObj R r.1 v p.address.toNat := by
  obtain ⟨_, -, hk⟩ := (knotRun H hsig k).run ⟨n, hmain⟩ ⟨m₀, h₀⟩
  rcases hk with ⟨_, h⟩ | ⟨_, h, -, h₁, c, hc, -, hγ⟩ <;> rw [hrun] at h <;> cases h
  refine ⟨c, hc, hγ, fun {j m₂ x} h₂ hc₂ hx => ?_⟩
  obtain ⟨_, -, hk⟩ := (memMor (H.applySpec j) H.rar).compat (w := ⟨m₂, h₂⟩) hc₂ hx ⟨n', happ⟩
  exact hk.mono fun r ⟨h1, h2, p, h3, _, h4⟩ => ⟨h1, h2, p, h3, h4⟩

/-- **The weak form down to memory**: `m` is the chain of passes from a source `L` down to λpure. If the program in `L` returns
    an `f` with `X`, each run of the emitted program that succeeds ends in a later memory, with a pointer that represents a
    source value with `X` through all passes. -/
theorem weak_form {L : RunStr.{0}} {main : Name} (m : RunMor L (pureRun P main)) (H : Linked T R P fns) {d : Decl .impure}
    (hsig : SigT P main d [] .obj) (k : Nat) {X : L.str.V → Prop} {f : L.str.V} (hf : L.Res f) (hX : X f)
    {m₀ : MemoryState} (h₀ : HeapInv m₀) :
    OkOrFail (knotCall2 T R P fns k (sym (mangle (nameStr main))) #[] m₀)
      (RetIn m₀ fun w' r => Extends m₀ w'.1 ∧ (m.compK (knotRun H hsig k)).toKMor.Realises X w' r) := by
  obtain ⟨_, -, h⟩ := (m.compK (knotRun H hsig k)).realises hf hX ⟨m₀, h₀⟩
  exact h

/-- **The part of reflection that holds**: if the source has a result, each result of the target represents it. -/
theorem apply_reflects_of_result (H : Linked T R P fns) {f a v : IVal} (happ : (pureStr P).app f a v) {k : Nat}
    {m : MemoryState} (hm : HeapInv m) {c x : Pointer} (hc : RObj R m f c.address.toNat) (hx : RObj R m a x.address.toNat)
    {r : MemoryState × Array RuntimeValue}
    (hrun : knotCall2 T R P fns k (sym "pg_apply_1") #[.addr (.val c), .addr (.val x)] m = .ok r) :
    ∃ p : Pointer, r.2 = #[.addr (.val p)] ∧ RObj R r.1 v p.address.toNat := by
  obtain ⟨_, -, hk⟩ := (memMor (H.applySpec k) H.rar).compat (w := ⟨m, hm⟩) hc hx happ
  rcases hk with ⟨_, h⟩ | ⟨_, h, -, _, p, hp, -, hγ⟩ <;> rw [hrun] at h <;> cases h
  exact ⟨p, hp, hγ⟩

/-! ## A limit of the statement

`KnotLinked2` speaks of the functions that are found in the list. So the premises, and the pass `knotRun`, also hold for the
empty list, where each run fails. That the code is there is the premise `LinkedCode` (`Code.lean`), which the empty list does not
meet. That a run returns is no part of the weak form. -/

theorem Linked.nil (H : Linked T R P fns) : Linked T R P [] :=
  { H with
    linked :=
      { find := fun _ _ _ _ h => by simp at h
        clo := fun _ _ _ _ h => by simp at h
        notAlloc := H.linked.notAlloc
        cloNot := H.linked.cloNot
        noPrim := H.linked.noPrim } }

theorem run_nil_fails (k : Nat) {s : ByteArray} (h1 : s ≠ sym "pg_alloc") (h2 : s ≠ sym "pg_apply_1") (a : Array RuntimeValue)
    (m : MemoryState) : knotCall2 T R P [] k s a m = .fail none := by
  cases k <;> simp [knotCall2, h1, h2]
end

end PureVeir.WeakForm
