module

public import PureVeir.Proof.RcMain.PrimFnC
public import PureVeir.Proof.Mpn.Conv
public import PureVeir.Proof.Word.Ret
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.IR.Attribute

/-!
# The operations on machine words: one certificate, one transport

`primSpecsN` (`PrimTable.lean`) gives the emitted function of each operation on `UInt8` to `UInt64` a specification `PrimFnSpec`, in a
memory that only grows, for runs that may fail. The rules of the counted heap ask for other forms: `PrimFnC` (every number a box), and
two forms of `BuiltinRun` (numbers of any size; for runs that may fail, and for runs that return). Here one lemma gives all of them, with
no proof for one operation:

* `computesFn F fn`: every operation of `fn` computes on registers, or calls a symbol of `F`.
* **`run_computes`**: the run of such a function does not depend on the memory, on the types of loads or on the oracle, if the oracle fails
  at `F`. It writes no memory; a call enters a frame and leaves it, and leaving ends the stack objects of that depth (`popFrame`).
* `lean8`, `lean16`, `lean32`, `lean64`: the meaning of the operations of `natPrimsW` is that of Lean's functions, on all pairs of words.
* `wordPrimsR`: the 63 operations on words that make no call: all but `ofNat` and `UInt64.toNat`, which call the run-time system for a number
  of `2^63` or more. `natPrimsW`: the 52 of them on two words. `WordCert`, `word_cert`: what is computed of each of them.
* **`word_run`**: the run of an operation of `wordPrimsR`, in any memory, with any oracle.
-/

@[expose] public section

namespace PureVeir.Proof.Word

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain (PrimFnC RtBox ImmRv deadOnly_frame immRv_box)

/-! ## Functions that only compute -/

/-- The operation computes on registers, or calls a symbol of `F`. -/
def computes (F : List String) : MOp → Bool
  | .const .. => true
  | .binop .. => true
  | .icmp .. => true
  | .cast .. => true
  | .gep .. => true
  | .gepDyn .. => true
  | .load .. => false
  | .store .. => false
  | .call _ _ f _ => F.contains f
  | .callInd .. => false
  | .addressof .. => false
  | .alloca .. => false
  | .memcpy .. => false

def computesFn (F : List String) (fn : MFunc) : Bool := fn.blocks.all fun b => b.ops.toList.all (computes F)

/-- The oracle fails at the symbols of `F`. -/
def FailsAt (F : List String) (call : CallOracle) : Prop := ∀ s ∈ F, ∀ a m, ∃ e, call (sym s) a m = .fail e

/-- Two runs of the operations of a body, from the memories `m` and `m'`, with the same outcome and no change of the memory. -/
inductive Same {α : Type} (m m' : MemoryState) : Interp (α × MemoryState) → Interp (α × MemoryState) → Prop
  | ok (a : α) : Same m m' (.ok (a, m)) (.ok (a, m'))
  | fail (e e' : Option OperationPtr) : Same m m' (.fail e) (.fail e')
  | ub (e e' : Option OperationPtr) : Same m m' (.ub e) (.ub e')

theorem castSem_mem (m m' : MemoryState) : castSem m = castSem m' := by rfl

variable {T T' : MTy → TypeAttr} {call call' : CallOracle} {F : List String} {m m' : MemoryState}

theorem execOp_same (hc : FailsAt F call) (hc' : FailsAt F call') {o : MOp} (ho : computes F o = true) (regs : Regs) :
    Same m m' (execOp T call o (regs, m)) (execOp T' call' o (regs, m')) := by
  cases o with
  | const r ty v => cases ty <;> first | exact .ok _ | exact .fail _ _
  | binop r op ty a b =>
    cases ty with
    | ptr => exact .fail _ _
    | i w =>
      simp only [execOp]
      split
      · split
        · exact .ok _
        · unfold binopFail; split <;> first | exact .ub _ _ | exact .fail _ _
      · exact .fail _ _
  | icmp r p ty a b =>
    cases ty with
    | ptr => exact .fail _ _
    | i w => simp only [execOp]; split <;> first | exact .ok _ | exact .fail _ _
  | cast r op src dst a =>
    simp only [execOp, castSem_mem m m']
    split
    · split <;> first | exact .ok _ | exact .fail _ _
    · exact .fail _ _
  | gep r b off => simp only [execOp]; split <;> first | exact .ok _ | exact .fail _ _
  | gepDyn r b i => simp only [execOp]; split <;> first | exact .ok _ | exact .fail _ _
  | call r rty f args =>
    have hf : f ∈ F := List.contains_iff_mem.mp ho
    simp only [execOp]
    split
    · rename_i vs _
      obtain ⟨e, he⟩ := hc f hf vs.toArray m
      obtain ⟨e', he'⟩ := hc' f hf vs.toArray m'
      rw [he, he']; exact .fail _ _
    · exact .fail _ _
  | load | store | callInd | addressof | alloca | memcpy => cases ho

theorem Same.bind {α β : Type} {x y : Interp (α × MemoryState)} {f g : α × MemoryState → Interp (β × MemoryState)}
    (h : Same m m' x y) (hf : ∀ a, Same m m' (f (a, m)) (g (a, m'))) : Same m m' (x >>= f) (y >>= g) := by
  cases h with
  | ok a => exact hf a
  | fail e e' => exact .fail _ _
  | ub e e' => exact .ub _ _

theorem execOps_same (hc : FailsAt F call) (hc' : FailsAt F call') : ∀ {os : List MOp}, os.all (computes F) = true → ∀ regs : Regs,
    Same m m' (execOps T call os (regs, m)) (execOps T' call' os (regs, m'))
  | [], _, regs => .ok regs
  | o :: os, h, regs => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact (execOp_same hc hc' h.1 regs).bind fun r => execOps_same hc hc' h.2 r

theorem runFrom_same (hc : FailsAt F call) (hc' : FailsAt F call') {bs : List MBlock}
    (hb : bs.all (fun b => b.ops.toList.all (computes F)) = true) : ∀ (k : Nat) {os : List MOp}, os.all (computes F) = true →
    ∀ (t : MTerm) (regs : Regs), Same m m' (runFrom T call bs k os t regs m) (runFrom T' call' bs k os t regs m')
  | 0, _, _, _, _ => .fail _ _
  | k + 1, os, ho, t, regs => by
    simp only [runFrom]
    refine (execOps_same hc hc' ho regs).bind fun regs => ?_
    have jump : ∀ (l : String) (args : List MArg), Same m m'
        (match blockOf bs l, args.mapM (fun a => regs a.1) with
          | some b, some vs =>
            match bindInto regs b.args vs with
            | some regs' => runFrom T call bs k b.ops.toList b.term regs' m
            | none => .fail none
          | _, _ => .fail none)
        (match blockOf bs l, args.mapM (fun a => regs a.1) with
          | some b, some vs =>
            match bindInto regs b.args vs with
            | some regs' => runFrom T' call' bs k b.ops.toList b.term regs' m'
            | none => .fail none
          | _, _ => .fail none) := by
      intro l args
      cases hl : blockOf bs l with
      | none => exact .fail _ _
      | some b =>
        cases args.mapM (fun a => regs a.1) with
        | none => exact .fail _ _
        | some vs =>
          dsimp only
          cases bindInto regs b.args vs with
          | none => exact .fail _ _
          | some r => exact runFrom_same hc hc' hb k (List.all_eq_true.mp hb b (List.mem_of_find?_eq_some hl)) _ _
    cases t with
    | ret v =>
      dsimp only
      cases regs v.1 with
      | none => exact .fail _ _
      | some rv => exact .ok rv
    | br l args => exact jump l args
    | condBr c l la l' la' =>
      dsimp only
      split
      · split
        · exact jump _ _
        · exact jump _ _
      · exact .ub _ _
      · exact .fail _ _
    | switch v ty d cs =>
      cases ty with
      | ptr => exact .fail _ _
      | i w =>
        dsimp only
        split
        · exact jump _ _
        · exact .ub _ _
        · exact .fail _ _
    | unreachable => exact .ub _ _

/-- **The run of a function that only computes** has the same outcome in every memory, for every type map and every oracle that fails at
the symbols that it calls; the memory after it is the one after entering and leaving a frame. -/
theorem run_computes {fn : MFunc} (hfn : computesFn F fn = true) (hc : FailsAt F call) (hc' : FailsAt F call') (k : Nat)
    (args : Array RuntimeValue) (m m' : MemoryState) :
    ((∃ e, runFuncCFG T call k fn args m = .fail e) ∧ ∃ e, runFuncCFG T' call' k fn args m' = .fail e) ∨
    ((∃ e, runFuncCFG T call k fn args m = .ub e) ∧ ∃ e, runFuncCFG T' call' k fn args m' = .ub e) ∨
    ∃ rv, runFuncCFG T call k fn args m = .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth, #[rv]) ∧
      runFuncCFG T' call' k fn args m' = .ok (({ m' with depth := m'.depth + 1 } : MemoryState).popFrame m'.depth, #[rv]) := by
  unfold runFuncCFG
  cases hb : fn.blocks with
  | nil => exact .inl ⟨⟨_, rfl⟩, _, rfl⟩
  | cons b bs =>
    have hall : (b :: bs).all (fun b => b.ops.toList.all (computes F)) = true := by rw [← hb]; exact hfn
    dsimp only
    cases bindArgs b.args args.toList with
    | none => exact .inl ⟨⟨_, rfl⟩, _, rfl⟩
    | some regs =>
      dsimp only
      have h := runFrom_same (T := T) (T' := T') (m := { m with depth := m.depth + 1 }) (m' := { m' with depth := m'.depth + 1 })
        hc hc' hall k (List.all_eq_true.mp hall b List.mem_cons_self) b.term regs
      generalize runFrom T call (b :: bs) k b.ops.toList b.term regs { m with depth := m.depth + 1 } = x at h
      generalize runFrom T' call' (b :: bs) k b.ops.toList b.term regs { m' with depth := m'.depth + 1 } = y at h
      cases h with
      | ok rv => exact .inr (.inr ⟨rv, rfl, rfl⟩)
      | fail e e' => exact .inl ⟨⟨_, rfl⟩, _, rfl⟩
      | ub e e' => exact .inr (.inl ⟨⟨_, rfl⟩, _, rfl⟩)

/-! ## The operations -/

/-- There is a type map that gives the integer types. -/
theorem exists_intT : ∃ T : MTy → TypeAttr, ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩ := by
  refine ⟨fun | .ptr => ⟨.integerType ⟨8, .signless⟩, ?_⟩ | .i w => ⟨.integerType ⟨w, .signless⟩, ?_⟩, fun w => ⟨_, rfl⟩⟩ <;> rfl

/-- The oracle that fails. -/
def failC : CallOracle := fun _ _ _ => .fail none

/-- The builtin takes numbers and returns a number. -/
def OnNums (g : Name) : Prop := ∀ vs w, primRes g vs = some w → (∀ v ∈ vs, ∃ n, v = .num n) ∧ ∃ n, w = .num n

/-- The operations on `UInt8`, `UInt16`, `UInt32` and `UInt64`. -/
def wordPrims : List Name :=
  [``UInt8, ``UInt16, ``UInt32, ``UInt64].flatMap fun t =>
    ["add", "sub", "mul", "div", "mod", "land", "lor", "xor", "shiftLeft", "shiftRight", "complement", "neg", "ofNat", "toNat", "decEq",
      "decLt", "decLe"].map (.str t)

/-- The operations on two words: they make no call. -/
def natPrimsW : List Name :=
  [``UInt8, ``UInt16, ``UInt32, ``UInt64].flatMap fun t =>
    ["add", "sub", "mul", "div", "mod", "land", "lor", "xor", "shiftLeft", "shiftRight", "decEq", "decLt", "decLe"].map (.str t)

/-- The operations on words that make no call. The operations on one word are not in `natPrimsW`: the link with the interpreter
(`RcLink.typedRC`) asks that every function of one parameter maps a pointer to a pointer, since an indirect call passes one pointer and the
model does not check the type of an argument. -/
def wordPrimsR : List Name :=
  natPrimsW ++ ([``UInt8, ``UInt16, ``UInt32, ``UInt64].flatMap fun t => ["complement", "neg"].map (.str t)) ++
    [``UInt8.toNat, ``UInt16.toNat, ``UInt32.toNat]

theorem natPrimsW_R {f : Name} (h : f ∈ natPrimsW) : f ∈ wordPrimsR := List.mem_append_left _ (List.mem_append_left _ h)

/-- The meaning of an operation on words: numbers modulo `2 ^ w`, or a comparison. -/
inductive Meaning (g : Name) : Prop
  | u2 (w : Nat) (f : Nat → Nat → Nat) (h : impurePrims false g = some (ofMono (Mono.u2 w f)))
  | u1 (w : Nat) (f : Nat → Nat) (h : impurePrims false g = some (ofMono (Mono.u1 w f)))
  | ub (f : Nat → Nat → Bool) (h : impurePrims false g = some (ofMono (Mono.ub f)))

theorem Meaning.onNums {g : Name} (h : Meaning g) : OnNums g := by
  intro vs v hv
  cases h with
  | u2 w f h => obtain ⟨a, b, rfl, rfl⟩ := primRes_u2 h hv; exact ⟨by simp, _, rfl⟩
  | u1 w f h => obtain ⟨a, rfl, rfl⟩ := primRes_u1 h hv; exact ⟨by simp, _, rfl⟩
  | ub f h => obtain ⟨a, b, rfl, rfl⟩ := primRes_ub h hv; exact ⟨by simp, _, rfl⟩

/-- The meaning returns only on as many arguments as its arity. -/
theorem Meaning.arity {f : Name} (h : Meaning f) {ar : Nat} {g : List IVal → Option IVal} (hg : impurePrims false f = some (ar, g))
    {vs : List IVal} {w : IVal} (hw : g vs = some w) : ar = vs.length := by
  cases h with
  | u2 n f h =>
    rw [h] at hg
    simp only [ofMono, Mono.u2, Option.some.injEq, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hw
    obtain ⟨ms, hms, x, hx, -⟩ := hw
    match ms, hx with
    | [.nat a, .nat b], _ => rw [mapM_toMono_nat2 hms]; rfl
  | u1 n f h =>
    rw [h] at hg
    simp only [ofMono, Mono.u1, Option.some.injEq, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hw
    obtain ⟨ms, hms, x, hx, -⟩ := hw
    match ms, hx with
    | [.nat a], _ => rw [mapM_toMono_nat1 hms]; rfl
  | ub f h =>
    rw [h] at hg
    simp only [ofMono, Mono.ub, Option.some.injEq, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hw
    obtain ⟨ms, hms, x, hx, -⟩ := hw
    match ms, hx with
    | [.nat a, .nat b], _ => rw [mapM_toMono_nat2 hms]; rfl

theorem word_meaning : ∀ f ∈ wordPrims, Meaning f := by
  simp only [wordPrims, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros
  all_goals first
    | exact .u2 _ _ (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]; rfl))
    | exact .u1 _ _ (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]; rfl))
    | exact .ub _ (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]; rfl))

/-- What is computed of an operation on words: its emitted function calls nothing, returns, has the types of the signature, and its
parameters are words. -/
structure WordCert (f : Name) (fn : MFunc) (ps : List RTy) (rt : RTy) : Prop where
  lit : primLit f = some fn
  sig : builtinSig f = some (ps, rt)
  comp : computesFn .nil fn = true
  ret : retsB fn = true
  params : fn.params = ps.map RTy.mty
  res : fn.ret = rt.mty
  words : ∀ t ∈ ps, ∃ w, t = .u w
  mem : f ∈ wordPrims
  tag : f ≠ `getObjTagNat ∧ f ∉ usizePrims

theorem word_cert : ∀ f ∈ wordPrimsR, ∃ fn ps rt, WordCert f fn ps rt := by
  simp only [wordPrimsR, natPrimsW, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;>
    exact ⟨_, _, _, rfl, rfl, by rfl, by rfl, rfl, rfl, by simp, by simp [wordPrims], by simp, by simp [usizePrims]⟩

theorem WordCert.unique {f : Name} {fn : MFunc} {ps ps' : List RTy} {rt rt' : RTy} (h : WordCert f fn ps rt)
    (hs : builtinSig f = some (ps', rt')) : ps' = ps ∧ rt' = rt := by
  have := h.sig
  rw [hs] at this
  cases this
  exact ⟨rfl, rfl⟩

theorem WordCert.spec {f : Name} {fn : MFunc} {ps : List RTy} {rt : RTy} (h : WordCert f fn ps rt) : ∀ R T, PrimFnSpec R T f ps rt fn := by
  obtain ⟨ps', rt', h5, -, -, h6⟩ := primSpecsN (ps := [f]) (platformSpec (by simpa using h.tag.2)) f fn (by simp) h.lit h.tag.1
  obtain ⟨rfl, rfl⟩ := h.unique h5
  exact h6

/-- Words are related to runtime values in every memory, for every representation of numbers. -/
theorem rv_u_any {R R' : RtCtx} {m m' : MemoryState} {k n : Nat} {rv : RuntimeValue} (h : Rv R m (.u k) (.num n) rv) :
    Rv R' m' (.u k) (.num n) rv := by
  obtain ⟨b, rfl, hb⟩ := rv_u_num' h
  exact ⟨rfl, hb⟩

theorem rvListT_u_any {R R' : RtCtx} {m m' : MemoryState} {ps : List RTy} (hp : ∀ t ∈ ps, ∃ w, t = .u w) {vs : List IVal}
    {args : List RuntimeValue} (hv : ∀ v ∈ vs, ∃ n, v = .num n) (h : RvListT R m ps vs args) : RvListT R' m' ps vs args := by
  refine ⟨h.1, h.2.1, fun j h1 h2 h3 => ?_⟩
  obtain ⟨n, hn⟩ := hv vs[j] (List.getElem_mem h1)
  obtain ⟨w, hw⟩ := hp ps[j] (List.getElem_mem _)
  have := h.2.2 j h1 h2 h3
  rw [hn, hw] at this ⊢
  exact rv_u_any this

theorem argsTy_of_rv {R : RtCtx} {m : MemoryState} : ∀ {ps : List RTy} {vs : List IVal} {args : List RuntimeValue},
    (∀ v ∈ vs, ∃ n, v = .num n) → RvListT R m ps vs args → ArgsTy (ps.map RTy.mty) args
  | [], [], [], _, _ => trivial
  | t :: ps, v :: vs, a :: args, hv, h => by
    refine ⟨?_, argsTy_of_rv (R := R) (m := m) (vs := vs) (fun v hv' => hv v (List.mem_cons_of_mem _ hv')) ⟨?_, ?_, fun j h1 h2 h3 => ?_⟩⟩
    · obtain ⟨n, rfl⟩ := hv v List.mem_cons_self
      have h0 : Rv R m t (.num n) a := h.2.2 0 (by simp) (by simp) (by simp)
      cases t with
      | u w => obtain ⟨b, rfl, -⟩ := rv_u_num' h0; exact ⟨_, rfl⟩
      | obj => obtain ⟨p, rfl, -⟩ := rv_obj_num h0; exact ⟨_, rfl⟩
    · simpa using h.1
    · simpa using h.2.1
    · exact h.2.2 (j + 1) (by simpa using h1) (by simpa using h2) (by simpa using h3)
  | [], _ :: _, _, _, h => by have := h.2.1; simp at this
  | _ :: _, [], _, _, h => by have := h.2.1; simp at this
  | [], [], _ :: _, _, h => by have := h.1; simp at this
  | _ :: _, _ :: _, [], _, h => by have := h.1; simp at this

/-- The result of an operation on words: a word, or the box of a number below `2^63`; it needs no memory. -/
def WordRes (rt : RTy) (w : IVal) (rv : RuntimeValue) : Prop :=
  match rt with
  | .u _ => ∀ R m, Rv R m rt w rv
  | .obj => ∃ n p, w = .num n ∧ rv = .addr (.val p) ∧ n < 2 ^ 63 ∧ p.address.toNat = 2 * n + 1

theorem WordRes.rv {rt : RTy} {w : IVal} {rv : RuntimeValue} (h : WordRes rt w rv) (R : RtCtx) :
    (∀ m, Rv R m rt w rv) ∧ ∀ p : Pointer, rv = .addr (.val p) → p.address.toNat % 2 = 1 := by
  cases rt with
  | u k => exact ⟨h R, fun p hp => by
      subst hp
      have h0 := h R MemoryState.empty
      cases w <;> exact h0.elim⟩
  | obj =>
    obtain ⟨n, p, rfl, rfl, hn, hp⟩ := h
    refine ⟨fun m => ?_, fun q hq => by cases hq; omega⟩
    simp only [Rv, RObj, NatObj, boxWord]
    exact .inl ⟨hn, hp⟩

/-- The result `r` of a run in `m` that only enters and leaves a frame, and returns a value of `WordRes`. -/
def WordPost (rt : RTy) (w : IVal) (m : MemoryState) (r : MemoryState × Array RuntimeValue) : Prop :=
  r.1 = ({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth ∧ ∃ rv, r.2 = #[rv] ∧ WordRes rt w rv

/-- **The run of an operation on words**, in any memory and with any oracle: at every fuel it fails or returns the right value, and at the
fuel of the number of its blocks it returns. -/
theorem word_run {f : Name} {fn : MFunc} {ps : List RTy} {rt : RTy} (hc : WordCert f fn ps rt) {R : RtCtx} {m₀ : MemoryState}
    {vs : List IVal} {args : List RuntimeValue} {w : IVal} (hrl : RvListT R m₀ ps vs args) (hres : primRes f vs = some w)
    (T : MTy → TypeAttr) (call : CallOracle) (m : MemoryState) :
    (∀ k, OkOrFail (runFuncCFG T call k fn args.toArray m) (WordPost rt w m)) ∧
      ∃ r, runFuncCFG T call fn.blocks.length fn args.toArray m = .ok r ∧ WordPost rt w m r := by
  obtain ⟨hvs, n, rfl⟩ := (word_meaning f hc.mem).onNums vs w hres
  obtain ⟨intT, intT_int⟩ := exists_intT
  have key : ∀ k, OkOrFail (runFuncCFG T call k fn args.toArray m) (WordPost rt (.num n) m) := by
    intro k
    have h := hc.spec { R with nat := NatRep.none } intT intT_int failC (fun _ _ => ⟨_, rfl⟩) (RtModels.ofFail _ fun _ _ _ => ⟨_, rfl⟩) k
      MemoryState.empty vs args _ Mpn.heapInv_empty (rvListT_u_any hc.words hvs hrl) hres
    rcases run_computes (T := T) (T' := intT) hc.comp (call := call) (fun _ h => nomatch h) (call' := failC) (fun _ h => nomatch h) k
      args.toArray m MemoryState.empty with ⟨h1, -⟩ | ⟨-, e, h2⟩ | ⟨rv, h1, h2⟩
    · exact .inl h1
    · rw [h2] at h
      rcases h with ⟨_, h⟩ | ⟨_, h, -⟩ <;> cases h
    · rw [h2] at h
      rcases h with ⟨_, h⟩ | ⟨r, h, -, -, rv', hr, hq⟩
      · cases h
      · cases h
        cases hr
        refine .inr ⟨_, h1, rfl, rv, rfl, ?_⟩
        cases rt with
        | u k => exact fun _ _ => rv_u_any hq
        | obj =>
          obtain ⟨p, rfl, hp⟩ := rv_obj_num hq
          rcases hp with ⟨h1, h2⟩ | ⟨-, h⟩
          · exact ⟨n, p, rfl, rfl, h1, h2⟩
          · exact h.elim
  refine ⟨key, ?_⟩
  rcases key fn.blocks.length with ⟨e, he⟩ | h
  · exact absurd he (run_ne_fail hc.ret (hc.params ▸ argsTy_of_rv hvs hrl) m e)
  · exact h

/-- **Every operation of `wordPrimsR` meets `PrimFnC`** at its signature. -/
theorem WordCert.primFnC {f : Name} {fn : MFunc} {ps : List RTy} {rt : RTy} (h : WordCert f fn ps rt) (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnC R T f ps rt fn := by
  intro call _ k m m₀ vs args w hrl hres
  obtain ⟨-, n, rfl⟩ := (word_meaning f h.mem).onNums vs w hres
  refine ((word_run h hrl hres T call m).1 k).mono fun r ⟨h1, rv, h2, h3⟩ => ⟨deadOnly_frame h1, rv, h2, ?_⟩
  cases rt with
  | u w => exact ⟨⟨n, rfl⟩, h3 R m₀⟩
  | obj =>
    obtain ⟨n', p, e, rfl, -, hp⟩ := h3
    cases e
    exact immRv_box hp

/-! ## The meaning is that of Lean's functions -/

theorem primRes_u2 {g : Name} {w : Nat} {f : Nat → Nat → Nat} (h : impurePrims false g = some (ofMono (Mono.u2 w f))) (a b : Nat) :
    primRes g [.num a, .num b] = some (.num (f a b % 2 ^ w)) := by
  simp [primRes, h, ofMono, Mono.u2, toMono?, ofMono?]

theorem primRes_ub {g : Name} {f : Nat → Nat → Bool} (h : impurePrims false g = some (ofMono (Mono.ub f))) (a b : Nat) :
    primRes g [.num a, .num b] = some (.num (if f a b then 1 else 0)) := by
  cases hf : f a b <;> simp [primRes, h, ofMono, Mono.ub, toMono?, ofMono?, boolV, hf]

local macro "uint_prim" : tactic =>
  `(tactic| exact impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

/-- `lean_word_ops T n w`: the theorem `n`, that the 13 operations of `natPrimsW` on the type `T` of width `w` are Lean's functions on all pairs of
words, with shifts by `w` and more and division by 0. -/
local macro "lean_word_ops " t:ident n:ident w:num : command => do
  `(theorem $n (a b : $t) :
    primRes $(quote (t.getId ++ `add)) [.num a.toNat, .num b.toNat] = some (.num (a + b).toNat) ∧
    primRes $(quote (t.getId ++ `sub)) [.num a.toNat, .num b.toNat] = some (.num (a - b).toNat) ∧
    primRes $(quote (t.getId ++ `mul)) [.num a.toNat, .num b.toNat] = some (.num (a * b).toNat) ∧
    primRes $(quote (t.getId ++ `div)) [.num a.toNat, .num b.toNat] = some (.num (a / b).toNat) ∧
    primRes $(quote (t.getId ++ `mod)) [.num a.toNat, .num b.toNat] = some (.num (a % b).toNat) ∧
    primRes $(quote (t.getId ++ `land)) [.num a.toNat, .num b.toNat] = some (.num (a &&& b).toNat) ∧
    primRes $(quote (t.getId ++ `lor)) [.num a.toNat, .num b.toNat] = some (.num (a ||| b).toNat) ∧
    primRes $(quote (t.getId ++ `xor)) [.num a.toNat, .num b.toNat] = some (.num (a ^^^ b).toNat) ∧
    primRes $(quote (t.getId ++ `shiftLeft)) [.num a.toNat, .num b.toNat] = some (.num (a <<< b).toNat) ∧
    primRes $(quote (t.getId ++ `shiftRight)) [.num a.toNat, .num b.toNat] = some (.num (a >>> b).toNat) ∧
    primRes $(quote (t.getId ++ `decEq)) [.num a.toNat, .num b.toNat] = some (.num (if a = b then 1 else 0)) ∧
    primRes $(quote (t.getId ++ `decLt)) [.num a.toNat, .num b.toNat] = some (.num (if a < b then 1 else 0)) ∧
    primRes $(quote (t.getId ++ `decLe)) [.num a.toNat, .num b.toNat] = some (.num (if a ≤ b then 1 else 0)) := by
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hl : a.toNat &&& b.toNat < 2 ^ $w := Nat.and_lt_two_pow _ hb
    have ho : a.toNat ||| b.toNat < 2 ^ $w := Nat.or_lt_two_pow ha hb
    have hx : a.toNat ^^^ b.toNat < 2 ^ $w := Nat.xor_lt_two_pow ha hb
    have hd := Nat.div_le_self a.toNat b.toNat
    have hm := Nat.mod_le a.toNat b.toNat
    have hr : a.toNat >>> (b.toNat % $w) ≤ a.toNat := Nat.shiftRight_le _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [primRes_u2 (w := $w) (f := (· + ·)) (by uint_prim)]; simp
    · rw [primRes_u2 (w := $w) (f := fun a b => a + (2 ^ $w - b)) (by uint_prim)]
      simp only [$(mkIdent (t.getId ++ `toNat_sub)):ident]; congr 3; omega
    · rw [primRes_u2 (w := $w) (f := (· * ·)) (by uint_prim)]; simp
    · rw [primRes_u2 (w := $w) (f := (· / ·)) (by uint_prim), Nat.mod_eq_of_lt (by omega)]; simp
    · rw [primRes_u2 (w := $w) (f := (· % ·)) (by uint_prim), Nat.mod_eq_of_lt (by omega)]; simp
    · rw [primRes_u2 (w := $w) (f := (· &&& ·)) (by uint_prim), Nat.mod_eq_of_lt hl]; simp
    · rw [primRes_u2 (w := $w) (f := (· ||| ·)) (by uint_prim), Nat.mod_eq_of_lt ho]; simp
    · rw [primRes_u2 (w := $w) (f := (· ^^^ ·)) (by uint_prim), Nat.mod_eq_of_lt hx]; simp
    · rw [primRes_u2 (w := $w) (f := fun a b => a <<< (b % $w)) (by uint_prim)]; simp
    · rw [primRes_u2 (w := $w) (f := fun a b => a >>> (b % $w)) (by uint_prim), Nat.mod_eq_of_lt (by omega)]; simp
    · rw [primRes_ub (f := (· == ·)) (by uint_prim)]; simp [$(mkIdent (t.getId ++ `toNat_inj)):ident]
    · rw [primRes_ub (f := fun a b => decide (a < b)) (by uint_prim)]; simp [$(mkIdent (t.getId ++ `lt_iff_toNat_lt)):ident]
    · rw [primRes_ub (f := fun a b => decide (a ≤ b)) (by uint_prim)]; simp [$(mkIdent (t.getId ++ `le_iff_toNat_le)):ident])

lean_word_ops UInt8 lean8 8
lean_word_ops UInt16 lean16 16
lean_word_ops UInt32 lean32 32
lean_word_ops UInt64 lean64 64

end PureVeir.Proof.Word
