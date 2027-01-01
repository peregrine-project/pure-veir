module

public import PureVeir.Proof.MSem
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic

/-!
# Functions that compute on registers do not fail

`PrimFnSpec` lets a run fail, so it does not say that an emitted function returns. `retsB fn` computes that `fn` does: every operand is
in scope with its type, every operation is one of the fragment on registers, and every path reaches a `return` within as many blocks as
the function has. **`run_ne_fail`**: then a run with that fuel, on arguments of the types of the parameters, does not fail. It may
still be undefined (`udiv` by zero, a branch on poison); a specification excludes that.
-/

@[expose] public section

namespace PureVeir.Proof.Word

open Veir Veir.Data PureVeir.Compiler

/-- The registers in scope, with their types; the last one written comes first. -/
abbrev Scope := List (String × MTy)

/-- A runtime value of a type of the fragment. -/
def HasTy : MTy → RuntimeValue → Prop
  | .i w, rv => ∃ x, rv = .int w x
  | .ptr, rv => ∃ p, rv = .addr p

/-- Every register in scope has a value of its type. -/
def InScope (Γ : Scope) (regs : Regs) : Prop := ∀ s t, Γ.lookup s = some t → ∃ rv, regs s = some rv ∧ HasTy t rv

/-- The operations of `binopSem`. -/
def binops : List String := ["add", "sub", "mul", "and", "or", "xor", "shl", "lshr", "udiv", "urem"]

/-- The casts of `castSem`. -/
def castOK (op : String) : MTy → MTy → Bool
  | .i a, .i b => (op == "zext" && decide (a < b)) || (op == "trunc" && decide (b < a))
  | .i a, .ptr => op == "inttoptr" && a == 64
  | .ptr, .i b => op == "ptrtoint" && b == 64
  | .ptr, .ptr => false

/-- The scope after an operation on registers. -/
def scopeOp (Γ : Scope) : MOp → Option Scope
  | .const r ty _ => match ty with
    | .i _ => some ((r, ty) :: Γ)
    | .ptr => none
  | .binop r op ty a b => match ty with
    | .i _ => if Γ.lookup a = some ty ∧ Γ.lookup b = some ty ∧ op ∈ binops then some ((r, ty) :: Γ) else none
    | .ptr => none
  | .icmp r p ty a b => match ty with
    | .i _ => if Γ.lookup a = some ty ∧ Γ.lookup b = some ty ∧ (LLVM.IntPred.fromNat p).isSome then some ((r, .i 1) :: Γ) else none
    | .ptr => none
  | .cast r op src dst a => if Γ.lookup a = some src ∧ castOK op src dst then some ((r, dst) :: Γ) else none
  | .gep .. => none
  | .gepDyn .. => none
  | .load .. => none
  | .store .. => none
  | .call .. => none
  | .callInd .. => none
  | .addressof .. => none
  | .alloca .. => none
  | .memcpy .. => none

def scopeOps (Γ : Scope) : List MOp → Option Scope
  | [] => some Γ
  | o :: os => (scopeOp Γ o).bind fun Γ' => scopeOps Γ' os

/-- Every path from here returns within `k` blocks. Branches carry no arguments. -/
def retsFrom (bs : List MBlock) : Nat → Scope → List MOp → MTerm → Bool
  | 0, _, _, _ => false
  | k + 1, Γ, os, t =>
    match scopeOps Γ os with
    | none => false
    | some Γ' =>
      let jump (l : String) : Bool := match blockOf bs l with
        | some b => b.args.isEmpty && retsFrom bs k Γ' b.ops.toList b.term
        | none => false
      match t with
      | .ret v => (Γ'.lookup v.1).isSome
      | .br l as => as.isEmpty && jump l
      | .condBr c l as l' as' => decide (Γ'.lookup c = some (.i 1)) && as.isEmpty && as'.isEmpty && jump l && jump l'
      | .switch .. => false
      | .unreachable => false

/-- The function returns, within as many blocks as it has. -/
def retsB (fn : MFunc) : Bool :=
  match fn.blocks with
  | [] => false
  | b :: bs => decide (b.args.map (·.2) = fn.params) && retsFrom (b :: bs) (b :: bs).length b.args b.ops.toList b.term

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- The outcome is not a failure, and a result meets `Q`. -/
def NotFail {α : Type} (x : Interp α) (Q : α → Prop) : Prop := (∃ e, x = .ub e) ∨ ∃ a, x = .ok a ∧ Q a

theorem NotFail.bind {α β : Type} {x : Interp α} {f : α → Interp β} {Q : α → Prop} {Q' : β → Prop} (h : NotFail x Q)
    (hf : ∀ a, Q a → NotFail (f a) Q') : NotFail (x >>= f) Q' := by
  rcases h with ⟨e, rfl⟩ | ⟨a, rfl, ha⟩
  · exact .inl ⟨e, rfl⟩
  · exact hf a ha

theorem InScope.set {Γ : Scope} {regs : Regs} (h : InScope Γ regs) (r : String) {t : MTy} {rv : RuntimeValue} (ht : HasTy t rv) :
    InScope ((r, t) :: Γ) (regs.set r rv) := by
  intro s t' hs
  by_cases hr : s = r
  · subst hr
    rw [List.lookup_cons_self] at hs
    cases hs
    exact ⟨rv, by simp, ht⟩
  · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hr] at hs
    rw [Regs.set_other _ _ hr]
    exact h s t' hs

theorem InScope.int {Γ : Scope} {regs : Regs} (h : InScope Γ regs) {a : String} {w : Nat} (ha : Γ.lookup a = some (.i w)) :
    ∃ x, regs.int a w = some x := by
  obtain ⟨rv, h1, x, rfl⟩ := h a _ ha
  exact ⟨x, Regs.int_of h1⟩

/-- An operation of `binops` has a result, or is undefined. -/
theorem binop_total {op : String} (h : op ∈ binops) {w : Nat} (x y : LLVM.Int w) :
    (∃ z, binopSem op x y = some z) ∨ binopSem op x y = none ∧ ∀ α : Type, ∃ e, (binopFail op y : Interp α) = .ub e := by
  simp only [binops, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inr.inr.inr.inr.inr.inr.inr.inl =>
    by_cases hy : y.isUnsignedDivisionUB = true
    · exact .inr ⟨by simp [binopSem, hy], fun _ => ⟨none, by simp [binopFail, hy]⟩⟩
    · exact .inl ⟨LLVM.Int.udiv x y, by simp [binopSem, hy]⟩
  case inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    by_cases hy : y.isUnsignedDivisionUB = true
    · exact .inr ⟨by simp [binopSem, hy], fun _ => ⟨none, by simp [binopFail, hy]⟩⟩
    · exact .inl ⟨LLVM.Int.urem x y, by simp [binopSem, hy]⟩
  all_goals exact .inl ⟨_, rfl⟩

/-- A cast of `castOK` has a result of its type. -/
theorem cast_total {op : String} {src dst : MTy} (h : castOK op src dst = true) (m : MemoryState) {rv : RuntimeValue} (hv : HasTy src rv) :
    ∃ rv', castSem m op src dst rv = some rv' ∧ HasTy dst rv' := by
  cases src with
  | i a =>
    obtain ⟨x, rfl⟩ := hv
    cases dst with
    | i b =>
      simp only [castOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact ⟨.int b (LLVM.Int.zext x b false (by omega)), by simp [castSem, h], _, rfl⟩
      · exact ⟨.int b (LLVM.Int.trunc x b false false (by omega)), by simp [castSem, h], _, rfl⟩
    | ptr =>
      simp only [castOK, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨.addr (m.ptrFromInt x), by simp [castSem], _, rfl⟩
  | ptr =>
    obtain ⟨p, rfl⟩ := hv
    cases dst with
    | i b =>
      simp only [castOK, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, rfl, _, rfl⟩
    | ptr => cases h

theorem execOp_ne_fail {Γ Γ' : Scope} {o : MOp} (ho : scopeOp Γ o = some Γ') {regs : Regs} (h : InScope Γ regs) (m : MemoryState) :
    NotFail (execOp T call o (regs, m)) fun r => InScope Γ' r.1 := by
  cases o with
  | const r ty v =>
    cases ty with
    | ptr => cases ho
    | i w => cases ho; exact .inr ⟨_, rfl, h.set r ⟨_, rfl⟩⟩
  | binop r op ty a b =>
    cases ty with
    | ptr => cases ho
    | i w =>
      simp only [scopeOp] at ho
      split at ho
      · rename_i hc
        cases ho
        obtain ⟨x, hx⟩ := h.int hc.1
        obtain ⟨y, hy⟩ := h.int hc.2.1
        simp only [execOp, hx, hy]
        rcases binop_total hc.2.2 x y with ⟨z, hz⟩ | ⟨hz, hu⟩
        · rw [hz]; exact .inr ⟨_, rfl, h.set r ⟨_, rfl⟩⟩
        · rw [hz]; exact .inl (hu _)
      · cases ho
  | icmp r p ty a b =>
    cases ty with
    | ptr => cases ho
    | i w =>
      simp only [scopeOp] at ho
      split at ho
      · rename_i hc
        cases ho
        obtain ⟨x, hx⟩ := h.int hc.1
        obtain ⟨y, hy⟩ := h.int hc.2.1
        obtain ⟨pr, hp⟩ := Option.isSome_iff_exists.mp hc.2.2
        simp only [execOp, hx, hy, hp]
        exact .inr ⟨_, rfl, h.set r ⟨_, rfl⟩⟩
      · cases ho
  | cast r op src dst a =>
    simp only [scopeOp] at ho
    split at ho
    · rename_i hc
      cases ho
      obtain ⟨rv, hr, ht⟩ := h a _ hc.1
      obtain ⟨rv', hv, ht'⟩ := cast_total hc.2 m ht
      simp only [execOp, hr, hv]
      exact .inr ⟨_, rfl, h.set r ht'⟩
    · cases ho
  | gep | gepDyn | load | store | call | callInd | addressof | alloca | memcpy => cases ho

theorem execOps_ne_fail : ∀ {os : List MOp} {Γ Γ' : Scope}, scopeOps Γ os = some Γ' → ∀ {regs : Regs}, InScope Γ regs → ∀ m : MemoryState,
    NotFail (execOps T call os (regs, m)) fun r => InScope Γ' r.1
  | [], _, _, ho, regs, h, m => by cases ho; exact .inr ⟨_, rfl, h⟩
  | o :: os, Γ, Γ', ho, regs, h, m => by
    simp only [scopeOps, Option.bind_eq_some_iff] at ho
    obtain ⟨Γ₁, h1, h2⟩ := ho
    exact (execOp_ne_fail h1 h m).bind fun r hr => execOps_ne_fail h2 hr r.2

theorem runFrom_ne_fail {bs : List MBlock} : ∀ {k : Nat} {Γ : Scope} {os : List MOp} {t : MTerm}, retsFrom bs k Γ os t = true →
    ∀ {regs : Regs}, InScope Γ regs → ∀ m : MemoryState, NotFail (runFrom T call bs k os t regs m) fun _ => True
  | 0, _, _, _, hb, _, _, _ => by cases hb
  | k + 1, Γ, os, t, hb, regs, h, m => by
    simp only [retsFrom] at hb
    split at hb
    · cases hb
    rename_i Γ' hΓ
    simp only [runFrom]
    refine (execOps_ne_fail hΓ h m).bind fun r hr => ?_
    obtain ⟨regs, m⟩ := r
    replace hr : InScope Γ' regs := hr
    have jump : ∀ l : String, (match blockOf bs l with
          | some b => b.args.isEmpty && retsFrom bs k Γ' b.ops.toList b.term
          | none => false) = true →
        NotFail (match blockOf bs l, List.mapM (fun a : MArg => regs a.1) [] with
          | some b, some vs =>
            match bindInto regs b.args vs with
            | some regs' => runFrom T call bs k b.ops.toList b.term regs' m
            | none => .fail none
          | _, _ => .fail none) fun _ => True := by
      intro l hl
      cases hb : blockOf bs l with
      | none => rw [hb] at hl; cases hl
      | some b =>
        rw [hb] at hl
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hl
        simp only [List.mapM_nil, Option.pure_def, hl.1, bindInto]
        exact runFrom_ne_fail hl.2 hr m
    cases t with
    | ret v =>
      dsimp only at hb ⊢
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hb
      obtain ⟨rv, h1, -⟩ := hr _ _ ht
      rw [h1]
      exact .inr ⟨_, rfl, trivial⟩
    | br l as =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hb
      obtain ⟨rfl, hb⟩ := hb
      exact jump l hb
    | condBr c l as l' as' =>
      simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hb
      obtain ⟨⟨⟨⟨hc, rfl⟩, rfl⟩, hl⟩, hl'⟩ := hb
      obtain ⟨rv, h1, x, rfl⟩ := hr _ _ hc
      dsimp only
      rw [h1]
      cases x with
      | poison => exact .inl ⟨_, rfl⟩
      | val b =>
        show NotFail (if b = 1 then _ else _) _
        split
        · exact jump l hl
        · exact jump l' hl'
    | switch | unreachable => cases hb

/-- The arguments have the types of the parameters. -/
def ArgsTy : List MTy → List RuntimeValue → Prop
  | [], [] => True
  | t :: ts, v :: vs => HasTy t v ∧ ArgsTy ts vs
  | [], _ :: _ => False
  | _ :: _, [] => False

theorem bindArgs_inScope : ∀ {ps : List MArg} {vs : List RuntimeValue}, ArgsTy (ps.map (·.2)) vs →
    ∃ regs, bindArgs ps vs = some regs ∧ InScope ps regs
  | [], [], _ => ⟨_, rfl, fun _ _ h => by simp at h⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | (s, t) :: ps, v :: vs, h => by
    obtain ⟨regs, h1, h2⟩ := bindArgs_inScope (ps := ps) h.2
    exact ⟨_, by simp only [bindArgs, h1]; rfl, h2.set s h.1⟩

/-- **A function of `retsB` does not fail** on arguments of its types, in any memory. -/
theorem run_ne_fail {fn : MFunc} (hb : retsB fn = true) {args : List RuntimeValue} (ha : ArgsTy fn.params args) (m : MemoryState) :
    ∀ e, runFuncCFG T call fn.blocks.length fn args.toArray m ≠ .fail e := by
  intro e he
  unfold retsB at hb
  unfold runFuncCFG at he
  cases hf : fn.blocks with
  | nil => rw [hf] at hb; cases hb
  | cons b bs =>
    rw [hf] at hb he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨regs, h1, h2⟩ := bindArgs_inScope (ps := b.args) (vs := args) (hb.1 ▸ ha)
    simp only [h1] at he
    rcases runFrom_ne_fail (T := T) (call := call) hb.2 h2 { m with depth := m.depth + 1 } with ⟨e', h⟩ | ⟨a, h, -⟩ <;>
      (rw [h] at he; cases he)

end PureVeir.Proof.Word
