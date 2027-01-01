module

public import PureVeir.Proof.RcReuse.Mem
public import PureVeir.Proof.RCBorrowCall
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The invariant of code with borrowed variables and tokens

The text of `RcBorrow/Held.lean` (the relation of the variables) and `RcBorrow/Inv.lean`, over the heap
with tokens. New:

* the relation of a variable with its value is asked only of variables that can still be used (`Acc`:
  owned, accessible, borrowed, or not an object). A variable that was reset is dead, and its cell may
  hold a different value now;
* `Keep` in place of `Extends`;
* the token variables `W`, each with a number of fields: `TokRel` says that each holds the box `0` or a
  token of the heap with room for that many fields, and that the tokens of the heap are these and those of
  the callers (`BorB.K0`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- A join point of a derivation whose body also takes token variables from the code around it: `ownW`,
    each with the number of fields of its cell. -/
structure JpR extends JpC where
  ownW : List (FVarId × Nat)

/-- The borrowed variables `Y` of the declaration (parameters and projections), and at its entry the
    live objects `G0`, the caller's references `T0` and the callers' tokens `K0`. -/
class BorB where
  Y : List FVarId
  G0 : List CEnt
  T0 : List Nat
  K0 : List CEnt

/-! ## The relation of the variables -/

section
variable [BorB]

/-- The variables whose values the code can still read. -/
def Acc (O : List FVarId) (env : Compiler.Env) (x : FVarId) : Prop :=
  x ∈ O ∨ x ∈ BorB.Y ∨ ∃ q t, env.vars[x]? = some (q, t) ∧ t ≠ .obj

/-- The relation of the variables with their values, for those that can still be read; the borrowed
    variables hold addresses held by the caller. -/
structure VarState (R : RtCtx) (O : List FVarId) (m : MemoryState) (env : Compiler.Env) (ρ : IEnv)
    (regs : Regs) : Prop where
  old : ∀ x v, Acc O env x → ρ.find? x = some v → IVal.FirstClass v →
    ∃ s t rv, env.vars[x]? = some (s, t) ∧ regs s = some rv ∧ Rv R m t v rv
  held : ∀ y ∈ BorB.Y, ∀ a, VarAddr env regs y a → Held BorB.G0 BorB.T0 a

instance {R : RtCtx} {O : List FVarId} {m : MemoryState} {env : Compiler.Env} {ρ : IEnv} {regs : Regs} :
    CoeFun (VarState R O m env ρ regs) (fun _ => ∀ x v, Acc O env x → ρ.find? x = some v →
      IVal.FirstClass v → ∃ s t rv, env.vars[x]? = some (s, t) ∧ regs s = some rv ∧ Rv R m t v rv) :=
  ⟨fun h => h.old⟩

variable {R : RtCtx} {O O' V V' : List FVarId} {W W' : List (FVarId × Nat)} {M m m' m₀ m₀' : MemoryState}
  {env env' : Compiler.Env} {ρ : IEnv} {regs regs' : Regs} {n : Nat}

theorem Acc.sub {x : FVarId} (h : Acc O' env x) (hO : ∀ x ∈ O', x ∈ O) : Acc O env x :=
  h.imp (hO x) id

theorem VarState.sub (h : VarState R O m env ρ regs) (hO : ∀ x ∈ O', x ∈ O) : VarState R O' m env ρ regs :=
  ⟨fun x v ha => h.old x v (ha.sub hO), h.held⟩

theorem VarState.addr (h : VarState R O m env ρ regs) {y : FVarId} {q : String} {v : IVal}
    (ha : Acc O env y) (hq : env.vars[y]? = some (q, .obj)) (hv : ρ.find? y = some v)
    (hfc : IVal.FirstClass v) : ∃ a, VarAddr env regs y a := by
  obtain ⟨s, t, rv, hs, hr, hrel⟩ := h.old y v ha hv hfc
  rw [hq] at hs; cases hs
  unfold Rv at hrel
  split at hrel
  · rename_i p _
    exact ⟨p.address.toNat, q, hq, by simpa using hr, p.address.toNat_lt⟩
  · rename_i h; cases h
  · rename_i h; cases h
  · exact hrel.elim

/-- The value of an object variable at its address. -/
theorem VarState.robj (h : VarState R O m env ρ regs) {y : FVarId} {v : IVal} {a : Nat}
    (hacc : Acc O env y) (hya : VarAddr env regs y a) (hv : ρ.find? y = some v) (hfc : IVal.FirstClass v) :
    RObj R m v a := by
  obtain ⟨q, hq, hrq, hlt⟩ := hya
  obtain ⟨s, t, rv, hs, hr, hrel⟩ := h.old y v hacc hv hfc
  rw [hq] at hs; cases hs
  rw [hrq] at hr; cases hr
  have e : (UInt64.ofNat a).toNat = a := UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 from hlt)
  have h0 : RObj R m v (UInt64.ofNat a).toNat := hrel
  rwa [e] at h0

/-- A relation at a type that is not an object does not depend on the memory. -/
theorem rv_mem {t : RTy} {v : IVal} {rv : RuntimeValue} (ht : t ≠ .obj) (h : Rv R m t v rv) :
    Rv R m' t v rv := by
  match t, v, rv, h with
  | .obj, v, .addr (.val p), h => exact absurd rfl ht
  | .u _, .num _, .int _ (.val _), h => exact h
  | .u _, .erased, .int _ (.val _), h => exact h

theorem VarState.mono (h : VarState R O m env ρ regs) (hn : NamesBelow env n) (he : Extends m m')
    (ha : AgreeBelow n regs regs') : VarState R O m' env ρ regs' := by
  refine ⟨fun x v hacc hx hfc => ?_, fun y hy a ⟨q, h1, h2, h3⟩ => h.held y hy a ⟨q, h1, ?_, h3⟩⟩
  · obtain ⟨s, t, rv, h1, h2, h3⟩ := h.old x v hacc hx hfc
    exact ⟨s, t, rv, h1, by rw [ha s (hn x s t h1)]; exact h2, Rv_mono_ext he h3⟩
  · rw [← ha q (hn y q .obj h1)]; exact h2

theorem VarState.congr (h : VarState R O m env ρ regs) (he : env'.vars = env.vars) :
    VarState R O m env' ρ regs :=
  ⟨fun x v hacc hx hv => by rw [he]; exact h.old x v (by unfold Acc at hacc ⊢; rwa [he] at hacc) hx hv,
   fun y hy a ⟨q, h1, h2, h3⟩ => h.held y hy a ⟨q, by rw [← he]; exact h1, h2, h3⟩⟩

/-- `let x := e`, where a borrowed `x` holds an address held by the caller. -/
theorem varState_letY {x : FVarId} {v : IVal} {r : String} {bt : RTy} {rv : RuntimeValue}
    (h : VarState R O m env ρ regs) (hn : NamesBelow env n) (he : Extends m m')
    (ha : AgreeBelow n regs regs') (hr : regs' r = some rv) (hrel : Rv R m' bt v rv)
    (hY : x ∈ BorB.Y → ∀ a, a < 2 ^ 64 → rv = .addr (.val ⟨UInt64.ofNat a⟩) → Held BorB.G0 BorB.T0 a) :
    VarState R (x :: O) m' { env with vars := env.vars.insert x (r, bt) } ((x, v) :: ρ) regs' := by
  refine ⟨fun y w hacc hy hw => ?_, fun y hy a ⟨q, h1, h2, h3⟩ => ?_⟩
  · rw [IEnv.find?_cons] at hy
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hy
      subst hy
      exact ⟨r, bt, rv, by simp, hr, hrel⟩
    · have hne : (x == y) = false := by simpa using hxy
      simp only [hne, Bool.false_eq_true, ite_false] at hy
      have hacc' : Acc O env y := by
        rcases hacc with h1 | h1 | ⟨q, t, h1, h2⟩
        · exact .inl ((List.mem_cons.mp h1).resolve_left (Ne.symm hxy))
        · exact .inr (.inl h1)
        · refine .inr (.inr ⟨q, t, ?_, h2⟩)
          simpa [Std.HashMap.getElem?_insert, hne] using h1
      obtain ⟨s, t, rv', h1, h2, h3⟩ := (h.mono hn he ha).old y w hacc' hy hw
      exact ⟨s, t, rv', by simpa [Std.HashMap.getElem?_insert, hne] using h1, h2, h3⟩
  · simp only [Std.HashMap.getElem?_insert] at h1
    split at h1
    · rename_i hxy
      have : x = y := by simpa using hxy
      subst this
      cases h1
      rw [hr] at h2
      exact hY hy a h3 (Option.some.inj h2)
    · exact h.held y hy a ⟨q, h1, by rw [← ha q (hn y q .obj h1)]; exact h2, h3⟩

theorem varState_let {x : FVarId} {v : IVal} {r : String} {bt : RTy} {rv : RuntimeValue}
    (h : VarState R O m env ρ regs) (hn : NamesBelow env n) (he : Extends m m')
    (ha : AgreeBelow n regs regs') (hr : regs' r = some rv) (hrel : Rv R m' bt v rv)
    (hyY : x ∉ BorB.Y := by assumption) :
    VarState R (x :: O) m' { env with vars := env.vars.insert x (r, bt) } ((x, v) :: ρ) regs' :=
  varState_letY h hn he ha hr hrel fun h => absurd h hyY

/-- **After a run that keeps what `T` holds**, the variables whose addresses `T` holds are related. -/
theorem VarState.keep [NoKinds R] {U G G' : List CEnt} {D Tk T : List Nat} (h : VarState R O m₀ env ρ regs)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hh : PureVeir.Proof.CHeap U m G Tk) (hcl : CClosed G Tk)
    (hT : ∀ a ∈ T, a % 2 = 1 ∨ a ∈ G.map CEnt.a) (H : Keep G T m₀ G' m₀') (hO : ∀ x ∈ O', x ∈ O)
    (hhe : ∀ x, x ∈ O' ∨ x ∈ BorB.Y → ∀ a, VarAddr env regs x a → Held G T a)
    (hrc : ∀ x v, x ∈ O' ∨ x ∈ BorB.Y → ρ.find? x = some v → IVal.FirstClass v → RCVal v) :
    VarState R O' m₀' env ρ regs := by
  refine ⟨fun x v hacc hx hfc => ?_, h.held⟩
  obtain ⟨s, t, rv, h1, h2, h3⟩ := h.old x v (hacc.sub hO) hx hfc
  by_cases ht : t = .obj
  · subst ht
    have hx' : x ∈ O' ∨ x ∈ BorB.Y := by
      rcases hacc with h | h | ⟨q, t, h, ht⟩
      · exact .inl h
      · exact .inr h
      · rw [h1] at h; cases h; exact absurd rfl ht
    obtain ⟨a, hxa⟩ := h.addr (hacc.sub hO) h1 hx hfc
    have hr := RObj_keep hv hh hcl hT H v a (hrc x v hx' hx hfc) (hhe x hx' a hxa)
      (h.robj (hacc.sub hO) hxa hx hfc)
    obtain ⟨q, hq, hrq, hlt⟩ := hxa
    rw [h1] at hq; cases hq
    refine ⟨s, .obj, _, h1, hrq, ?_⟩
    have e : (UInt64.ofNat a).toNat = a := UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 from hlt)
    show RObj R m₀' v (UInt64.ofNat a).toNat
    rw [e]; exact hr
  · exact ⟨s, t, rv, h1, h2, rv_mem ht h3⟩

/-! ## The token variables -/

/-- The token variable `w.1` with `w.2` fields holds the box `0`, or the token `g`. -/
def TokVar (env : Compiler.Env) (regs : Regs) (w : FVarId × Nat) : Option CEnt → Prop
  | none => VarAddr env regs w.1 1
  | some g => VarAddr env regs w.1 g.a ∧ 8 + 8 * w.2 ≤ g.s

/-- The tokens `K` of the heap are those of the variables `W` and those of the callers. -/
def TokRel (env : Compiler.Env) (regs : Regs) (W : List (FVarId × Nat)) (K : List CEnt) : Prop :=
  ∃ ks, ListRel (TokVar env regs) W ks ∧ K.Perm (ks.filterMap id ++ BorB.K0)

theorem TokRel.imp {K : List CEnt} (h : TokRel env regs W K)
    (hv : ∀ w ∈ W, ∀ a, VarAddr env regs w.1 a → VarAddr env' regs' w.1 a) : TokRel env' regs' W K := by
  obtain ⟨ks, h1, h2⟩ := h
  refine ⟨ks, listRel_imp_mem h1 fun w hw k hk => ?_, h2⟩
  cases k with
  | none => exact hv w hw _ hk
  | some g => exact ⟨hv w hw _ hk.1, hk.2⟩

theorem TokRel.nil {K : List CEnt} (h : TokRel env regs [] K) : K.Perm BorB.K0 := by
  obtain ⟨ks, h1, h2⟩ := h
  cases h1; simpa using h2

/-! ## The relation of the state of the code -/

/-- The relation of the variables on a view, what the callers' references hold is kept, and the tokens. -/
def VS (R : RtCtx) (M : MemoryState) (O V : List FVarId) (W : List (FVarId × Nat)) (env : Compiler.Env)
    (ρ : IEnv) (regs : Regs) (K G : List CEnt) (m₀ : MemoryState) : Prop :=
  VarState R (O ++ V) m₀ env ρ regs ∧ Keep BorB.G0 BorB.T0 M G m₀ ∧ GlobalsOK M ∧ TokRel env regs W K

variable {K G G' : List CEnt}

theorem VS.gl (h : VS R M O V W env ρ regs K G m₀) : GlobalsOK m₀ := GlobalsOK.keep h.2.2.1 h.2.1

theorem VS.papMem (h : VS R M O V W env ρ regs K G m₀) (Pg : IProg) : PapMem R Pg m₀ :=
  papMem_of_globalsOK h.gl

theorem VS.setRegs (h : VS R M O V W env ρ regs K G m₀) (hn : NamesBelow env n)
    (ha : AgreeBelow n regs regs') : VS R M O V W env ρ regs' K G m₀ :=
  ⟨h.1.mono hn (Extends.refl _) ha, h.2.1, h.2.2.1, h.2.2.2.imp fun _ _ _ h => h.mono hn ha⟩

theorem VS.sub (h : VS R M O V W env ρ regs K G m₀) (hO : ∀ x, x ∈ O' ∨ x ∈ V' → x ∈ O ∨ x ∈ V) :
    VS R M O' V' W env ρ regs K G m₀ :=
  ⟨h.1.sub fun x hx => List.mem_append.mpr (hO x (List.mem_append.mp hx)), h.2⟩

theorem VS.congr (h : VS R M O V W env ρ regs K G m₀) (he : env'.vars = env.vars) :
    VS R M O V W env' ρ regs K G m₀ :=
  ⟨h.1.congr he, h.2.1, h.2.2.1, h.2.2.2.imp fun _ _ _ ⟨q, h1, h2⟩ => ⟨q, by rw [he]; exact h1, h2⟩⟩

theorem VS.acc (_ : VS R M O V W env ρ regs K G m₀) {x : FVarId} (hx : x ∈ O ∨ x ∈ V) :
    Acc (O ++ V) env x := .inl (List.mem_append.mpr hx)

/-- After a decrement. -/
theorem VS.subOK [LiveB] {Tk : List Nat} (h : VS R M O V W env ρ regs K G m₀) (hT : ∀ a ∈ BorB.T0, a ∈ Tk)
    (hs : SubOK Tk G G') : VS R M O V W env ρ regs K G' m₀ :=
  ⟨h.1, h.2.1.subOK hT hs, h.2.2⟩

/-- A borrowed variable holds an address held by the current references. -/
theorem VS.heldY {T : List Nat} (h : VS R M O V W env ρ regs K G m₀) (hT : ∀ a ∈ BorB.T0, a ∈ T)
    {y : FVarId} (hy : y ∈ BorB.Y) {a : Nat} (hya : VarAddr env regs y a) : Held G T a :=
  (h.1.held y hy a hya).cur h.2.1 hT

/-- Over an extension of the view. -/
theorem VS.ext {U : List CEnt} {D : List Nat} (h : VS R M O V W env ρ regs K G m₀)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hobj : ∀ e ∈ G, ∃ n, CAny m e n) (hn : NamesBelow env n)
    (he : Extends m₀ m₀') : VS R M O V W env ρ regs K G m₀' :=
  ⟨h.1.mono hn he (AgreeBelow.refl _ _), h.2.1.ext hv hobj he, h.2.2⟩

/-- **`let x := e`** for a borrowed projection or a scalar `x`: the view, the objects and the tokens are the
    same. -/
theorem VS.letY {x : FVarId} {v : IVal} {r : String} {bt : RTy} {rv : RuntimeValue}
    (h : VS R M O V W env ρ regs K G m₀) (hn : NamesBelow env n)
    (ha : AgreeBelow n regs regs') (hr : regs' r = some rv) (hrel : Rv R m₀ bt v rv)
    (hyW : x ∉ W.map Prod.fst)
    (hY : x ∈ BorB.Y → ∀ a, a < 2 ^ 64 → rv = .addr (.val ⟨UInt64.ofNat a⟩) → Held BorB.G0 BorB.T0 a) :
    VS R M (x :: O) V W { env with vars := env.vars.insert x (r, bt) } ((x, v) :: ρ) regs' K G m₀ :=
  ⟨varState_letY h.1 hn (Extends.refl _) ha hr hrel hY, h.2.1, h.2.2.1,
    h.2.2.2.imp fun w hw _ hz => hz.let (fun hw' => hyW (hw' ▸ List.mem_map.mpr ⟨w, hw, rfl⟩)) hn ha⟩

/-- **`let x := e`** for an object `x` that becomes owned, over an extension of the view. -/
theorem VS.let {x : FVarId} {v : IVal} {r : String} {rv : RuntimeValue} {U : List CEnt} {D : List Nat}
    (h : VS R M O V W env ρ regs K G m₀) (hv : CountViewD (U.map CEnt.a) D m₀ m)
    (hobj : ∀ e ∈ G, ∃ n, CAny m e n) (hn : NamesBelow env n) (he : Extends m₀ m₀')
    (ha : AgreeBelow n regs regs') (hr : regs' r = some rv) {bt : RTy} (hrel : Rv R m₀' bt v rv)
    (hyY : x ∉ BorB.Y) (hyW : x ∉ W.map Prod.fst) (hG : ∀ e ∈ G, e ∈ G') :
    VS R M (x :: O) V W { env with vars := env.vars.insert x (r, bt) } ((x, v) :: ρ) regs' K G' m₀' :=
  ⟨varState_let h.1 hn he ha hr hrel hyY, (h.2.1.ext hv hobj he).mono hG, h.2.2.1,
    h.2.2.2.imp fun w hw _ hz => hz.let (fun hw' => hyW (hw' ▸ List.mem_map.mpr ⟨w, hw, rfl⟩)) hn ha⟩

/-- A new borrowed variable is accessible. -/
theorem VS.mvV {x : FVarId} (h : VS R M (x :: O) V W env ρ regs K G m₀) :
    VS R M O (x :: V) W env ρ regs K G m₀ :=
  h.sub fun z hz => by
    rcases hz with hz | hz
    · exact .inl (List.mem_cons_of_mem _ hz)
    · rcases List.mem_cons.mp hz with hz | hz
      · exact .inl (hz ▸ List.mem_cons_self)
      · exact .inr hz

theorem VS.dropO {x : FVarId} (h : VS R M (x :: O) V W env ρ regs K G m₀) :
    VS R M O V W env ρ regs K G m₀ :=
  h.sub fun _ hz => hz.imp (List.mem_cons_of_mem _) id

/-- **After a call that keeps what `T` holds**: the variables `O'`, `V'` whose addresses are in `T`. -/
theorem VS.keep [NoKinds R] {U : List CEnt} {D Tk T : List Nat} (h : VS R M O V W env ρ regs K G m₀)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hh : PureVeir.Proof.CHeap U m G Tk) (hcl : CClosed G Tk)
    (hT0 : ∀ a ∈ BorB.T0, a ∈ T) (hT : ∀ a ∈ T, a ∈ Tk) (H : Keep G T m₀ G' m₀')
    (hO : ∀ x, x ∈ O' ∨ x ∈ V' → x ∈ O ∨ x ∈ V)
    (ha : ∀ x, x ∈ O' ∨ x ∈ V' → ∀ a, VarAddr env regs x a → a ∈ T)
    (hrc : ∀ x v, (x ∈ O' ∨ x ∈ V') ∨ x ∈ BorB.Y → ρ.find? x = some v → IVal.FirstClass v → RCVal v) :
    VS R M O' V' W env ρ regs K G' m₀' := by
  refine ⟨h.1.keep hv hh hcl (fun a h => hcl a (List.mem_append_left _ (hT a h))) H
    (fun x hx => List.mem_append.mpr (hO x (List.mem_append.mp hx))) (fun x hx a hxa => ?_)
    (fun x v hx => hrc x v (hx.imp List.mem_append.mp id)), h.2.1.trans H hT0, h.2.2⟩
  rcases hx with hx | hx
  · exact .root a (ha x (List.mem_append.mp hx) a hxa)
  · exact h.heldY hT0 hx hxa

/-- The values of the arguments at their addresses. -/
theorem listRel_rvA (hvs : VarState R O m₀ env ρ regs) :
    ∀ {xs : List FVarId} {vs : List IVal} {La : List Nat}, (∀ x ∈ xs, Acc O env x) →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      ListRel (VarAddr env regs) xs La →
      ∀ i (h1 : i < vs.length) (h2 : i < (La.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).length),
        Rv R m₀ .obj vs[i] (La.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩))[i]
  | [], [], [], _, .nil, .nil, i, h1, _ => absurd h1 (by simp)
  | x :: xs, v :: vs, a :: La, hA, .cons ⟨hx, hfc⟩ hr, .cons ⟨q, hq, hrq, _⟩ ha, i, h1, h2 => by
    cases i with
    | zero =>
      obtain ⟨s, t, rv, hs, hr', hrel⟩ := hvs.old x v (hA x List.mem_cons_self) hx hfc
      rw [hq] at hs; cases hs
      rw [hrq] at hr'; cases hr'
      simpa using hrel
    | succ i =>
      simp only [List.map_cons, List.getElem_cons_succ]
      exact listRel_rvA hvs (fun z hz => hA z (List.mem_cons_of_mem _ hz)) hr ha i (by simpa using h1)
        (by simpa using h2)

/-- The addresses of object variables bound to values. -/
theorem listRel_addrs (hvs : VarState R O m₀ env ρ regs) :
    ∀ {xs : List FVarId} {vs : List IVal}, (∀ x ∈ xs, Acc O env x) →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) → ∃ as, ListRel (VarAddr env regs) xs as
  | [], [], _, .nil, _ => ⟨[], .nil⟩
  | x :: xs, _ :: _, hA, .cons hv h, hxo => by
    obtain ⟨q, hq⟩ := hxo x List.mem_cons_self
    obtain ⟨a, ha⟩ := hvs.addr (hA x List.mem_cons_self) hq hv.1 hv.2
    obtain ⟨as, has⟩ := listRel_addrs hvs (fun z hz => hA z (List.mem_cons_of_mem _ hz)) h
      fun z hz => hxo z (List.mem_cons_of_mem _ hz)
    exact ⟨a :: as, .cons ha has⟩

end

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} [LiveB] [BorB] [CntBound]

/-- **The invariant of code under the counted heap**: the owned variables `O` (one reference per
    occurrence) hold the addresses `L`, the accessible borrowed variables `V` the addresses `Bw`, `W` are
    the token variables; the memory invariant with the references `L ++ Tx` (`Tx`: held by the callers)
    and budget `B`. -/
def CntInv (R : RtCtx) (M : MemoryState) (U : List CEnt) (env : Compiler.Env) (ρ : IEnv)
    (O V : List FVarId) (W : List (FVarId × Nat)) (Tx : List Nat) (B : Nat) (regs : Regs) (m : MemoryState) :
    Prop :=
  ∃ L Bw, ListRel (VarAddr env regs) O L ∧ ListRel (VarAddr env regs) V Bw ∧
    CMem U (VS R M O V W env ρ regs) (L ++ Tx) Bw B m

/-- The pre-condition of code: the names of the environment are old, and the invariant. -/
def CntPre (R : RtCtx) (M : MemoryState) (U : List CEnt) (env : Compiler.Env) (ρ : IEnv)
    (O V : List FVarId) (W : List (FVarId × Nat)) (Tx : List Nat) (B : Nat) :
    List MBlock → Nat → Regs → MemoryState → Prop :=
  fun _ n regs m => NamesBelow env n ∧ CntInv R M U env ρ O V W Tx B regs m

/-- The pre-condition with the universe of counted objects existential. -/
def CntPreE (R : RtCtx) (M : MemoryState) (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId)
    (W : List (FVarId × Nat)) (Tx : List Nat) (B : Nat) : List MBlock → Nat → Regs → MemoryState → Prop :=
  fun bs n regs m => ∃ U, CntPre R M U env ρ O V W Tx B bs n regs m

section
variable {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O O' V : List FVarId}
  {W W' : List (FVarId × Nat)} {Tx : List Nat} {B : Nat} {regs regs' : Regs} {m : MemoryState} {n : Nat}

theorem CntInv.mono (h : CntInv R M U env ρ O V W Tx B regs m) (hn : NamesBelow env n)
    (ha : AgreeBelow n regs regs') : CntInv R M U env ρ O V W Tx B regs' m := by
  obtain ⟨L, Bw, h1, h2, h3⟩ := h
  exact ⟨L, Bw, forall₂_imp h1 fun _ _ h => h.mono hn ha, forall₂_imp h2 fun _ _ h => h.mono hn ha,
    h3.imp fun _ _ _ hv => hv.setRegs hn ha⟩

theorem CntInv.perm (h : CntInv R M U env ρ O V W Tx B regs m) (hp : O.Perm O') :
    CntInv R M U env ρ O' V W Tx B regs m := by
  obtain ⟨L, Bw, hO, hV, hmem⟩ := h
  obtain ⟨L', hO', hL⟩ := listRel_perm hO hp
  exact ⟨L', Bw, hO', hV, (hmem.perm (hL.append_right Tx)).imp fun _ _ _ hv =>
    hv.sub fun x hx => hx.imp hp.mem_iff.mpr id⟩

/-- The order of the token variables does not matter. -/
theorem CntInv.permW (h : CntInv R M U env ρ O V W Tx B regs m) (hp : W.Perm W') :
    CntInv R M U env ρ O V W' Tx B regs m := by
  obtain ⟨L, Bw, hO, hV, hmem⟩ := h
  refine ⟨L, Bw, hO, hV, hmem.imp fun K G m₀ ⟨h1, h2, h3, ks, h4, h5⟩ => ?_⟩
  obtain ⟨ks', h4', hks⟩ := listRel_perm h4 hp
  exact ⟨h1, h2, h3, ks', h4', h5.trans ((hks.filterMap id).append_right _)⟩

/-- **A borrowed variable can be read at any time**: its address is held by the caller, so it is a
    box or a reference of the current heap. -/
theorem CntInv.access (hTx : ∀ a ∈ BorB.T0, a ∈ Tx) (h : CntInv R M U env ρ O V W Tx B regs m)
    {y : FVarId} (hy : y ∈ BorB.Y) {q : String} {v : IVal}
    (hq : env.vars[y]? = some (q, .obj)) (hv : ρ.find? y = some v) (hfc : IVal.FirstClass v) :
    CntInv R M U env ρ O (y :: V) W Tx B regs m := by
  obtain ⟨L, Bw, hO, hV, m₀, D, G, K, hvw, hinv, hvs, hch, hcl, hb, hBw⟩ := h
  obtain ⟨a, hya⟩ := hvs.1.addr (.inr (.inl hy)) hq hv hfc
  have hcur := hvs.heldY (T := L ++ Tx) (fun b hb => List.mem_append_right _ (hTx b hb)) hy hya
  refine ⟨L, a :: Bw, hO, .cons hya hV, m₀, D, G, K, hvw, hinv, ⟨⟨fun x v hacc => ?_, hvs.1.held⟩, hvs.2⟩,
    hch, hcl, hb, fun p hp => ?_⟩
  · refine hvs.1.old x v ?_
    rcases hacc with h | h | h
    · rcases List.mem_append.mp h with h | h
      · exact .inl (List.mem_append_left _ h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr (.inl hy)
        · exact .inl (List.mem_append_right _ h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact hcur.ref
    · exact hBw p hp
end

/-- **The `return` rule under the counted heap**: the only owned variable `x` is returned with its
    reference; no token variable is left. -/
theorem sim_ret_cnt {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {V : List FVarId}
    {Tx : List Nat} {B : Nat} {x : FVarId} {q : String} {w : IVal} (hret : ctx.selfRet = .obj)
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some w) (hfc : IVal.FirstClass w) :
    CTriple ctx T call (genCode env (.return x)) (CntPre R M U env ρ [x] V [] Tx B)
      (CntPost R BorB.K0 BorB.G0 BorB.T0 M U Tx B w) := by
  rw [genCode]
  refine CTriple.bind_var fun st hst => ?_
  obtain ⟨v, t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = v ∧ RTy.obj = t := by simpa using hst
  refine CTriple.bind_read ?_
  have hco : ∀ t' : RTy, coerce q t' t' = (pure q : GenM String) := by
    intro t'; cases t' <;> simp [coerce]
  rw [hret]
  simp only [hco, pure_bind]
  refine CTriple.conseq (CTriple.ret q _ (CntPost R BorB.K0 BorB.G0 BorB.T0 M U Tx B w)) ?_ (fun _ _ h => h)
  rintro bs n regs m ⟨-, L, Bw, hO, -, hmem⟩
  cases hO with
  | cons hr hnil =>
    cases hnil
    rename_i p
    obtain ⟨q', hq', hrq, hlt⟩ := hr
    rw [hq] at hq'; cases hq'
    refine ⟨_, hrq, p, rfl, hlt, ?_⟩
    obtain ⟨m₀, D, G, K, hv, hinv, hvs, hch, hcl, hb, -⟩ := hmem
    obtain ⟨s, t, rv, hs, hr, hrel⟩ := hvs.1 x w (.inl (by simp)) hx hfc
    rw [hq] at hs; cases hs
    rw [hrq] at hr; cases hr
    simp only [List.singleton_append] at hb
    exact ⟨m₀, D, G, BorB.K0, hv, hinv, ⟨hrel, hvs.2.1, rfl⟩, hch.permK hvs.2.2.2.nil, hcl, by omega,
      fun _ h => by cases h⟩

/-- **A declaration with borrowed parameters from a simulation of its body**: the text of
    `RcBorrow`'s `compileDecl_cnt_of`; the callers' tokens `K` are `BorB.K0`. -/
theorem compileDecl_cnt_of {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg}
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {tys : List RTy}
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys) (hobj : ∀ t ∈ tys, t = .obj)
    (hr : rtyOf d.type = .ok .obj) (hself : hasSelfTail d.name body = false)
    (hnd : (declParams d).Nodup) (hc : Compiler.compileDecl Pg ms d N = .ok (fn, ms'))
    {K U : List CEnt} {Tx : List Nat} {B Bk : Nat} {vs : List IVal} {fl : List Bool}
    (hC : ∀ k (M : MemoryState), EntryOK BorB.G0 BorB.T0 → CTriple (declFnCtx Pg d tys N) T call
      (genCode { vars := foldVars (d.params.toList.zip
        (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ } body)
      (CntPreE R M { vars := foldVars (d.params.toList.zip
        (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams d) vs) (selT fl (declParams d)) [] [] Tx B)
      (fun rv m' => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        CntPostE R BorB.K0 BorB.G0 BorB.T0 M Tx Bk w rv m'))
    {as : List Nat} (hlen : vs.length = d.params.size) (hlenA : as.length = d.params.size)
    (has : ∀ a ∈ as, a < 2 ^ 64)
    {m m₀ : MemoryState} {D : List Nat} {G : List CEnt}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (hbor : ∀ a ∈ selF fl as, Held G Tx a) (hG0 : BorB.G0 = G) (hT0 : BorB.T0 = Tx) (hK0 : BorB.K0 = K)
    (hY : ∀ y ∈ BorB.Y, y ∈ declParams d → y ∈ selF fl (declParams d))
    (hch : CHeap K U m G (selT fl as ++ Tx)) (hcl : CClosed G (selT fl as ++ Tx))
    (hb : total G (selT fl as ++ Tx) + B < CntBound.W) (f : Nat) :
    OkOrFail (runFuncCFG T call f fn
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R K G Tx m₀ Tx Bk w rv r.1 := by
  unfold Compiler.compileDecl at hc
  simp only [hbody, htys, hr, hself, Bool.false_eq_true, ite_false, runFn] at hc
  simp only [bind, Except.bind, pure, Except.pure] at hc
  split at hc
  · cases hc
  rename_i res hres
  simp only [Except.ok.injEq, Prod.mk.injEq] at hc
  obtain ⟨rfl, -⟩ := hc
  split at hres
  · cases hres
  rename_i v0 hv0
  simp only [Except.ok.injEq] at hres
  subst hres
  obtain ⟨⟨u, fs'⟩, ms''⟩ := v0
  let ps := tys
  have htl : tys.length = d.params.size := by
    simpa using mapM_rtyOf_length _ _ htys
  let ctx : FnCtx := { prog := Pg, self := d.name, selfParams := ps, selfRet := RTy.obj, loop := none, applyN := N }
  let args : List RuntimeValue := as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)
  let m1 : MemoryState := { m with depth := m.depth + 1 }
  have hargs : args.length = d.params.size := by simp [args, hlenA]
  have hrelv : ∀ j (h1 : j < vs.length) (h2 : j < args.length) (h3 : j < tys.length),
      Rv R m₀ tys[j] vs[j] args[j] := by
    intro j h1 h2 h3
    rw [hobj _ (List.getElem_mem h3)]
    have h2' : j < as.length := by simpa [args] using h2
    have ha : args[j] = .addr (.val ⟨UInt64.ofNat as[j]⟩) := by simp [args]
    rw [ha]
    change RObj R m₀ vs[j] (UInt64.ofNat as[j]).toNat
    have e : (UInt64.ofNat as[j]).toNat = as[j] :=
      UInt64.toNat_ofNat_of_lt (show as[j] < 2 ^ 64 from has _ (List.getElem_mem h2'))
    rw [e]; exact hrel j h1 h2'
  obtain ⟨regs0, hb0, hvs0, hnb0, hfc0⟩ := params_setupT (m := m₀) (tys := tys) hlen hargs htl
    hrelv 0
  obtain ⟨regs0', hb0', hr0⟩ := bindArgs_names d.params.size 0 (tys.map RTy.mty) args (by simp [htl])
    hargs
  rw [hb0] at hb0'
  cases hb0'
  have hO := varAddr_params (regs := regs0) htl hobj hnd hlenA has hr0
  -- the generator as a `CTriple`
  have hCT : CTriple ctx T call ((ps.mapM fun _ => PureVeir.Compiler.fresh "x") >>= fun names =>
      genCode { vars := foldVars (d.params.toList.zip (names.zip ps)) ∅ } body)
      (fun _ n r m' => n = 0 ∧ r = regs0 ∧ m' = m1)
      (fun rv m' => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        CntPostE R BorB.K0 BorB.G0 BorB.T0 m₀ Tx Bk w rv m') := by
    refine CTriple.bindS (S := fun names => ∃ k, names = (List.range' k d.params.size).map (nm "x"))
      (Q' := fun _ names n r m' => names = (List.range' 0 d.params.size).map (nm "x") ∧
        n = d.params.size ∧ r = regs0 ∧ m' = m1)
      (fun fs ms a fs' ms' h => by
        rw [mapM_fresh_run (ctx := ctx) "x" ps fs ms] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨fs.next, by rw [← h.1.1, show ps.length = d.params.size from htl]⟩)
      (fun bs => Triple.conseq (Triple.freshList ps _) ?_ (fun _ _ _ _ h => h)) fun names hS => ?_
    · rintro n r m' ⟨rfl, rfl, rfl⟩; simp [ps, htl]
    · obtain ⟨k, rfl⟩ := hS
      have hE : EntryOK BorB.G0 BorB.T0 := by
        rw [hG0, hT0]
        exact ⟨_, hcl, fun a ha => List.mem_append_right _ ha⟩
      refine CTriple.conseq (hC k m₀ hE) ?_ (fun _ _ h => h)
      rintro bs n r m' ⟨hk, rfl, rfl, rfl⟩
      rw [hk]
      refine ⟨U, by simpa using hnb0, selT fl as, [], listRel_selT fl hO, .nil, m₀, D, G, K, hv.depth _,
        hinv, ?_, hch.frame (DFrame.depth [] m _) (by simp) (by simp), hcl, hb, fun _ h => by cases h⟩
      refine ⟨⟨fun x v _ => hvs0 x v, fun y hy a hya => ?_⟩, by rw [hG0, hT0]; exact Keep.refl _ _ _, hgl,
        [], .nil, by rw [hK0]; simp⟩
      have hyp : y ∈ declParams d := by
        obtain ⟨q, hq, -⟩ := hya
        by_cases hyp : y ∈ declParams d
        · exact hyp
        · rw [foldVars_get_not _ _ _ fun hm => hyp ?_] at hq
          · simp at hq
          · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
            exact List.mem_map.mpr ⟨e.1, (List.of_mem_zip he).1, rfl⟩
      obtain ⟨a', ha', hya'⟩ := forall₂_mem (listRel_selF fl hO) (hY y hy hyp)
      rw [hya.unique hya', hG0, hT0]
      exact hbor a' ha'
  obtain ⟨-, new, term, more, hbk, hl, hs⟩ := hCT _ _ _ _ hv0
  let params : List MArg := (List.map (fun k => toString "x" ++ toString k) (List.range ps.length)).zip (List.map RTy.mty ps)
  have hbs : fs'.blocks.toList = closeBlock (FnState.mk 0 #[] "entry" params #[]) new term :: more := by
    rw [hbk]; simp only [Array.toList_append, Array.toList_push, List.toList_toArray, List.nil_append,
      List.singleton_append]
    rfl
  have hres : Resolves fs'.blocks.toList more := by
    rw [hbs]; exact resolves_entry entry_not_new hl
  have hparams : params = ((List.range' 0 d.params.size).map (nm "x")).zip
      (tys.map RTy.mty) := by
    simp only [params, ps, htl]
    congr 1
    simp [List.range_eq_range', nm]; intros; rfl
  have hs0 := hs fs'.blocks.toList hres regs0 m1 ⟨rfl, rfl, rfl⟩ f
  have hb0'' : bindArgs params (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)) =
      some regs0 := by rw [hparams]; exact hb0
  simp only [runFuncCFG]
  rw [hbs] at hs0 ⊢
  simp only [closeBlock, hb0''] at hs0 ⊢
  simp only [Array.toList_append, List.toList_toArray, List.nil_append, Array.toList_empty] at hs0 ⊢
  refine hs0.bind fun s hs => ?_
  rw [hG0, hT0, hK0] at hs
  obtain ⟨w, hev, U', p, hp, hplt, m₀', D', G', K', hv', hinv', ⟨hrw, hext, rfl⟩, hch', hcl', hb', -⟩ := hs
  refine OkOrFail.ok ⟨w, hev, s.1, rfl, U', p, hp, hplt, m₀'.popFrame m.depth, D', G', K', hv'.popFrame _,
    heapInv_popFrame hinv' _, ⟨Rv_mono_ext (extends_popFrame _ _) hrw,
      hext.ext hv' (fun e he => ⟨_, hch'.obj e he⟩) (extends_popFrame _ _), rfl⟩,
    hch'.frame (DFrame.popFrame [] _ _) (by simp) (by simp), hcl', hb', fun _ h => by cases h⟩

variable {Φ : List MBlock → Prop}

/-- A triple for every list of counted headers is one for some list. -/
theorem CTripleJ.liftU {g : GenM Unit} {R : RtCtx} [NoKinds R] {M : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {O V : List FVarId} {W : List (FVarId × Nat)} {Tx : List Nat} {B : Nat}
    {Q : RuntimeValue → MemoryState → Prop}
    (h : ∀ U, CTripleJ ctx T call Φ g (CntPre R M U env ρ O V W Tx B) Q) :
    CTripleJ ctx T call Φ g (CntPreE R M env ρ O V W Tx B) Q :=
  CTripleJ.of_forall (ι := List CEnt) (Pi := fun U => CntPre R M U env ρ O V W Tx B) (Q := fun _ => Q) h
    (fun _ _ _ _ ⟨U, hU⟩ => ⟨U, hU, fun _ _ h => h⟩)

end PureVeir.Proof.RcMain.Live.Reu
