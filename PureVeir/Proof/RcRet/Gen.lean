module

public import PureVeir.Proof.RcRet.Base
public import PureVeir.Proof.RcFree.Join
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.Pointer.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# Generators whose code returns

`Triple` and `CTriple` for runs that return, with their rules. The text is that of `Gen`, `GenOps`, `SimCode`, `Cfg`,
`SimCfg`, `SimDecl`, `SimCtorFields`, `ArgsT`, `RCCode`, `RCCntDecl`, `RCCtor`, `CasesTail`, `CasesObj`, `RCJoinRules`
and `RcMain/PrimRule`, with `OkOrFail` of `RcRet/Base.lean` and runs without fuel.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {α β : Type}

/-- See the module doc. -/
def Triple (ctx : FnCtx) (T : MTy → TypeAttr) (call : CallOracle) (g : GenM α)
    (P : Nat → Regs → MemoryState → Prop) (Q : α → Nat → Regs → MemoryState → Prop) : Prop :=
  ∀ fs ms a fs' ms', g ctx fs ms = .ok ((a, fs'), ms') →
    fs'.blocks = fs.blocks ∧ fs'.cur = fs.cur ∧ fs'.curArgs = fs.curArgs ∧ fs.next ≤ fs'.next ∧
    ∃ new : List MOp, fs'.ops = fs.ops ++ new.toArray ∧
      ∀ regs m, P fs.next regs m →
        OkOrFail (execOps T call new (regs, m)) fun s => Q a fs'.next s.1 s.2

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}
theorem Triple.pure (a : α) (Q : α → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (Pure.pure a : GenM α) (Q a) Q := by
  intro fs ms a' fs' ms' h
  change Except.ok ((a, fs), ms) = _ at h
  cases h
  refine ⟨rfl, rfl, rfl, Nat.le_refl _, [], by simp, fun regs m hp => ?_⟩
  exact OkOrFail.ok hp

theorem Triple.bind {g : GenM α} {f : α → GenM β} {P : Nat → Regs → MemoryState → Prop}
    {Q : α → Nat → Regs → MemoryState → Prop} {R : β → Nat → Regs → MemoryState → Prop}
    (hg : Triple ctx T call g P Q) (hf : ∀ a, Triple ctx T call (f a) (Q a) R) :
    Triple ctx T call (g >>= f) P R := by
  intro fs ms b fs'' ms'' h
  change (do let ((a, fs'), ms') ← g ctx fs ms; f a ctx fs' ms') = _ at h
  cases hr : g ctx fs ms with
  | error e => rw [hr] at h; cases h
  | ok r =>
    obtain ⟨⟨a, fs'⟩, ms'⟩ := r
    rw [hr] at h
    change f a ctx fs' ms' = _ at h
    obtain ⟨hb1, hc1, ha1, hn1, new1, ho1, hs1⟩ := hg fs ms a fs' ms' hr
    obtain ⟨hb2, hc2, ha2, hn2, new2, ho2, hs2⟩ := hf a fs' ms' b fs'' ms'' h
    refine ⟨hb2.trans hb1, hc2.trans hc1, ha2.trans ha1, Nat.le_trans hn1 hn2, new1 ++ new2,
      by rw [ho2, ho1]; simp, fun regs m hp => ?_⟩
    rw [execOps_append]
    exact (hs1 regs m hp).bind fun s hs => hs2 s.1 s.2 hs

theorem Triple.conseq {g : GenM α} {P P' : Nat → Regs → MemoryState → Prop}
    {Q Q' : α → Nat → Regs → MemoryState → Prop} (h : Triple ctx T call g P Q)
    (hP : ∀ n r m, P' n r m → P n r m) (hQ : ∀ a n r m, Q a n r m → Q' a n r m) :
    Triple ctx T call g P' Q' := by
  intro fs ms a fs' ms' hr
  obtain ⟨h1, h2, h3, h4, new, h5, h6⟩ := h fs ms a fs' ms' hr
  exact ⟨h1, h2, h3, h4, new, h5, fun regs m hp =>
    (h6 regs m (hP _ _ _ hp)).mono fun s hs => hQ _ _ _ _ hs⟩

/-- Two generators that agree on the context have the same triples. -/
theorem Triple.of_run_eq {g g' : GenM α} {P : Nat → Regs → MemoryState → Prop}
    {Q : α → Nat → Regs → MemoryState → Prop} (he : g ctx = g' ctx)
    (h : Triple ctx T call g' P Q) : Triple ctx T call g P Q := by
  unfold Triple; rw [he]; exact h

/-- A precondition that holds at every counter can be strengthened by the counter's lower
    bound: the run starts at some counter `n` and ends at `n' ≥ n`. -/
theorem Triple.counter {g : GenM α} {P : Nat → Regs → MemoryState → Prop}
    {Q : α → Nat → Regs → MemoryState → Prop}
    (h : ∀ n₀, Triple ctx T call g (fun n r m => n = n₀ ∧ P n r m)
      (fun a n r m => n₀ ≤ n ∧ Q a n r m)) :
    Triple ctx T call g P Q := by
  intro fs ms a fs' ms' hr
  obtain ⟨h1, h2, h3, h4, new, h5, h6⟩ := h fs.next fs ms a fs' ms' hr
  exact ⟨h1, h2, h3, h4, new, h5, fun regs m hp =>
    (h6 regs m ⟨rfl, hp⟩).mono fun s hs => hs.2⟩

theorem Triple.throw {e : CompileError} {P : Nat → Regs → MemoryState → Prop}
    {Q : α → Nat → Regs → MemoryState → Prop} :
    Triple ctx T call (throw e : GenM α) P Q := by
  intro fs ms a fs' ms' h
  cases h

theorem Triple.read (Q : FnCtx → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (MonadReader.read : GenM FnCtx) (Q ctx) Q := by
  intro fs ms a fs' ms' h
  change Except.ok ((ctx, fs), ms) = _ at h
  cases h
  exact ⟨rfl, rfl, rfl, Nat.le_refl _, [], by simp, fun regs m hp => OkOrFail.ok hp⟩

theorem Triple.modifyMod (f : ModState → ModState) (Q : Unit → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (modifyThe ModState f : GenM Unit) (Q ()) Q := by
  intro fs ms a fs' ms' h
  change Except.ok (((), fs), f ms) = _ at h
  cases h
  exact ⟨rfl, rfl, rfl, Nat.le_refl _, [], by simp, fun regs m hp => OkOrFail.ok hp⟩

theorem Triple.fresh {p : String} (Q : String → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (PureVeir.Compiler.fresh p)
      (fun n r m => Q (p ++ toString n) (n + 1) r m) Q := by
  intro fs ms a fs' ms' h
  change Except.ok ((p ++ toString fs.next, { fs with next := fs.next + 1 }), ms) = _ at h
  cases h
  refine ⟨rfl, rfl, rfl, Nat.le_succ _, [], by simp, fun regs m hp => OkOrFail.ok ?_⟩
  exact hp

theorem Triple.emit (o : MOp) (Q : Unit → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (PureVeir.Compiler.emit o)
      (fun n r m => OkOrFail (execOp T call o (r, m)) fun s => Q () n s.1 s.2) Q := by
  intro fs ms a fs' ms' h
  change Except.ok (((), { fs with ops := fs.ops.push o }), ms) = _ at h
  cases h
  refine ⟨rfl, rfl, rfl, Nat.le_refl _, [o], by simp, fun regs m hp => ?_⟩
  rw [execOps_cons]
  exact hp.bind fun s hs => by rw [execOps_nil]; exact OkOrFail.ok hs

def RetTriple (ctx : FnCtx) (T : MTy → TypeAttr) (call : CallOracle) (g : GenM Unit)
    (P : Nat → Regs → MemoryState → Prop) (Q : RuntimeValue → MemoryState → Prop) : Prop :=
  ∀ fs ms fs' ms', g ctx fs ms = .ok (((), fs'), ms') →
    ∃ new v ty, fs'.blocks = fs.blocks.push (retBlock fs new v ty) ∧
      ∀ regs m, P fs.next regs m →
        OkOrFail (execOps T call new (regs, m)) fun s => ∃ rv, s.1 v = some rv ∧ Q rv s.2

theorem RetTriple.ret (v : String) (ty : MTy) (Q : RuntimeValue → MemoryState → Prop) :
    RetTriple ctx T call (terminate (.ret (v, ty)))
      (fun _ regs m => ∃ rv, regs v = some rv ∧ Q rv m) Q := by
  intro fs ms fs' ms' h
  change Except.ok (((), { fs with blocks := fs.blocks.push ⟨fs.cur, fs.curArgs, fs.ops, .ret (v, ty)⟩, ops := #[], cur := "dead", curArgs := [] }), ms) = _ at h
  cases h
  refine ⟨[], v, ty, by simp [retBlock], fun regs m hp => ?_⟩
  rw [execOps_nil]; exact OkOrFail.ok hp


theorem Triple.frame {α : Type} {g : GenM α} {P : Nat → Regs → MemoryState → Prop}
    {Q : α → Nat → Regs → MemoryState → Prop} (φ : Prop) (h : Triple ctx T call g P Q) :
    Triple ctx T call g (fun n r m => P n r m ∧ φ) (fun a n r m => Q a n r m ∧ φ) := by
  intro fs ms a fs' ms' hr
  obtain ⟨h1, h2, h3, h4, new, h5, h6⟩ := h fs ms a fs' ms' hr
  exact ⟨h1, h2, h3, h4, new, h5, fun regs m ⟨hp, hφ⟩ =>
    (h6 regs m hp).mono fun s hs => ⟨hs, hφ⟩⟩


/-- The loop of the emitter over `[0:n]` (list form). -/
theorem Triple.forIn'_range' (I : Nat → Nat → Regs → MemoryState → Prop) :
    ∀ (len s : Nat) (g : (k : Nat) → k ∈ List.range' s len → PUnit → GenM (ForInStep PUnit)),
    (∀ k (hk : k ∈ List.range' s len), Triple ctx T call (g k hk PUnit.unit) (I k)
      (fun r n regs m => r = .yield PUnit.unit ∧ I (k + 1) n regs m)) →
    Triple ctx T call (forIn' (List.range' s len) PUnit.unit g) (I s) (fun _ => I (s + len))
  | 0, s, g, _ => by
    simp only [List.range'_zero, List.forIn'_nil, Nat.add_zero]
    exact Triple.pure PUnit.unit (fun _ => I s)
  | len + 1, s, g, hg => by
    simp only [List.range'_succ, List.forIn'_cons]
    refine Triple.bind (hg s (by simp)) fun r => ?_
    cases r with
    | done b =>
      exact Triple.conseq (Triple.pure b (fun _ => I (s + (len + 1))))
        (fun n regs m h => by cases h.1) (fun _ _ _ _ h => h)
    | yield b =>
      have := Triple.forIn'_range' I len (s + 1)
        (fun a m b => g a (by simp only [List.mem_range'_1] at m ⊢; omega) b)
        (fun k hk => hg k (by simp only [List.mem_range'_1] at hk ⊢; omega))
      cases b
      exact Triple.conseq this (fun n regs m h => h.2)
        (fun _ _ _ _ h => by rwa [show s + (len + 1) = s + 1 + len by omega])

theorem Triple.forRange (I : Nat → Nat → Regs → MemoryState → Prop) (n : Nat)
    (g : (k : Nat) → k ∈ [0:n] → PUnit → GenM (ForInStep PUnit))
    (hg : ∀ k (hk : k ∈ [0:n]), Triple ctx T call (g k hk PUnit.unit) (I k)
      (fun r n regs m => r = .yield PUnit.unit ∧ I (k + 1) n regs m)) :
    Triple ctx T call (forIn' [0:n] PUnit.unit g) (I 0) (fun _ => I n) := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  have := Triple.forIn'_range' I [0:n].size [0:n].start
    (fun a h b => g a (Std.Legacy.Range.mem_of_mem_range' h) b)
    (fun k hk => hg k (Std.Legacy.Range.mem_of_mem_range' hk))
  simpa [Std.Legacy.Range.size] using this


/-- The lookup `env.var x` is determined by `env`. -/
theorem Triple.bind_var {α : Type} {env : Compiler.Env} {x : FVarId} {f : String × RTy → GenM α}
    {P : Nat → Regs → MemoryState → Prop} {Q : α → Nat → Regs → MemoryState → Prop}
    (h : ∀ st, env.vars[x]? = some st → Triple ctx T call (f st) P Q) :
    Triple ctx T call (env.var x >>= f) P Q := by
  unfold Compiler.Env.var
  split
  · rename_i st hst
    rw [pure_bind]; exact h st hst
  · intro fs ms a fs' ms' h; cases h

/-- An argument at an object parameter (`argAs env a .obj`), for an environment of objects. -/
theorem Triple.exists {α ι : Type} [Inhabited ι] {g : GenM α}
    {P : ι → Nat → Regs → MemoryState → Prop} {Q : ι → α → Nat → Regs → MemoryState → Prop}
    (h : ∀ i, Triple ctx T call g (P i) (Q i)) :
    Triple ctx T call g (fun n r m => ∃ i, P i n r m) (fun a n r m => ∃ i, Q i a n r m) := by
  intro fs ms a fs' ms' hr
  obtain ⟨h1, h2, h3, h4, new, h5, -⟩ := h default fs ms a fs' ms' hr
  refine ⟨h1, h2, h3, h4, new, h5, fun regs m ⟨i, hi⟩ => ?_⟩
  obtain ⟨-, -, -, -, new', h5', h6'⟩ := h i fs ms a fs' ms' hr
  have : new' = new := by
    rw [h5] at h5'
    have := congrArg Array.toList h5'
    simpa using this.symm
  subst this
  exact (h6' regs m hi).mono fun s hs => ⟨i, hs⟩

/-- A generator whose run is determined by the context. -/
theorem Triple.bind_det {α β : Type} {g : GenM α} {k : α → GenM β} {a : α}
    {P : Nat → Regs → MemoryState → Prop} {Q : β → Nat → Regs → MemoryState → Prop}
    (hg : ∀ fs ms, g ctx fs ms = .ok ((a, fs), ms)) (h : Triple ctx T call (k a) P Q) :
    Triple ctx T call (g >>= k) P Q := by
  intro fs ms b fs' ms' hr
  rw [run_bind_ok (hg fs ms)] at hr
  exact h fs ms b fs' ms' hr


theorem Triple.of_run {g : GenM Unit} {c : Nat} {ops : Nat → List MOp}
    (hrun : ∀ fs ms, g ctx fs ms =
      .ok (((), { fs with next := fs.next + c, ops := fs.ops ++ (ops fs.next).toArray }), ms))
    (P : Nat → Regs → MemoryState → Prop) (Q : Unit → Nat → Regs → MemoryState → Prop)
    (h : ∀ n r m, P n r m → OkOrFail (execOps T call (ops n) (r, m)) fun s => Q () (n + c) s.1 s.2) :
    Triple ctx T call g P Q := by
  intro fs ms a fs' ms' hr
  rw [hrun] at hr; cases hr
  exact ⟨rfl, rfl, rfl, by simp, ops fs.next, rfl, fun regs m hp => h _ _ _ hp⟩


/-- The lookup of a variable by the emitter. -/
theorem Triple.var (env : Compiler.Env) (x : FVarId)
    (Q : String × RTy → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (env.var x) (fun n r m => ∀ st, env.vars[x]? = some st → Q st n r m) Q := by
  unfold Compiler.Env.var
  split
  · rename_i st hst
    exact Triple.conseq (Triple.pure st Q) (fun n r m h => h st hst) (fun _ _ _ _ h => h)
  · exact Triple.throw


/-- The names `fresh "x"` makes for the parameters. -/
theorem Triple.freshList {α : Type} (l : List α) (Q : List String → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (l.mapM fun _ => PureVeir.Compiler.fresh "x")
      (fun n r m => Q ((List.range' n l.length).map (nm "x")) (n + l.length) r m) Q := by
  induction l generalizing Q with
  | nil =>
    simp only [List.mapM_nil, List.length_nil, List.range'_zero, List.map_nil, Nat.add_zero]
    exact Triple.pure [] Q
  | cons a l ih =>
    simp only [List.mapM_cons]
    refine Triple.conseq (Triple.bind (Triple.fresh _) fun s =>
      Triple.bind (ih _) fun ss => Triple.pure (s :: ss) Q) ?_ (fun _ _ _ _ h => h)
    intro n r m h
    simp only [List.length_cons, List.range'_succ, List.map_cons] at h
    rw [show n + 1 + l.length = n + (l.length + 1) by omega]
    exact h

theorem constI_spec (w : Nat) (v : Int) (Q : String → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (constI w v)
      (fun n r m => Q (nm "c" n) (n + 1) (r.set (nm "c" n) (cInt w v)) m) Q := by
  unfold constI
  refine Triple.conseq (Triple.bind (Triple.fresh _) fun c =>
    Triple.bind (Triple.emit _ _) fun _ => Triple.pure c Q) ?_ (fun _ _ _ _ h => h)
  intro n r m h
  exact OkOrFail.ok h


/-- `lean_box k`. -/
theorem boxConst_spec {k : Nat} (hk : boxWord k < 2 ^ 64)
    (Q : String → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (boxConst k)
      (fun n r m => Q (nm "v" (n + 1)) (n + 2)
        ((r.set (nm "c" n) (cInt 64 (boxWord k))).set (nm "v" (n + 1))
          (.addr (.val (ptrAt (boxWord k))))) m) Q := by
  unfold boxConst
  refine Triple.conseq (Triple.bind (constI_spec _ _ _) fun c =>
    Triple.bind (Triple.fresh _) fun r => Triple.bind (Triple.emit _ _) fun _ =>
      Triple.pure r Q) ?_ (fun _ _ _ _ h => h)
  intro n r m h
  simp only [execOp, Regs.set_same, castSem, dite_true]
  rw [ptrFromInt_ofInt m hk]
  exact OkOrFail.ok h


/-- `p + off` for `off ≠ 0`: a `getelementptr`. -/
theorem at_spec {p : String} {off : Nat} (hoff : off ≠ 0)
    (Q : String → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (at_ p off)
      (fun n r m => ∃ P, r p = some (.addr P) ∧
        Q (nm "a" n) (n + 1) (r.set (nm "a" n) (.addr (gepSem P off))) m) Q := by
  unfold at_
  have : (off == 0) = false := by simpa using hoff
  simp only [this, Bool.false_eq_true, ite_false]
  refine Triple.conseq (Triple.bind (Triple.fresh _) fun c =>
    Triple.bind (Triple.emit _ _) fun _ => Triple.pure c Q) ?_ (fun _ _ _ _ h => h)
  rintro n r m ⟨P, hP, h⟩
  simp only [execOp, hP]
  exact OkOrFail.ok h

/-- A load at `p + off`. -/
theorem loadAt_spec {ty : MTy} {p : String} {off : Nat} (hoff : off ≠ 0)
    (Q : String → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (loadAt ty p off)
      (fun n r m => ∃ P, r p = some (.addr (.val P)) ∧
        OkOrFail (m.llvmLoad (gepPtr P off) (T ty)) fun rv =>
          Q (nm "v" (n + 1)) (n + 2)
            ((r.set (nm "a" n) (.addr (.val (gepPtr P off)))).set (nm "v" (n + 1)) rv) m) Q := by
  unfold loadAt
  refine Triple.conseq (Triple.bind (at_spec hoff _) fun q =>
    Triple.bind (Triple.fresh _) fun r => Triple.bind (Triple.emit _ _) fun _ =>
      Triple.pure r Q) ?_ (fun _ _ _ _ h => h)
  rintro n r m ⟨P, hP, hl⟩
  refine ⟨.val P, hP, ?_⟩
  simp only [execOp, Regs.set_same, gepSem_val]
  exact hl.bind fun rv hrv => by
    simp only [Interp.pure_eq]; exact OkOrFail.ok hrv

/-- A store of the value `v` at `p + off`. -/
theorem storeAt_spec {v : String} {ty : MTy} {p : String} {off : Nat} (hoff : off ≠ 0)
    (Q : Unit → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (storeAt v ty p off)
      (fun n r m => ∃ P, r p = some (.addr (.val P)) ∧ ∃ val,
        (r.set (nm "a" n) (.addr (.val (gepPtr P off)))) v = some val ∧
        OkOrFail (m.llvmStore (gepPtr P off) val) fun m' =>
          Q () (n + 1) (r.set (nm "a" n) (.addr (.val (gepPtr P off)))) m') Q := by
  unfold storeAt
  refine Triple.conseq (Triple.bind (at_spec hoff _) fun q => Triple.emit _ Q) ?_
    (fun _ _ _ _ h => h)
  rintro n r m ⟨P, hP, val, hv, hs⟩
  refine ⟨.val P, hP, ?_⟩
  simp only [execOp, Regs.set_same, gepSem_val, hv]
  exact hs.bind fun m' hm' => by simp only [Interp.pure_eq]; exact OkOrFail.ok hm'

/-- An argument at an object parameter (`argAs env a .obj`), for an environment of objects. -/
theorem argAs_spec {env : Compiler.Env} {a : Arg .impure} (hobj : ObjArg env a)
    (Q : String → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (argAs env a .obj)
      (fun n regs m => (∀ x, a = .fvar x → ∀ s, env.vars[x]? = some (s, .obj) → Q s n regs m) ∧
        ((∀ x, a ≠ .fvar x) → Q (nm "v" (n + 1)) (n + 2)
          ((regs.set (nm "c" n) (cInt 64 (boxWord 0))).set (nm "v" (n + 1))
            (.addr (.val (ptrAt (boxWord 0))))) m)) Q := by
  cases a with
  | fvar x =>
    simp only [argAs, argOf]
    refine Triple.bind_var fun st hst => ?_
    obtain ⟨v, t⟩ := st
    have ht := hobj v t hst; subst ht
    simp only [coerce]
    exact Triple.conseq (Triple.pure v Q) (fun n r m h => h.1 x rfl v hst) (fun _ _ _ _ h => h)
  | erased =>
    simp only [argAs, argOf, bind_assoc, pure_bind, coerce, bind_pure]
    refine Triple.conseq (boxConst_spec (k := 0) (by decide) Q) ?_ (fun _ _ _ _ h => h)
    intro n regs m h
    exact h.2 (fun x hx => by cases hx)
  | type e h => cases h

theorem argAs_specT {env : Compiler.Env} {a : Arg .impure} {t : RTy} (hty : ArgTy env a t)
    (Q : String → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (argAs env a t)
      (fun n regs m => (∀ x, a = .fvar x → ∀ s, env.vars[x]? = some (s, t) → Q s n regs m) ∧
        ((∀ x, a ≠ .fvar x) → Q (nm "v" (n + 1)) (n + 2)
          ((regs.set (nm "c" n) (cInt 64 (boxWord 0))).set (nm "v" (n + 1))
            (.addr (.val (ptrAt (boxWord 0))))) m)) Q := by
  cases a with
  | fvar x =>
    simp only [argAs, argOf]
    refine Triple.bind_var fun st hst => ?_
    obtain ⟨v, t'⟩ := st
    have ht := hty.1 x rfl v t' hst; subst ht
    rw [coerce_self]
    exact Triple.conseq (Triple.pure v Q) (fun n r m h => h.1 x rfl v hst) (fun _ _ _ _ h => h)
  | erased =>
    have ht : t = .obj := hty.2 (fun x hx => by cases hx)
    subst ht
    exact argAs_spec (a := .erased) trivial Q
  | type e h => cases h


/-! ## A loop of calls -/

/-- The emitted loop of `K` calls `f(p)` (`inc x K`, `dec x K`) under an invariant `I j` of the
    memory after `j` calls: the registers change only at names made after `n₀`. -/
theorem Triple.callLoopI {ctx : FnCtx} (f p : String) (n₀ : Nat) (regs₀ : Regs)
    (I : Nat → MemoryState → Prop) (K : Nat) (hold : ∀ j m, j < K → I j m → OldName n₀ p ∧ ∃ rv, regs₀ p = some rv)
    (hstep : ∀ j m rv, regs₀ p = some rv → j < K → I j m →
      OkOrFail (call (sym f) #[rv] m) (fun r => (∃ v, r.2 = #[v]) ∧ I (j + 1) r.1)) :
    ∀ (l : List Nat) (j : Nat), j + l.length ≤ K →
      Triple ctx T call (forIn l PUnit.unit (callBody f p))
        (fun n regs m => n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧ I j m)
        (fun _ n regs m => n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧ I (j + l.length) m)
  | [], j, _ => by
    simp only [List.forIn_nil, List.length_nil, Nat.add_zero]
    exact Triple.conseq (Triple.pure _ _) (fun _ _ _ h => h) (fun _ _ _ _ h => h)
  | a :: l, j, hlen => by
    simp only [List.forIn_cons]
    refine Triple.bind (Q := fun r n regs m => r = .yield PUnit.unit ∧
      n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧ I (j + 1) m) ?_ ?_
    · unfold callBody
      refine Triple.bind (Q := fun r n regs m => ∃ i, r = "v" ++ toString i ∧ n₀ ≤ i ∧ n = i + 1 ∧
          AgreeBelow n₀ regs₀ regs ∧ I j m)
        (Triple.conseq (Triple.fresh _)
          (fun n r m h => ⟨n, rfl, h.1, rfl, h.2.1, h.2.2⟩) (fun _ _ _ _ h => h))
        fun r => ?_
      refine Triple.bind (Q := fun _ n regs m => n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧ I (j + 1) m)
        ?_ fun _ => Triple.conseq (Triple.pure _ _) (fun n r m h => ⟨rfl, h⟩) (fun _ _ _ _ h => h)
      refine Triple.conseq (Triple.emit _ _) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨i, rfl, hi, rfl, ha, hI⟩
      obtain ⟨hold', rv, hrq⟩ := hold j m (by simp at hlen; omega) hI
      · rw [execOp_call1 (by rw [ha p hold']; exact hrq)]
        refine (hstep j m rv hrq (by simp at hlen; omega) hI).bind fun r hr => ?_
        obtain ⟨m', rs⟩ := r
        obtain ⟨⟨v, hv⟩, hI'⟩ := hr
        simp only at hv
        subst hv
        exact OkOrFail.ok ⟨by omega, ha.trans (AgreeBelow.set digitFree_v hi _), hI'⟩
    · rintro (b | b)
      · exact Triple.conseq (Triple.pure _ _) (fun n r m h => absurd h.1 (by simp))
          (fun _ _ _ _ h => h)
      · refine Triple.conseq (Triple.callLoopI f p n₀ regs₀ I K hold hstep l (j + 1)
          (by simp at hlen; omega)) (fun n r m h => h.2) (fun _ _ _ _ h => ?_)
        simp only [List.length_cons]
        rw [show j + (l.length + 1) = j + 1 + l.length by omega]
        exact h

/-- The generator's argument list of variables at the representations `ps`: their registers, no
    code. -/
theorem argsVar_spec {env : Compiler.Env} {n₀ : Nat} {regs₀ : Regs} {m₁ : MemoryState} :
    ∀ (xs : List FVarId) (ps : List RTy),
      ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps →
      Triple ctx T call
        (((xs.map Arg.fvar).zip ps).mapM fun x => do return (← argAs env x.1 x.2, x.2.mty))
        (fun n r m => n = n₀ ∧ r = regs₀ ∧ m = m₁)
        (fun names n r m => n = n₀ ∧ r = regs₀ ∧ m = m₁ ∧
          ListRel (fun (z : FVarId × RTy) (a : MArg) => env.vars[z.1]? = some (a.1, z.2))
            (xs.zip ps) names)
  | [], [], .nil => by
    simp only [List.map_nil, List.zip_nil_left, List.mapM_nil]
    exact Triple.conseq (Triple.pure [] _) (fun n r m h => ⟨h.1, h.2.1, h.2.2, .nil⟩)
      (fun _ _ _ _ h => h)
  | x :: xs, t :: ps, .cons hx hxs => by
    obtain ⟨q, hq⟩ := hx
    have ih := argsVar_spec (env := env) (n₀ := n₀) (regs₀ := regs₀) (m₁ := m₁) xs ps hxs
    have hty : ArgTy env (.fvar x) t :=
      ⟨fun x' hx' s t' hs => by cases hx'; rw [hq] at hs; cases hs; rfl, fun h => absurd rfl (h x)⟩
    simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons]
    refine Triple.conseq (Triple.bind (Triple.bind (argAs_specT hty _) fun s =>
        Triple.pure (s, t.mty) _) fun b =>
      Triple.bind (Triple.frame (b = (q, t.mty)) ih) fun bs =>
        Triple.conseq (Triple.pure (b :: bs) _) ?_ (fun _ _ _ _ h => h)) ?_ (fun _ _ _ _ h => h)
    · rintro n r m ⟨⟨h1, h2, h3, hqs⟩, rfl⟩
      exact ⟨h1, h2, h3, .cons hq hqs⟩
    · rintro n r m ⟨h1, h2, h3⟩
      refine ⟨fun x' hx' s hs => ?_, fun h => absurd rfl (h x)⟩
      cases hx'
      rw [hq] at hs; cases hs
      exact ⟨⟨h1, h2, h3⟩, rfl⟩

theorem Triple.falsePreG {α : Type} {g : GenM α} {P : Nat → Regs → MemoryState → Prop}
    {Q : α → Nat → Regs → MemoryState → Prop} (h : Triple ctx T call g P Q)
    (Q' : α → Nat → Regs → MemoryState → Prop) : Triple ctx T call g (fun _ _ _ => False) Q' := by
  intro fs ms a fs' ms' hr
  obtain ⟨h1, h2, h3, h4, new, h5, -⟩ := h fs ms a fs' ms' hr
  exact ⟨h1, h2, h3, h4, new, h5, fun _ _ hp => hp.elim⟩
end PureVeir.Proof.RcRet
