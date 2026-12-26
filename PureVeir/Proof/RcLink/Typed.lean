module

public import PureVeir.Proof.LinkMask
public import PureVeir.Proof.ShapesA

/-!
# Typed emitted functions

VeIR's interpreter checks the type of every argument and result of a call; the counted knot
`knotRC` checks nothing. This module closes that gap by a typing check on the emitted function.

* `fnTyB sg fn`: every name of `fn` has one type (`gam fn`), every operation gives its result the
  type of its name, a direct call passes the parameter types that `sg` gives for the callee and
  returns its result type, an indirect call passes one pointer and returns a pointer, a jump
  passes the types of the block's arguments, and `ret` returns `fn.ret`. A computation.
* `TyLe T sg c₁ c₂`: on arguments of the types of `sg`, a result of the oracle `c₁` is a result of
  `c₂` and has the type of `sg`.
* `runFuncCFG_typed`: **a run of a typed function with `c₁` that returns is its run with `c₂`, and
  its result has the type `fn.ret`.**
-/

@[expose] public section

namespace PureVeir.Proof.RcLink

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

/-- The signatures a function is checked against: `ty` gives the types of the parameters and of the
    result of a symbol, `ci` says whether indirect calls are allowed, `cn n` whether also with `n`
    pointers (calls of closures on registers, the direct-application development). -/
structure Sigs where
  ty : ByteArray → Option (List MTy × MTy)
  ci : Bool
  cn : Nat → Bool

/-! ## The check -/

/-- The name an operation defines, with the type of its result. -/
def opDef : MOp → Option (String × MTy)
  | .const r t _ => some (r, t)
  | .binop r _ t _ _ => some (r, t)
  | .icmp r _ _ _ _ => some (r, .i 1)
  | .cast r _ _ d _ => some (r, d)
  | .gep r _ _ => some (r, .ptr)
  | .load r t _ => some (r, t)
  | .store _ _ _ => none
  | .call r t _ _ => some (r, t)
  | .addressof r _ => some (r, .ptr)
  | .gepDyn r _ _ => some (r, .ptr)
  | .alloca r _ => some (r, .ptr)
  | .memcpy _ _ _ => none
  | .callInd r t _ _ => some (r, t)

/-- The types of the names of a function. -/
def gam (fn : MFunc) : List (String × MTy) :=
  fn.blocks.flatMap fun b => b.args ++ b.ops.toList.filterMap opDef

/-- The names of `args` have the types `ts`. -/
def argsTyB (G : String → Option MTy) (args : List MArg) (ts : List MTy) : Bool :=
  decide (args.map (fun a => G a.1) = ts.map some)

/-- The typing of the callee and arguments of an operation. -/
def opCallB (sg : Sigs) (G : String → Option MTy) : MOp → Bool
  | .call _ t f args =>
    match sg.ty (sym f) with
    | some (ps, rt) => decide (rt = t) && argsTyB G args ps
    | none => false
  | .callInd _ t _ args => sg.ci && decide (t = .ptr) && (argsTyB G args [.ptr] ||
      (sg.cn args.length && argsTyB G args (List.replicate args.length .ptr)))
  | _ => true

/-- The typing of an operation. -/
def opTyB (sg : Sigs) (G : String → Option MTy) (o : MOp) : Bool :=
  (match opDef o with
    | some (r, t) => decide (G r = some t)
    | none => true) && opCallB sg G o

/-- The typing of a jump. -/
def jumpTyB (G : String → Option MTy) (bs : List MBlock) (l : String) (args : List MArg) : Bool :=
  match blockOf bs l with
  | some b => argsTyB G args (b.args.map (·.2))
  | none => true

/-- The typing of a terminator. -/
def termTyB (G : String → Option MTy) (bs : List MBlock) (rt : MTy) : MTerm → Bool
  | .ret (v, _) => decide (G v = some rt)
  | .br l args => jumpTyB G bs l args
  | .condBr _ t ta e ea => jumpTyB G bs t ta && jumpTyB G bs e ea
  | .switch _ _ d cs => jumpTyB G bs d [] && cs.all fun c => jumpTyB G bs c.2 []
  | .unreachable => true

/-- The typing of a block. -/
def blockTyB (sg : Sigs) (G : String → Option MTy) (bs : List MBlock) (rt : MTy) (b : MBlock) : Bool :=
  argsTyB G b.args (b.args.map (·.2)) && b.ops.toList.all (opTyB sg G) && termTyB G bs rt b.term

/-- **The typing check of a function.** -/
def fnTyB (sg : Sigs) (fn : MFunc) : Bool :=
  fn.blocks.all (blockTyB sg (fun s => (gam fn).lookup s) fn.blocks fn.ret) &&
  match fn.blocks with
  | b :: _ => decide (b.args.map (·.2) = fn.params)
  | [] => true

/-! ## Values of a type -/

/-- The values `vs` have the types `ts`. -/
def ConfL (T : MTy → TypeAttr) : List MTy → List RuntimeValue → Prop
  | [], [] => True
  | t :: ts, v :: vs => v.Conforms (T t) ∧ ConfL T ts vs
  | _, _ => False

/-- The registers have the types of their names. -/
def RegsTy (T : MTy → TypeAttr) (G : String → Option MTy) (regs : Regs) : Prop :=
  ∀ x v t, regs x = some v → G x = some t → v.Conforms (T t)

/-- The types of the target: `T .ptr` is a pointer type, `T (.i w)` an integer type of width `w`. -/
structure TOK (T : MTy → TypeAttr) : Prop where
  ptr : IsPtrTy (T .ptr)
  int : ∀ w, IsIntTy (T (.i w)) w

/-- On typed arguments the results of `c₁` are typed results of `c₂`. -/
structure TyLe (T : MTy → TypeAttr) (sg : Sigs) (c₁ c₂ : CallOracle) : Prop where
  dir : ∀ s ps rt a m r, sg.ty s = some (ps, rt) → ConfL T ps a.toList → c₁ s a m = .ok r →
    c₂ s a m = .ok r ∧ RsConform T rt r.2
  ind : sg.ci = true → ∀ s v m r, v.Conforms (T .ptr) → c₁ s #[v] m = .ok r →
    c₂ s #[v] m = .ok r ∧ RsConform T .ptr r.2
  ind3 : sg.ci = true → ∀ s (a : Array RuntimeValue) m r, sg.cn a.size = true →
    ConfL T (List.replicate a.size .ptr) a.toList → c₁ s a m = .ok r → c₂ s a m = .ok r ∧ RsConform T .ptr r.2

variable {T : MTy → TypeAttr} {G : String → Option MTy} {sg : Sigs} {c₁ c₂ : CallOracle}

theorem RegsTy.set {regs : Regs} (h : RegsTy T G regs) {r : String} {v : RuntimeValue} {t : MTy}
    (hr : G r = some t) (hv : v.Conforms (T t)) : RegsTy T G (regs.set r v) := by
  intro x w u hx hu
  by_cases hxr : x = r
  · subst hxr
    rw [Regs.set_same] at hx; cases hx
    rw [hr] at hu; cases hu; exact hv
  · rw [Regs.set_other _ _ hxr] at hx; exact h x w u hx hu

theorem ConfL.length : ∀ {ts : List MTy} {vs : List RuntimeValue}, ConfL T ts vs → vs.length = ts.length
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, h => congrArg (· + 1) (ConfL.length h.2)

theorem args_conf {regs : Regs} (h : RegsTy T G regs) : ∀ {args : List MArg} {ts : List MTy}
    {vs : List RuntimeValue}, args.map (fun a => G a.1) = ts.map some →
    args.mapM (fun a => regs a.1) = some vs → ConfL T ts vs
  | [], [], vs, _, hv => by simp at hv; subst hv; trivial
  | [], _ :: _, _, ht, _ => by simp at ht
  | _ :: _, [], _, ht, _ => by simp at ht
  | a :: as, t :: ts, vs, ht, hv => by
    simp only [List.map_cons, List.cons.injEq] at ht
    rw [List.mapM_cons] at hv
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
    obtain ⟨v, h1, vs', h2, rfl⟩ := hv
    exact ⟨h _ _ _ h1 ht.1, args_conf h ht.2 h2⟩

theorem bindInto_ty : ∀ {as : List MArg} {vs : List RuntimeValue} {regs regs' : Regs},
    RegsTy T G regs → as.map (fun a => G a.1) = (as.map (·.2)).map some →
    ConfL T (as.map (·.2)) vs → bindInto regs as vs = some regs' → RegsTy T G regs'
  | [], [], regs, regs', h, _, _, hb => by simp only [bindInto, Option.some.injEq] at hb; subst hb; exact h
  | [], _ :: _, _, _, _, _, _, hb => by simp [bindInto] at hb
  | _ :: _, [], _, _, _, _, _, hb => by simp [bindInto] at hb
  | (s, t) :: as, v :: vs, regs, regs', h, hg, hc, hb => by
    simp only [List.map_cons, List.cons.injEq] at hg
    simp only [bindInto, Option.map_eq_some_iff] at hb
    obtain ⟨r1, h1, rfl⟩ := hb
    exact (bindInto_ty h hg.2 hc.2 h1).set hg.1 hc.1

/-- The value of a cast has the target type. -/
theorem castSem_conf (hT : TOK T) {m : MemoryState} {op : String} {src dst : MTy}
    {v z : RuntimeValue} (h : castSem m op src dst v = some z) : z.Conforms (T dst) := by
  unfold castSem at h
  split at h
  · split at h
    · cases h; exact conforms_int (hT.int _) _
    · cases h
  · split at h
    · cases h; exact conforms_int (hT.int _) _
    · cases h
  · split at h
    · cases h; exact conforms_addr hT.ptr _
    · cases h
  · cases h; exact conforms_int (hT.int _) _
  · cases h

theorem load_conf (hT : TOK T) {m : MemoryState} {p : Pointer} {t : MTy} {v : RuntimeValue}
    (h : m.llvmLoad p (T t) = .ok v) : v.Conforms (T t) := by
  cases t with
  | ptr => obtain ⟨pa, hp⟩ := hT.ptr; exact llvmLoad_conforms_ptr hp h
  | i w => obtain ⟨sg, hp⟩ := hT.int w; exact llvmLoad_conforms_int hp h

/-! ## Preservation -/

theorem execOp_typed (hT : TOK T) (hc : TyLe T sg c₁ c₂) {o : MOp} (ho : opTyB sg G o = true)
    {regs : Regs} {m : MemoryState} {r : Regs × MemoryState} (hr : RegsTy T G regs)
    (h : execOp T c₁ o (regs, m) = .ok r) : execOp T c₂ o (regs, m) = .ok r ∧ RegsTy T G r.1 := by
  simp only [opTyB, Bool.and_eq_true] at ho
  obtain ⟨hd, ho⟩ := ho
  cases o with
  | const x t v =>
    simp only [opDef, decide_eq_true_eq] at hd
    cases t with
    | i w =>
      refine ⟨h, ?_⟩
      simp only [execOp, Interp.ok.injEq] at h; subst h
      exact hr.set hd (conforms_int (hT.int _) _)
    | ptr => simp [execOp] at h
  | binop x op t a b =>
    simp only [opDef, decide_eq_true_eq] at hd
    cases t with
    | i w =>
      refine ⟨h, ?_⟩
      simp only [execOp] at h
      split at h
      · split at h
        · cases h; exact hr.set hd (conforms_int (hT.int _) _)
        · exact absurd h binopFail_ne_ok
      · cases h
    | ptr => simp [execOp] at h
  | icmp x p t a b =>
    simp only [opDef, decide_eq_true_eq] at hd
    cases t with
    | i w =>
      refine ⟨h, ?_⟩
      simp only [execOp] at h
      split at h
      · cases h; exact hr.set hd (conforms_int (hT.int _) _)
      · cases h
    | ptr => simp [execOp] at h
  | cast x op s d a =>
    simp only [opDef, decide_eq_true_eq] at hd
    refine ⟨h, ?_⟩
    simp only [execOp] at h
    split at h
    · split at h
      · rename_i z hz; cases h; exact hr.set hd (castSem_conf hT hz)
      · cases h
    · cases h
  | gep x b off =>
    simp only [opDef, decide_eq_true_eq] at hd
    refine ⟨h, ?_⟩
    simp only [execOp] at h
    split at h
    · cases h; exact hr.set hd (conforms_addr hT.ptr _)
    · cases h
  | load x t p =>
    simp only [opDef, decide_eq_true_eq] at hd
    refine ⟨h, ?_⟩
    simp only [execOp] at h
    split at h
    · obtain ⟨v, h1, h2⟩ := Interp.bind_eq_ok h
      cases h2; exact hr.set hd (load_conf hT h1)
    · cases h
    · cases h
  | store v t p =>
    refine ⟨h, ?_⟩
    simp only [execOp] at h
    split at h
    · obtain ⟨m', h1, h2⟩ := Interp.bind_eq_ok h
      cases h2; exact hr
    · cases h
    · cases h
  | call x t f args =>
    simp only [opDef, decide_eq_true_eq] at hd
    simp only [execOp] at h ⊢
    split at h
    · rename_i vs hvs
      obtain ⟨⟨m', rs⟩, h1, h2⟩ := Interp.bind_eq_ok h
      simp only [opCallB] at ho
      split at ho
      · rename_i ps rt hs
        simp only [Bool.and_eq_true, decide_eq_true_eq, argsTyB] at ho
        obtain ⟨rfl, ha⟩ := ho
        obtain ⟨h3, h4⟩ := hc.dir _ _ _ _ _ _ hs (by simpa using args_conf hr ha hvs) h1
        simp only [h3, Interp.bind_ok]
        refine ⟨h2, ?_⟩
        simp only at h2
        split at h2
        · rename_i rv hrv
          cases h2; exact hr.set hd (h4 rv (by simp only [hrv]; simp))
        · cases h2
      · cases ho
    · cases h
  | addressof x s =>
    simp only [opDef, decide_eq_true_eq] at hd
    refine ⟨h, ?_⟩
    simp only [execOp] at h
    split at h
    · cases h; exact hr.set hd (conforms_addr hT.ptr _)
    · cases h
  | gepDyn x b i =>
    simp only [opDef, decide_eq_true_eq] at hd
    refine ⟨h, ?_⟩
    simp only [execOp] at h
    split at h
    · cases h; exact hr.set hd (conforms_addr hT.ptr _)
    · cases h; exact hr.set hd (conforms_addr hT.ptr _)
    · cases h; exact hr.set hd (conforms_addr hT.ptr _)
    · cases h
  | alloca x n =>
    simp only [opDef, decide_eq_true_eq] at hd
    refine ⟨h, ?_⟩
    simp only [execOp] at h
    split at h
    · obtain ⟨⟨m', a⟩, h1, h2⟩ := Interp.bind_eq_ok h
      cases h2; exact hr.set hd (conforms_addr hT.ptr _)
    · split at h
      · obtain ⟨⟨m', a⟩, h1, h2⟩ := Interp.bind_eq_ok h
        cases h2; exact hr.set hd (conforms_addr hT.ptr _)
      · cases h
    · cases h
  | memcpy d s n =>
    refine ⟨h, ?_⟩
    simp only [execOp] at h
    split at h
    · split at h
      · cases h; exact hr
      · obtain ⟨m', h1, h2⟩ := Interp.bind_eq_ok h
        cases h2; exact hr
    · split at h
      · cases h; exact hr
      · split at h
        · obtain ⟨m', h1, h2⟩ := Interp.bind_eq_ok h
          cases h2; exact hr
        · cases h
    · cases h
    · cases h
  | callInd x t fp args =>
    simp only [opDef, decide_eq_true_eq] at hd
    simp only [opCallB, Bool.and_eq_true, decide_eq_true_eq, argsTyB] at ho
    obtain ⟨⟨hci, rfl⟩, ha⟩ := ho
    simp only [execOp] at h ⊢
    split at h
    · rename_i q vs hq hvs
      split at h
      · rename_i s0 hs0
        obtain ⟨⟨m', rs⟩, h1, h2⟩ := Interp.bind_eq_ok h
        have key : c₂ s0 vs.toArray m = .ok (m', rs) ∧ RsConform T .ptr rs := by
          rw [Bool.or_eq_true] at ha
          rcases ha with ha | ha
          · have hcf := args_conf (ts := [.ptr]) hr (of_decide_eq_true ha) hvs
            match vs, hcf with
            | [v], hcf => exact hc.ind hci s0 v m _ hcf.1 h1
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
            obtain ⟨hcn, ha⟩ := ha
            have hcf := args_conf hr ha hvs
            have hlen : vs.toArray.size = args.length := by
              simpa using (ConfL.length hcf)
            exact hc.ind3 hci s0 vs.toArray m _ (by rw [hlen]; exact hcn) (by rw [hlen]; exact hcf) h1
        obtain ⟨h3, h4⟩ := key
        simp only [h3, Interp.bind_ok]
        refine ⟨h2, ?_⟩
        simp only at h2
        split at h2
        · rename_i rv hrv
          cases h2; exact hr.set hd (h4 rv (by simp only [hrv]; simp))
        · cases h2
      · cases h
    all_goals cases h

theorem execOps_typed (hT : TOK T) (hc : TyLe T sg c₁ c₂) :
    ∀ {os : List MOp}, os.all (opTyB sg G) = true → ∀ {s r : Regs × MemoryState}, RegsTy T G s.1 →
      execOps T c₁ os s = .ok r → execOps T c₂ os s = .ok r ∧ RegsTy T G r.1
  | [], _, s, r, hr, h => by
    refine ⟨h, ?_⟩
    simp only [execOps_nil, Interp.ok.injEq] at h; subst h; exact hr
  | o :: os, ho, (regs, m), r, hr, h => by
    simp only [List.all_cons, Bool.and_eq_true] at ho
    rw [execOps_cons] at h ⊢
    obtain ⟨s', h1, h2⟩ := Interp.bind_eq_ok h
    obtain ⟨h3, h4⟩ := execOp_typed hT hc ho.1 hr h1
    rw [h3, Interp.bind_ok]
    exact execOps_typed hT hc ho.2 h4 h2

theorem runFrom_typed (hT : TOK T) (hc : TyLe T sg c₁ c₂) {bs : List MBlock} {rt : MTy}
    (hbs : bs.all (blockTyB sg G bs rt) = true) :
    ∀ (fuel : Nat) (ops : List MOp) (term : MTerm) (regs : Regs) (m : MemoryState)
      (r : RuntimeValue × MemoryState), ops.all (opTyB sg G) = true → termTyB G bs rt term = true →
      RegsTy T G regs → runFrom T c₁ bs fuel ops term regs m = .ok r →
      runFrom T c₂ bs fuel ops term regs m = .ok r ∧ r.1.Conforms (T rt)
  | 0, _, _, _, _, _, _, _, _, h => by simp [runFrom] at h
  | fuel + 1, ops, term, regs, m, r, ho, ht, hr, h => by
    simp only [runFrom] at h ⊢
    obtain ⟨⟨regs', m'⟩, h1, h2⟩ := Interp.bind_eq_ok h
    obtain ⟨h3, hr'⟩ := execOps_typed hT hc ho hr h1
    simp only at hr'
    rw [h3, Interp.bind_ok]
    have hj : ∀ (l : String) (args : List MArg), jumpTyB G bs l args = true →
        (match blockOf bs l, args.mapM (fun a => regs' a.1) with
          | some b, some vs =>
            match bindInto regs' b.args vs with
            | some regs'' => runFrom T c₁ bs fuel b.ops.toList b.term regs'' m'
            | none => .fail none
          | _, _ => .fail none) = .ok r →
        (match blockOf bs l, args.mapM (fun a => regs' a.1) with
          | some b, some vs =>
            match bindInto regs' b.args vs with
            | some regs'' => runFrom T c₂ bs fuel b.ops.toList b.term regs'' m'
            | none => .fail none
          | _, _ => .fail none) = .ok r ∧ r.1.Conforms (T rt) := by
      intro l args hl hj
      split at hj
      · rename_i b vs hb hvs
        split at hj
        · rename_i regs'' hbi
          have hbt := List.all_eq_true.1 hbs b (List.mem_of_find?_eq_some hb)
          simp only [blockTyB, Bool.and_eq_true, argsTyB, decide_eq_true_eq] at hbt
          simp only [jumpTyB, hb, argsTyB, decide_eq_true_eq] at hl
          exact runFrom_typed hT hc hbs fuel _ _ _ _ _ hbt.1.2 hbt.2
            (bindInto_ty hr' hbt.1.1 (args_conf hr' hl hvs) hbi) hj
        · cases hj
      · cases hj
    cases term with
    | ret v =>
      refine ⟨h2, ?_⟩
      simp only [termTyB, decide_eq_true_eq] at ht
      simp only at h2
      split at h2
      · rename_i rv hrv; cases h2; exact hr' _ _ _ hrv ht
      · cases h2
    | br l args => exact hj l args ht h2
    | condBr c t ta e ea =>
      simp only [termTyB, Bool.and_eq_true] at ht
      dsimp only at h2 ⊢
      split at h2
      · rename_i b hb
        split at h2
        · rename_i hb1; rw [ite_eq_left hb1]; exact hj t ta ht.1 h2
        · rename_i hb1; rw [ite_eq_right hb1]; exact hj e ea ht.2 h2
      · cases h2
      · cases h2
    | switch v ty d cases =>
      cases ty with
      | i w =>
        simp only [termTyB, Bool.and_eq_true, List.all_eq_true] at ht
        dsimp only at h2 ⊢
        split at h2
        · rename_i x hx
          refine hj _ _ ?_ h2
          cases hf : cases.find? fun c => BitVec.ofNat w c.1 == x with
          | none => exact ht.1
          | some c => exact ht.2 c (List.mem_of_find?_eq_some hf)
        · cases h2
        · cases h2
      | ptr => cases h2
    | unreachable => cases h2

/-- **A returning run of a typed function with `c₁` is its run with `c₂`, and is typed.** -/
theorem runFuncCFG_typed (hT : TOK T) (hc : TyLe T sg c₁ c₂) {fn : MFunc} (hf : fnTyB sg fn = true)
    {fuel : Nat} {args : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (ha : ConfL T fn.params args.toList) (h : runFuncCFG T c₁ fuel fn args m = .ok r) :
    runFuncCFG T c₂ fuel fn args m = .ok r ∧ RsConform T fn.ret r.2 := by
  simp only [fnTyB, Bool.and_eq_true] at hf
  obtain ⟨hbs, he⟩ := hf
  unfold runFuncCFG at h ⊢
  split at h
  · rename_i b more hb
    simp only [hb, decide_eq_true_eq] at he
    split at h
    · rename_i regs hregs
      obtain ⟨⟨rv, m'⟩, h1, h2⟩ := Interp.bind_eq_ok h
      have hbt := List.all_eq_true.1 hbs b (by rw [hb]; exact List.mem_cons_self)
      simp only [blockTyB, Bool.and_eq_true, argsTyB, decide_eq_true_eq] at hbt
      rw [bindArgs_eq_bindInto] at hregs
      have hr0 : RegsTy T (fun s => (gam fn).lookup s) (fun _ => none) := fun _ _ _ h => by cases h
      obtain ⟨h3, h4⟩ := runFrom_typed hT hc hbs _ _ _ _ _ _ hbt.1.2 hbt.2
        (bindInto_ty hr0 hbt.1.1 (by rw [he]; exact ha) hregs) h1
      rw [h3, Interp.bind_ok]
      refine ⟨h2, ?_⟩
      cases h2
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; exact h4
    · cases h
  · cases h

/-- The arguments of a returning run: as many as the parameters. -/
theorem runFuncCFG_size {fn : MFunc} (hf : fnTyB sg fn = true) {c : CallOracle}
    {fuel : Nat} {args : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : runFuncCFG T c fuel fn args m = .ok r) : args.size = fn.params.length := by
  simp only [fnTyB, Bool.and_eq_true] at hf
  unfold runFuncCFG at h
  split at h
  · rename_i b more hb
    have he := hf.2
    simp only [hb, decide_eq_true_eq] at he
    split at h
    · rename_i regs hregs
      rw [bindArgs_eq_bindInto] at hregs
      have := bindInto_length_eq hregs
      rw [← he]; simp only [List.length_map]; simpa using this.symm
    · cases h
  · cases h

/-- Typed arguments fit in VeIR's sense. -/
theorem ConfL.at {T : MTy → TypeAttr} : ∀ {ts : List MTy} {vs : List RuntimeValue}, ConfL T ts vs →
    vs.length = ts.length ∧ ∀ j (h1 : j < vs.length) (h2 : j < ts.length), (vs[j]).Conforms (T ts[j])
  | [], [], _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | t :: ts, v :: vs, h => by
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := ConfL.at h2
    refine ⟨by simp [h3], fun j hj1 hj2 => ?_⟩
    cases j with
    | zero => exact h1
    | succ j => exact h4 j (by simpa using hj1) (by simpa using hj2)

theorem ConfL.fit {T : MTy → TypeAttr} {fn : MFunc} {args : Array RuntimeValue}
    (h : ConfL T fn.params args.toList) : ArgsFitM T fn args := by
  obtain ⟨h1, h2⟩ := h.at
  refine ⟨by simpa using h1, fun j hj1 hj2 => ?_⟩
  have := h2 j (by simpa using hj1) hj2
  rwa [Array.getElem_toList] at this

end PureVeir.Proof.RcLink
