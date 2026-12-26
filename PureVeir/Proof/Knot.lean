module

public import PureVeir.Proof.SimLinkCFG
public import PureVeir.Proof.PapMemOK

/-!
# The knot

The per-declaration theorems of the straight-line simulation development/the control-flow simulation development (`compileDecl_cfg_correctT`,
`compileDecl_loop_correctT`) hold for an arbitrary call oracle, under the specifications of the
callees (`CallSpec`, `CallSpecT`) and of `@"pg_apply_1"` (`ApplySpec`) at the fuels below the
fuel of the body. This file ties the knot: for the oracle `knotCall` that runs the emitted
functions themselves (by `runFuncCFG`, at most `k` nested calls deep), every declaration of the
fragment satisfies its specification at every fuel, by strong induction on the fuel.

Two facts the per-declaration theorems need at the memory of a call are not part of `CallSpec`:
`PapMem` (the companion symbols resolve, which `GlobalsOK` of that memory gives), and `SrcOK` of
the callee's body (a property of the λpure run). `knotCall` checks them (classically) before it
runs a function and fails otherwise, so that the knot holds without them; it also checks the
conformance of the arguments (`ArgsFitM`), the premise of the link `FuncLinkCFG`. A run of
`knotCall` that returns a result is a run of VeIR's `interpretSym` (`knotCall_le`, under the link
of each function): only results are transferred, so the checks cost nothing there, and the main
theorem states the result for every terminating run of the model.

`OracleLe c₁ c₂`: every result of `c₁` is a result of `c₂`. The model semantics is monotone in
it (`runFuncCFG_le`): the oracle is only used through `bind`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## Monotonicity in the oracle -/

/-- Every result of `c₁` is a result of `c₂`. -/
def OracleLe (c₁ c₂ : CallOracle) : Prop :=
  ∀ s a m r, c₁ s a m = .ok r → c₂ s a m = .ok r

theorem execOp_le {T : MTy → TypeAttr} {c₁ c₂ : CallOracle} (hle : OracleLe c₁ c₂) :
    ∀ (o : MOp) (s r : Regs × MemoryState), execOp T c₁ o s = .ok r → execOp T c₂ o s = .ok r := by
  intro o s r h
  obtain ⟨regs, m⟩ := s
  cases o with
  | call x t f args =>
    simp only [execOp] at h ⊢
    split at h
    · rename_i vs hvs
      obtain ⟨⟨m', rs⟩, h1, h2⟩ := Interp.bind_eq_ok h
      simp only at h2
      simp only [hle _ _ _ _ h1, Interp.bind_ok]
      exact h2
    · cases h
  | callInd x t fp args =>
    simp only [execOp] at h ⊢
    split at h
    · rename_i q vs _ _
      split at h
      · rename_i s0 hs0
        obtain ⟨⟨m', rs⟩, h1, h2⟩ := Interp.bind_eq_ok h
        simp only at h2
        simp only [hs0, hle _ _ _ _ h1, Interp.bind_ok]
        exact h2
      · cases h
    all_goals cases h
  | const _ ty _ => cases ty <;> exact h
  | binop _ _ ty _ _ => cases ty <;> exact h
  | icmp _ _ ty _ _ => cases ty <;> exact h
  | _ => exact h

theorem execOps_le {T : MTy → TypeAttr} {c₁ c₂ : CallOracle} (hle : OracleLe c₁ c₂) :
    ∀ (os : List MOp) (s r : Regs × MemoryState), execOps T c₁ os s = .ok r →
      execOps T c₂ os s = .ok r
  | [], s, r, h => h
  | o :: os, s, r, h => by
    rw [execOps_cons] at h ⊢
    obtain ⟨s', h1, h2⟩ := Interp.bind_eq_ok h
    rw [execOp_le hle o s s' h1, Interp.bind_ok]
    exact execOps_le hle os s' r h2

theorem runFrom_le {T : MTy → TypeAttr} {c₁ c₂ : CallOracle} (hle : OracleLe c₁ c₂)
    (bs : List MBlock) :
    ∀ (fuel : Nat) (ops : List MOp) (term : MTerm) (regs : Regs) (m : MemoryState)
      (r : RuntimeValue × MemoryState),
      runFrom T c₁ bs fuel ops term regs m = .ok r → runFrom T c₂ bs fuel ops term regs m = .ok r
  | 0, _, _, _, _, _, h => by simp [runFrom] at h
  | fuel + 1, ops, term, regs, m, r, h => by
    simp only [runFrom] at h ⊢
    obtain ⟨⟨regs', m'⟩, h1, h2⟩ := Interp.bind_eq_ok h
    rw [execOps_le hle ops _ _ h1, Interp.bind_ok]
    -- the terminator: the same case split, with `runFrom_le` at the jumps
    have hj : ∀ (l : String) (args : List MArg),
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
          | _, _ => .fail none) = .ok r := by
      intro l args hj
      split at hj
      · rename_i b vs hb hvs
        split at hj
        · rename_i regs'' hbi
          exact runFrom_le hle bs fuel _ _ _ _ _ hj
        · cases hj
      · cases hj
    cases term with
    | ret v => exact h2
    | br l args => exact hj l args h2
    | condBr c t ta e ea =>
      dsimp only at h2 ⊢
      split at h2
      · rename_i b hb
        split at h2
        · rename_i hb1; rw [ite_eq_left hb1]; exact hj t ta h2
        · rename_i hb1; rw [ite_eq_right hb1]; exact hj e ea h2
      · cases h2
      · cases h2
    | switch v ty d cases =>
      cases ty with
      | i w =>
        dsimp only at h2 ⊢
        split at h2
        · rename_i x hx
          exact hj _ _ h2
        · cases h2
        · cases h2
      | ptr => exact h2
    | unreachable => exact h2

theorem runFuncCFG_le {T : MTy → TypeAttr} {c₁ c₂ : CallOracle} (hle : OracleLe c₁ c₂)
    (fuel : Nat) (fn : MFunc) (args : Array RuntimeValue) (m : MemoryState)
    (r : MemoryState × Array RuntimeValue)
    (h : runFuncCFG T c₁ fuel fn args m = .ok r) : runFuncCFG T c₂ fuel fn args m = .ok r := by
  unfold runFuncCFG at h ⊢
  split at h
  · rename_i b more hbs
    split at h
    · rename_i regs hregs
      obtain ⟨⟨rv, m'⟩, h1, h2⟩ := Interp.bind_eq_ok h
      rw [runFrom_le hle _ _ _ _ _ _ _ h1, Interp.bind_ok]
      exact h2
    · cases h
  · cases h


/-! ## The oracle of the knot -/

/-- What the knot checks before it runs the function `fn` at the symbol `s` on `args` in `m`:
    the global objects of `m` are in place (`PapMem` follows), the arguments conform to the
    parameter types (the premise of `FuncLinkCFG`), and `SrcOK` holds for the body of every
    declaration with symbol `s` at every λpure run on values related to `args`. -/
def CallGuard (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (fn : MFunc) (s : ByteArray)
    (args : Array RuntimeValue) (m : MemoryState) : Prop :=
  GlobalsOK m ∧ ArgsFitM T fn args ∧
    ∀ (g : Name) (d : Decl .impure) (body : Code .impure) (ps : List RTy) (rt : RTy) (n : Nat)
      (vs : List IVal) (w : IVal), SigT Pg g d ps rt → sym (mangle (nameStr g)) = s →
      d.value = .code body → RvListT R m ps vs args.toList → callDecl Pg n g vs = .ok w →
      SrcOK R Pg g n (bindParams [] (declParams d) vs) body

open Classical in
/-- The oracle that runs the functions `fns` by `runFuncCFG` (at most `k` nested calls, and
    `k` blocks per run), `pgAlloc` at `@"pg_alloc"`, and fails elsewhere or when `CallGuard`
    does not hold. -/
noncomputable def knotCall (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (fns : List MFunc) :
    Nat → CallOracle
  | 0 => fun s a m => if s = sym "pg_alloc" then pgAlloc a m else .fail none
  | k + 1 => fun s a m =>
    if s = sym "pg_alloc" then pgAlloc a m else
    match fns.find? (fun fn => sym fn.name == s) with
    | some fn =>
      if CallGuard T R Pg fn s a m then runFuncCFG T (knotCall T R Pg fns k) k fn a m
      else .fail none
    | none => .fail none

theorem knotCall_alloc (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (fns : List MFunc)
    (k : Nat) : ∀ a m, knotCall T R Pg fns k (sym "pg_alloc") a m = pgAlloc a m := by
  intro a m; cases k <;> simp [knotCall]

/-- The declaration `d` is in the covered fragment: code, parameters and result with
    representations, and a body typed by `CodeOK` (in loop mode when it has a self tail call). -/
def DeclOK (R : RtCtx) (Pg : IProg) (d : Decl .impure) : Prop :=
  ∃ body tys rt, d.value = .code body ∧ d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys ∧
    rtyOf d.type = .ok rt ∧ ∃ (Γ : Ctx) (Δ : FVarId → Option (List RTy)),
      (∀ j (h1 : j < d.params.size) (h2 : j < tys.length), Γ d.params[j].fvarId = some tys[j]) ∧
      ((hasSelfTail d.name body = true ∧ CodeOK R Pg (some (d.name, tys)) Δ rt Γ body) ∨
       (hasSelfTail d.name body = false ∧ CodeOK R Pg none Δ rt Γ body))

/-- The functions `fns` are the compiled declarations of the fragment: the function a symbol
    finds is the compilation of the declaration of that name, which is in the fragment; no
    declaration takes the symbol of the runtime's allocator, and no function of `fns` is
    `pg_apply_1`. -/
structure KnotLinked (R : RtCtx) (Pg : IProg) (fns : List MFunc) : Prop where
  find : ∀ g d fn, Pg.decl? g = some d →
    fns.find? (fun fn => sym fn.name == sym (mangle (nameStr g))) = some fn →
    d.name = g ∧ DeclOK R Pg d ∧ ∃ ms ms', Compiler.compileDecl Pg ms d false R.bitTag = .ok (fn, ms')
  notAlloc : ∀ g d, Pg.decl? g = some d → mangle (nameStr g) ≠ "pg_alloc"
  notApply : ∀ fn ∈ fns, fn.name ≠ "pg_apply_1"
  /-- The program has no builtins (`knotP`). -/
  noPrim : ∀ g, Pg.decl? g = none → Pg.prim? g = none

theorem find?_some_mem {α : Type} {p : α → Bool} {l : List α} {a : α} (h : l.find? p = some a) :
    a ∈ l ∧ p a = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

theorem knotCall_apply {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    (hna : ∀ fn ∈ fns, fn.name ≠ "pg_apply_1") (k : Nat) (a : Array RuntimeValue)
    (m : MemoryState) : ∃ op, knotCall T R Pg fns k (sym "pg_apply_1") a m = .fail op := by
  have hne : sym "pg_apply_1" ≠ sym "pg_alloc" := fun h => by
    have := sym_inj h; simp at this
  cases k with
  | zero => exact ⟨none, by simp [knotCall, hne]⟩
  | succ k =>
    simp only [knotCall, hne, ite_false]
    split
    · rename_i fn hfn
      obtain ⟨hmem, hp⟩ := find?_some_mem hfn
      simp only [beq_iff_eq] at hp
      exact absurd (sym_inj hp) (hna fn hmem)
    · exact ⟨none, rfl⟩

/-- `CallSpec` (object signature) from `CallSpecT` at the object representations. -/
theorem callSpec_of_T {R : RtCtx} {Pg : IProg} {call : CallOracle} {g : Name} {d : Decl .impure}
    {j : Nat} (hsig : ObjSig Pg g d)
    (h : CallSpecT R Pg call g (d.params.toList.map fun _ => RTy.obj) .obj j) :
    CallSpec R Pg call g j := by
  intro m vs args w hinv hrl hcd
  obtain ⟨hd, ⟨b, hb⟩, -, -⟩ := hsig
  obtain ⟨j', rfl, hl, -⟩ := callDecl_inv' hd hb hcd
  exact CallSpecT.toObj (fun t ht => by simp at ht; exact ht.2.symm) h m vs args w hinv
    (by simp [hl]) hrl hcd

/-- The knot: for the oracle `knotCall`, every declaration with a signature satisfies its
    specification at every fuel and every nesting bound. -/
theorem knot {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    {sg64 : IntegerType.Signedness} (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {sg32 : IntegerType.Signedness} (hT32 : (T (.i 32)).val = .integerType ⟨32, sg32⟩)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16)
    (hL : KnotLinked R Pg fns) :
    ∀ n k g d ps rt, SigT Pg g d ps rt → CallSpecT R Pg (knotCall T R Pg fns k) g ps rt n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k g d ps rt hsig m vs args w hinv hrl hcd
    obtain ⟨hd, ⟨b0, hb0⟩, hps, hrt⟩ := hsig
    have hne : sym (mangle (nameStr g)) ≠ sym "pg_alloc" := fun h => hL.notAlloc g d hd (sym_inj h)
    cases k with
    | zero => exact .inl ⟨none, by simp [knotCall, hne]⟩
    | succ k =>
      simp only [knotCall, hne, ite_false]
      split
      · rename_i fn hfn
        obtain ⟨hname, ⟨body, tys, rt', hbody, htys, hrt', Γ, Δ, hΓp, hcode⟩, ms, ms', hc⟩ :=
          hL.find g d fn hd hfn
        split
        · rename_i hg
          obtain ⟨hgl, -, hsrcok⟩ := hg
          have htp : tys = ps := by rw [hps] at htys; cases htys; rfl
          have hrr : rt' = rt := by rw [hrt] at hrt'; cases hrt'; rfl
          subst htp hrr
          have hsok : ∀ n', callDecl Pg n' g vs = .ok w →
              SrcOK R Pg d.name n' (bindParams [] (declParams d) vs) body := fun n' h => by
            rw [hname]
            exact hsrcok g d body tys rt' n' vs w ⟨hd, ⟨b0, hb0⟩, hps, hrt⟩ rfl hbody (by simpa using hrl) h
          have hpm : PapMem R Pg m := papMem_of_globalsOK hgl
          have hlen : vs.length = d.params.size := by
            obtain ⟨j', hj', hl, -⟩ := callDecl_inv' hd hbody hcd; exact hl
          have hargs : args.length = d.params.size := by rw [← hrl.1]; exact hlen
          have hcall := knotCall_alloc T R Pg fns k
          have hap : ∀ j, j < n → ApplySpec R Pg (knotCall T R Pg fns k) j :=
            fun j _ m' f us v w' c x _ _ _ _ _ _ => .inl (knotCall_apply hL.notApply k _ _)
          have hcsT : ∀ g' d' ps' rt'', FSig Pg g' d' ps' rt'' → ∀ j, j < n →
              CallSpecT R Pg (knotCall T R Pg fns k) g' ps' rt'' j :=
            fun g' d' ps' rt'' hs j hj => hs.elim (fun hs => ih j hj k g' d' ps' rt'' hs)
              (fun hp => callSpecT_noPrim hp.1 (hL.noPrim g' hp.1) ps' rt'' j)
          have hcs : ∀ g' d', ObjSig Pg g' d' → ∀ j, j < n →
              CallSpec R Pg (knotCall T R Pg fns k) g' j :=
            fun g' d' hs j hj => callSpec_of_T hs (ih j hj k g' d' _ _ (SigT.of_obj hs))
          rcases hcode with ⟨hself, hC⟩ | ⟨hself, hC⟩
          · have hd' : Pg.decl? d.name = some d := by rw [hname]; exact hd
            have hsrc : callDecl Pg n d.name vs = .ok w := by rw [hname]; exact hcd
            exact compileDecl_loop_correctT hT hcall hT8 hT64 hT16 hT32 hbody hC hΓp hself hd' htys
              hrt' hc hlen hargs (fun j h1 h2 h3 => hrl.2.2 j h1 h2 h3) hinv hsrc (hsok _ hcd)
              hcs hcsT hap hRar hRclo har16 hpm k
          · obtain ⟨n', hn', -, hsrc⟩ := callDecl_inv' hd hbody hcd
            have hsok' := SrcOK.anti _ _ _ n' (hsok _ hcd) (by omega)
            exact compileDecl_cfg_correctT hT hcall hT8 hT64 hT16 hT32 hbody hC hΓp hself htys
              hrt' hc hlen hargs (fun j h1 h2 h3 => hrl.2.2 j h1 h2 h3) hinv hsrc hsok'
              (fun g' d' hs j hj => hcs g' d' hs j (by omega))
              (fun g' d' ps' rt'' hs j hj => hcsT g' d' ps' rt'' hs j (by omega))
              (fun j hj => hap j (by omega)) hRar hRclo har16 hpm k
        · exact .inl ⟨none, rfl⟩
      · exact .inl ⟨none, rfl⟩


/-! ## From the model to VeIR's interpreter -/

/-- A result of `knotCall` is a result of VeIR's `interpretSym`, given the link of each
    function of `fns` and the external `pg_alloc`. Only terminating runs are transferred
    (`FuncLinkCFG`), and the induction is on the nesting bound `k`. -/
theorem knotCall_le {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    (hcall : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hlink : ∀ fn ∈ fns, FuncLinkCFG M T fn) :
    ∀ k, OracleLe (knotCall T R Pg fns k) (interpretSym M) := by
  intro k
  induction k with
  | zero =>
    intro s a m r h
    simp only [knotCall] at h
    split at h
    · rename_i hs; subst hs; rw [hcall]; exact h
    · cases h
  | succ k ih =>
    intro s a m r h
    simp only [knotCall] at h
    split at h
    · rename_i hs; subst hs; rw [hcall]; exact h
    · split at h
      · rename_i fn hfn
        obtain ⟨hmem, hp⟩ := find?_some_mem hfn
        simp only [beq_iff_eq] at hp
        split at h
        · rename_i hg
          subst hp
          exact hlink fn hmem a m k r hg.2.1 (runFuncCFG_le ih k fn a m r h)
        · cases h
      · cases h

end PureVeir.Proof
