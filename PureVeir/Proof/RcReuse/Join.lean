module

public import PureVeir.Proof.RcReuse.RulesA
public import PureVeir.Proof.RcReuse.RulesC
public import PureVeir.Proof.RcReuse.Prim
public import PureVeir.Proof.RcReuse.SVal
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The counted fragment and its simulation without leaks, with borrowed variables

The text of the borrow-check fragment, with two more indices: `W`, the token variables with the number of
fields of their cells, and `Z`, the projections made just before a masked reset. New constructors:
`oprojZ`, `reset`, `reuse`, `decTok`, `permW`, `dropZ`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} [LiveB] [CntBound]

variable {Φ : List MBlock → Prop}

/-! ## The fragment with join points -/

/-- What the memory invariant needs of the values: they are in the fragments, and the borrowed variables in
    scope are objects. -/
def SOK (Y : List FVarId) (env : Compiler.Env) (ρ : IEnv) : Prop :=
  (∀ z v, ρ.find? z = some v → IVal.FirstClass v → SVal v) ∧
    ∀ y ∈ Y, ∀ s t, env.vars[y]? = some (s, t) → t = .obj

/-- **The fragment with join points**: the rules of `RCFragL`, with the join points `Js` of the
    enclosing code; `jmp j xs` to a join point of `Js` with the owned references those of the
    arguments and of the owned free variables of the body; `jp j xs := b; k` with `k` derived
    under the join point (for every label) and `b` for every argument list with the precondition. -/
inductive RCFragJ (R : RtCtx) (Pg : IProg) (call : CallOracle) (Y : List FVarId) :
    List JpR → Compiler.Env → IEnv → List FVarId → List FVarId → List (FVarId × Nat) →
      List (FVarId × FVarId × Nat) → Nat → Code .impure → Prop
  | ret (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (V : List FVarId) (B : Nat) (x : FVarId) (q : String)
      (w : IVal) : env.vars[x]? = some (q, .obj) → ρ.find? x = some w → IVal.FirstClass w →
      RCFragJ R Pg call Y Js env ρ [x] V [] [] B (.return x)
  | inc (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat)) (O V : List FVarId) (B : Nat) (x : FVarId) (N : Nat)
      (cc pp : Bool) (k : Code .impure) (h : Purity.impure = .impure) (q : String) :
      env.vars[x]? = some (q, .obj) → (x ∈ O ∨ x ∈ V) → N ≤ B → (!cc && pp) = false →
      RCFragJ R Pg call Y Js env ρ (List.replicate N x ++ O) V W [] (B - N) k →
      RCFragJ R Pg call Y Js env ρ O V W [] B (.inc x N cc pp k h)
  | dec (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat)) (O' V V' : List FVarId) (B : Nat) (x : FVarId) (N : Nat)
      (cc pp : Bool) (o : Option Nat) (k : Code .impure) (h : Purity.impure = .impure) (q : String) :
      env.vars[x]? = some (q, .obj) → (∀ y ∈ V', y ∈ O') → RCFragJ R Pg call Y Js env ρ O' V' W [] (B + N) k →
      RCFragJ R Pg call Y Js env ρ (List.replicate N x ++ O') V W [] B (.dec x N cc pp o k h)
  | oproj (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat)) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (i : Nat) (x : FVarId) (q : String) (ci : CtorInfo) (objs : List IVal)
      (sc : List (Nat × Nat)) (w : IVal) :
      d.value = .oproj i x → rtyOf d.type = .ok .obj → env.vars[x]? = some (q, .obj) →
      ρ.find? x = some (.ctor ci objs sc) → ci.cidx < 245 → objs[i]? = some w → IVal.FirstClass w →
      (x ∈ O ∨ x ∈ V) → d.fvarId ∉ O → d.fvarId ∉ V → (d.fvarId ∈ Y → x ∈ Y) → d.fvarId ∉ W.map Prod.fst →
      (∀ r, RCFragJ R Pg call Y Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, w) :: ρ) O (d.fvarId :: V) W [] B k) →
      RCFragJ R Pg call Y Js env ρ O V W [] B (.let d k)
  /-- `cases` with a derivation of the taken alternative only; the generator's output for the
      other alternatives has the structure of every code (`genCode_struct`). -/
  | casesT (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat)) (O V : List FVarId) (B : Nat)
      (cs : Cases .impure) (q : String) (ci : CtorInfo) (os : List IVal) (sc : List (Nat × Nat))
      (code₀ : Code .impure) :
      env.vars[cs.discr]? = some (q, .obj) → ρ.find? cs.discr = some (.ctor ci os sc) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      altForTag cs.alts.toList ci.cidx = some code₀ → (cs.discr ∈ O ∨ cs.discr ∈ V) →
      RCFragJ R Pg call Y Js env ρ O V W [] B code₀ →
      RCFragJ R Pg call Y Js env ρ O V W [] B (.cases cs)
  | perm (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat))
      (Z : List (FVarId × FVarId × Nat)) (O O' V : List FVarId) (B : Nat) (c : Code .impure) :
      O.Perm O' → RCFragJ R Pg call Y Js env ρ O' V W Z B c → RCFragJ R Pg call Y Js env ρ O V W Z B c
  | ctor (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat)) (xs O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (ci : CtorInfo) (args : Array (Arg .impure)) (vs : List IVal) :
      d.value = .ctor ci args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) → xs.length = ci.size → ci.cidx < 245 →
      ci.size < 256 → 0 < ci.size → ci.usize = 0 → ci.ssize = 0 → d.fvarId ∉ O → d.fvarId ∉ V → d.fvarId ∉ Y → d.fvarId ∉ W.map Prod.fst →
      1 ≤ B →
      (∀ r, RCFragJ R Pg call Y Js (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ)
        (d.fvarId :: O) V W [] (B - 1) k) →
      RCFragJ R Pg call Y Js env ρ (xs ++ O) V W [] B (.let d (RC.mkInit d.fvarId
        (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)) k))
  | pap (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat)) (xs O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (f : Name) (fd : Decl .impure) (ps : List RTy) (rt : RTy)
      (args : Array (Arg .impure)) (vs : List IVal) :
      d.value = .pap f args → rtyOf d.type = .ok .obj → SigT Pg f fd ps rt →
      R.cloSym f = sym (mangle (nameStr f) ++ "._clo") → R.arity f = ps.length → R.arity f < 2 ^ 16 →
      args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) → xs.length < ps.length → d.fvarId ∉ O →
      d.fvarId ∉ V → d.fvarId ∉ Y → d.fvarId ∉ W.map Prod.fst → 1 ≤ B →
      (∀ r, RCFragJ R Pg call Y Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .pap f vs) :: ρ) (d.fvarId :: O) V W [] (B - 1) k) →
      RCFragJ R Pg call Y Js env ρ (xs ++ O) V W [] B (.let d (RC.mkInit d.fvarId
        (RC.initWord cloTag 0 (cloObjOff args.size)) k))
  /-- A borrowed variable is made accessible: its address is held by the caller. -/
  | access (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat)) (O V : List FVarId) (B : Nat)
      (c : Code .impure) (y : FVarId) (q : String) (v : IVal) :
      y ∈ Y → env.vars[y]? = some (q, .obj) → ρ.find? y = some v → IVal.FirstClass v →
      RCFragJ R Pg call Y Js env ρ O (y :: V) W [] B c → RCFragJ R Pg call Y Js env ρ O V W [] B c
  /-- A call with the flags `fl` of the callee: the references of the arguments with flag `true`
      move; each other argument stays owned by the caller, or is a borrowed variable. The
      continuation is derived for the call's results only. -/
  | callB (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat)) (xs O V V' : List FVarId) (B : Nat) (Bf : List IVal → Nat)
      (Pre : List IVal → Prop) (Bk : Nat)
      (d : LetDecl .impure) (k : Code .impure) (f : Name) (args : Array (Arg .impure))
      (vs : List IVal) (fd : Decl .impure) (ps : List RTy) (fl : List Bool) :
      d.value = .fap f args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) →
      SigT Pg f fd ps .obj → (∀ t ∈ ps, t = .obj) → xs.length = ps.length → fl.length = ps.length →
      (∀ x ∈ selF fl xs, x ∈ O ∨ x ∈ Y) →
      SOK Y env ρ → CallSpecCB R Pg call f fl Bf Pre → Pre vs → (∀ y ∈ V', y ∈ O) → d.fvarId ∉ O → d.fvarId ∉ V' → d.fvarId ∉ Y → d.fvarId ∉ W.map Prod.fst →
      Bf vs + Bk ≤ B →
      (∀ r w, IVal.FirstClass w → (∃ n, callDecl Pg n f vs = .ok w) → RCFragJ R Pg call Y Js
        { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' W [] Bk k) →
      RCFragJ R Pg call Y Js env ρ (selT fl xs ++ O) V W [] B (.let d k)
  /-- `app` with the continuation derived for the application's results only. -/
  | appR (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat)) (O V V' : List FVarId) (B : Nat)
      (Bf : IVal → IVal → Nat) (Pre : IVal → IVal → Prop) (Bk : Nat) (d : LetDecl .impure)
      (k : Code .impure) (h x : FVarId) (vh vx : IVal) :
      d.value = .fvar h #[.fvar x] → rtyOf d.type = .ok .obj →
      (∃ q, env.vars[h]? = some (q, .obj)) → (∃ q, env.vars[x]? = some (q, .obj)) →
      ρ.find? h = some vh → IVal.FirstClass vh → ρ.find? x = some vx → IVal.FirstClass vx →
      ApplySpecC R Pg call Bf Pre → Pre vh vx →
      SOK Y env ρ → (∀ y ∈ V', y ∈ O) → d.fvarId ∉ O → d.fvarId ∉ V' → d.fvarId ∉ Y → d.fvarId ∉ W.map Prod.fst →
      Bf vh vx + Bk ≤ B →
      (∀ r w, IVal.FirstClass w → (∃ n, applyVal Pg n vh [vx] = .ok w) → RCFragJ R Pg call Y Js
        { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' W [] Bk k) →
      RCFragJ R Pg call Y Js env ρ (h :: x :: O) V W [] B (.let d k)
  | lit (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat)) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (n : Nat) :
      d.value = .lit (.nat n) → n < 2 ^ 63 → rtyOf d.type = .ok .obj → d.fvarId ∉ O → d.fvarId ∉ V → d.fvarId ∉ Y → d.fvarId ∉ W.map Prod.fst →
      1 ≤ B →
      (∀ r, RCFragJ R Pg call Y Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .num n) :: ρ) (d.fvarId :: O) V W [] (B - 1) k) →
      RCFragJ R Pg call Y Js env ρ O V W [] B (.let d k)
  | erased (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat)) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) :
      d.value = .erased → rtyOf d.type = .ok .obj → d.fvarId ∉ O → d.fvarId ∉ V → d.fvarId ∉ Y → d.fvarId ∉ W.map Prod.fst → 1 ≤ B →
      (∀ r, RCFragJ R Pg call Y Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .erased) :: ρ) (d.fvarId :: O) V W [] (B - 1) k) →
      RCFragJ R Pg call Y Js env ρ O V W [] B (.let d k)
  | ctor0 (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat)) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (ci : CtorInfo) (args : Array (Arg .impure)) :
      d.value = .ctor ci args → rtyOf d.type = .ok .obj → args.size = ci.size →
      (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = true → ci.cidx < 2 ^ 63 →
      d.fvarId ∉ O → d.fvarId ∉ V → d.fvarId ∉ Y → d.fvarId ∉ W.map Prod.fst → 1 ≤ B →
      (∀ r, RCFragJ R Pg call Y Js (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci [] []) :: ρ)
        (d.fvarId :: O) V W [] (B - 1) k) →
      RCFragJ R Pg call Y Js env ρ O V W [] B (.let d k)
  | slit (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat)) (O V : List FVarId) (B : Nat)
      (d : LetDecl .impure) (k : Code .impure) (l : LitValue) (n w : Nat) :
      d.value = .lit l → litUInt l = some (n, w) → rtyOf d.type = .ok (.u w) → d.fvarId ∉ O →
      d.fvarId ∉ V → d.fvarId ∉ Y → d.fvarId ∉ W.map Prod.fst →
      (∀ r, RCFragJ R Pg call Y Js { env with vars := env.vars.insert d.fvarId (r, .u w) }
        ((d.fvarId, .num n) :: ρ) O V W [] B k) →
      RCFragJ R Pg call Y Js env ρ O V W [] B (.let d k)
  /-- `scases` with a derivation of the taken alternative only (`RCFragJ.casesT`). -/
  | scasesT (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat)) (O V : List FVarId) (B : Nat)
      (cs : Cases .impure) (q : String) (w kv : Nat) (code₀ : Code .impure) :
      env.vars[cs.discr]? = some (q, .u w) → ρ.find? cs.discr = some (.num kv) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w) →
      altForTag cs.alts.toList kv = some code₀ →
      RCFragJ R Pg call Y Js env ρ O V W [] B code₀ →
      RCFragJ R Pg call Y Js env ρ O V W [] B (.cases cs)
  /-- `cases` on a boxed number, with a derivation of the taken alternative only. -/
  | casesN (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat)) (O V : List FVarId) (B : Nat)
      (cs : Cases .impure) (q : String) (kv : Nat) (code₀ : Code .impure) :
      env.vars[cs.discr]? = some (q, .obj) → ρ.find? cs.discr = some (.num kv) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      altForTag cs.alts.toList kv = some code₀ → (cs.discr ∈ O ∨ cs.discr ∈ V) →
      RCFragJ R Pg call Y Js env ρ O V W [] B code₀ →
      RCFragJ R Pg call Y Js env ρ O V W [] B (.cases cs)
  /-- A builtin call with an object result: the arguments are read, the result is a
      box owned by `y`. -/
  | primO (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat)) (O V : List FVarId) (B : Nat)
      (d : LetDecl .impure) (k : Code .impure) (f : Name) (args : Array (Arg .impure))
      (xs : List FVarId) (vs : List IVal) (ps : List RTy) (w : IVal) :
      d.value = .fap f args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, x ∈ O ∨ x ∈ V ∨ x ∈ Y ∨ ∃ q t, env.vars[x]? = some (q, t) ∧ t ≠ .obj) →
      PrimSig Pg f ps .obj → PrimSpecC R Pg call f ps .obj → (∃ n, callDecl Pg n f vs = .ok w) →
      d.fvarId ∉ O → d.fvarId ∉ V → d.fvarId ∉ Y → d.fvarId ∉ W.map Prod.fst → 1 ≤ B →
      (∀ r, RCFragJ R Pg call Y Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, w) :: ρ) (d.fvarId :: O) V W [] (B - 1) k) →
      RCFragJ R Pg call Y Js env ρ O V W [] B (.let d k)
  /-- A builtin call with a scalar result. -/
  | primS (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat)) (O V : List FVarId) (B : Nat)
      (d : LetDecl .impure) (k : Code .impure) (f : Name) (args : Array (Arg .impure))
      (xs : List FVarId) (vs : List IVal) (ps : List RTy) (wd : Nat) (w : IVal) :
      d.value = .fap f args → rtyOf d.type = .ok (.u wd) → args.toList = xs.map Arg.fvar →
      ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, x ∈ O ∨ x ∈ V ∨ x ∈ Y ∨ ∃ q t, env.vars[x]? = some (q, t) ∧ t ≠ .obj) →
      PrimSig Pg f ps (.u wd) → PrimSpecC R Pg call f ps (.u wd) → (∃ n, callDecl Pg n f vs = .ok w) →
      d.fvarId ∉ O → d.fvarId ∉ V → d.fvarId ∉ Y → d.fvarId ∉ W.map Prod.fst →
      (∀ r, RCFragJ R Pg call Y Js { env with vars := env.vars.insert d.fvarId (r, .u wd) }
        ((d.fvarId, w) :: ρ) O V W [] B k) →
      RCFragJ R Pg call Y Js env ρ O V W [] B (.let d k)
  | jmp (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (V : List FVarId) (B : Nat) (s : JpR)
      (j : FVarId) (args : Array (Arg .impure)) (xs : List FVarId) (vs : List IVal) (ps : List RTy) :
      s ∈ Js → env.jps[j]? = some (s.l, ps) → (∀ t ∈ ps, t = .obj) → xs.length = ps.length →
      args.toList = xs.map Arg.fvar → (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      ρ.find? j = some (.jp s.ρ' s.xs s.body) → s.xs.length = vs.length → s.Pre vs → s.Bj vs ≤ B →
      (∀ (z : FVarId) (q : String) (t : RTy), s.envD.vars[z]? = some (q, t) → env.vars[z]? = some (q, t)) →
      (∀ z ∈ s.own, ∃ q, s.envD.vars[z]? = some (q, .obj)) →
      (∀ w ∈ s.ownW, ∃ q, s.envD.vars[w.1]? = some (q, .obj)) →
      (∀ x v, s.ρ'.find? x = some v → IVal.FirstClass v →
        ρ.find? x = some v ∧ ∃ e, s.envD.vars[x]? = some e) →
      RCFragJ R Pg call Y Js env ρ (xs ++ s.own) V s.ownW [] B (.jmp j args)
  | jp (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat)) (O V : List FVarId) (B : Nat)
      (d : FunDecl .impure) (k : Code .impure) (ps : List RTy) (own : List FVarId) (Wj : List (FVarId × Nat))
      (Bj : List IVal → Nat) (Pre : List IVal → Prop) :
      d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps → (∀ t ∈ ps, t = .obj) →
      (jpParams d).Nodup → (∀ z ∈ own, z ∉ jpParams d) → (∀ w ∈ Wj, w.1 ∉ jpParams d) →
      (∀ y ∈ Y, y ∉ jpParams d) →
      (∀ l : String, RCFragJ R Pg call Y ((⟨⟨d.fvarId, l, env, ρ, jpParams d, d.value, own, Bj, Pre⟩, Wj⟩ : JpR) :: Js)
        { env with jps := env.jps.insert d.fvarId (l, ps) }
        ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) O V W [] B k) →
      (∀ (names : List String) (vs : List IVal), names.length = d.params.size → Pre vs →
        RCFragJ R Pg call Y Js { env with vars := foldVars (d.params.toList.zip (names.zip ps)) env.vars }
          (bindParams ρ (jpParams d) vs) (jpParams d ++ own) [] Wj [] (Bj vs) d.value) →
      RCFragJ R Pg call Y Js env ρ O V W [] B (.jp d k)

  /-- The order of the token variables does not matter. -/
  | permW (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W W' : List (FVarId × Nat)) (O V : List FVarId)
      (B : Nat) (c : Code .impure) :
      W.Perm W' → RCFragJ R Pg call Y Js env ρ O V W' [] B c → RCFragJ R Pg call Y Js env ρ O V W [] B c
  /-- The facts on the projections are forgotten. -/
  | dropZ (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat))
      (Z : List (FVarId × FVarId × Nat)) (O V : List FVarId) (B : Nat) (c : Code .impure) :
      RCFragJ R Pg call Y Js env ρ O V W [] B c → RCFragJ R Pg call Y Js env ρ O V W Z B c
  /-- A projection from an owned variable before a reset: `Z` records that `y` holds the field `i` of `x`. -/
  | oprojZ (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat))
      (Z : List (FVarId × FVarId × Nat)) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (i : Nat) (x : FVarId) (q : String) (ci : CtorInfo) (objs : List IVal)
      (sc : List (Nat × Nat)) (w : IVal) :
      d.value = .oproj i x → rtyOf d.type = .ok .obj → env.vars[x]? = some (q, .obj) →
      ρ.find? x = some (.ctor ci objs sc) → ci.cidx < 245 → objs[i]? = some w → IVal.FirstClass w →
      x ∈ O → d.fvarId ∉ O → d.fvarId ∉ V → d.fvarId ∉ Y → d.fvarId ∉ W.map Prod.fst →
      (∀ t ∈ Z, t.1 ≠ d.fvarId ∧ t.2.1 ≠ d.fvarId) →
      (∀ r, RCFragJ R Pg call Y Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, w) :: ρ) O (d.fvarId :: V) W ((d.fvarId, x, i) :: Z) B k) →
      RCFragJ R Pg call Y Js env ρ O V W Z B (.let d k)
  /-- The reset of `x` with the mask `M`: the variables `zs` hold the fields in the mask and become
      owned; the result is a token variable for `n` fields. -/
  | reset (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat))
      (Z : List (FVarId × FVarId × Nat)) (O V V' zs : List FVarId) (B Bk n M : Nat)
      (d : LetDecl .impure) (k : Code .impure) (f : Name) (x : FVarId) (fd : Decl .impure) (q : String)
      (v₀ v : IVal) :
      d.value = .fap f #[.fvar x] → rtyOf d.type = .ok .obj → SigT Pg f fd [.obj] .obj →
      ResetSpecC call f n M → env.vars[x]? = some (q, .obj) → ρ.find? x = some v₀ → RArg n M v₀ →
      ListRel (fun z i => (z, x, i) ∈ Z ∧ z ∈ V) zs ((List.range n).filter M.testBit) →
      SOK Y env ρ →
      (∀ y ∈ V', y ∈ O) → d.fvarId ∉ O → d.fvarId ∉ zs → d.fvarId ∉ Y → d.fvarId ∉ W.map Prod.fst →
      zs.length + Bk ≤ B → (∃ n, callDecl Pg n f [v₀] = .ok v) →
      (∀ r, RCFragJ R Pg call Y Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, v) :: ρ) (zs ++ O) V' ((d.fvarId, n) :: W) [] Bk k) →
      RCFragJ R Pg call Y Js env ρ (x :: O) V W Z B (.let d k)
  /-- The reuse of the token variable `w` for a constructor with the fields `ys`. -/
  | reuse (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat)) (ys O V : List FVarId)
      (B n t : Nat) (d : LetDecl .impure) (k : Code .impure) (f : Name) (args : Array (Arg .impure))
      (w : FVarId) (vw : IVal) (vs : List IVal) (fd : Decl .impure) (ps : List RTy) (ci : CtorInfo) :
      d.value = .fap f args → rtyOf d.type = .ok .obj → args.toList = (w :: ys).map Arg.fvar →
      SigT Pg f fd ps .obj → (∀ t ∈ ps, t = .obj) → ys.length + 1 = ps.length → ReuseSpecC R call f t n →
      ρ.find? w = some vw → IVal.FirstClass vw →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) ys vs →
      (∀ x ∈ w :: ys, ∃ q, env.vars[x]? = some (q, .obj)) → ys.length = n →
      ci.cidx = t → ci.size = n → ci.usize = 0 → ci.ssize = 0 →
      SOK Y env ρ →
      d.fvarId ∉ O → d.fvarId ∉ V → d.fvarId ∉ Y → d.fvarId ∉ W.map Prod.fst → 1 ≤ B →
      (∃ n, callDecl Pg n f (vw :: vs) = .ok (.ctor ci vs [])) →
      (∀ r, RCFragJ R Pg call Y Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .ctor ci vs []) :: ρ) (d.fvarId :: O) V W [] (B - 1) k) →
      RCFragJ R Pg call Y Js env ρ (ys ++ O) V ((w, n) :: W) [] B (.let d k)
  /-- A token variable that the path does not use is released. -/
  | decTok (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (W : List (FVarId × Nat)) (O V V' : List FVarId)
      (B n : Nat) (w : FVarId) (cc pp : Bool) (o : Option Nat) (k : Code .impure)
      (h : Purity.impure = .impure) (q : String) :
      env.vars[w]? = some (q, .obj) → (∀ y ∈ V', y ∈ O) → RCFragJ R Pg call Y Js env ρ O V' W [] B k →
      RCFragJ R Pg call Y Js env ρ O V ((w, n) :: W) [] B (.dec w 1 cc pp o k h)

theorem CntPreZ.perm {R : RtCtx} [NoKinds R] {M : MemoryState} {env : Compiler.Env} {ρ : IEnv} [BorB]
    {O O' V : List FVarId} {W : List (FVarId × Nat)} {Z : List (FVarId × FVarId × Nat)} {Tx : List Nat}
    {B : Nat} {bs : List MBlock} {n : Nat} {regs : Regs} {m : MemoryState}
    (h : CntPreZ R M env ρ O V W Z Tx B bs n regs m) (hp : O.Perm O') :
    CntPreZ R M env ρ O' V W Z Tx B bs n regs m := by
  cases Z with
  | nil => obtain ⟨U, hnb, hinv⟩ := h; exact ⟨U, hnb, hinv.perm hp⟩
  | cons t Z =>
    obtain ⟨U, hnb, L, Bw, hO, hV, hmem⟩ := h
    obtain ⟨L', hO', hL⟩ := listRel_perm hO hp
    exact ⟨U, hnb, L', Bw, hO', hV, (hmem.perm (hL.append_right Tx)).imp fun _ _ _ hv =>
      ⟨hv.1.sub fun x hx => hx.imp hp.mem_iff.mpr id, hv.2⟩⟩

theorem CntPreZ.drop {R : RtCtx} [NoKinds R] {M : MemoryState} {env : Compiler.Env} {ρ : IEnv} [BorB]
    {O V : List FVarId} {W : List (FVarId × Nat)} {Z : List (FVarId × FVarId × Nat)} {Tx : List Nat}
    {B : Nat} {bs : List MBlock} {n : Nat} {regs : Regs} {m : MemoryState}
    (h : CntPreZ R M env ρ O V W Z Tx B bs n regs m) : CntPreE R M env ρ O V W Tx B bs n regs m := by
  obtain ⟨U, hnb, L, Bw, hO, hV, hmem⟩ := h.toZ
  exact ⟨U, hnb, L, Bw, hO, hV, hmem.imp fun _ _ _ hv => hv.1⟩

omit [CntBound] in
theorem acc_of [BorB] {O V xs : List FVarId} {env : Compiler.Env}
    (h : ∀ x ∈ xs, x ∈ O ∨ x ∈ V ∨ x ∈ BorB.Y ∨ ∃ q t, env.vars[x]? = some (q, t) ∧ t ≠ .obj) :
    ∀ x ∈ xs, Acc (O ++ V) env x := fun x hx => by
  rcases h x hx with h | h | h | h
  · exact .inl (List.mem_append_left _ h)
  · exact .inl (List.mem_append_right _ h)
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- **The counted simulation for the fragment with join points**: as `sim_frag_cntL`, for block
    lists in which the join points `Js` behave as their bodies. -/
theorem sim_frag_cntJ [BorB] {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hret : ctx.selfRet = .obj) {R : RtCtx} [NoKinds R] (hnat : R.nat = NatRep.none) {Pg : IProg}
    (hprog : ctx.prog = Pg)
    (hloop : ctx.loop = none) (hN : ctx.applyN = false) {Tx : List Nat} {M : MemoryState}
    (hE : EntryOK BorB.G0 BorB.T0) (hTx : ∀ a ∈ BorB.T0, a ∈ Tx) :
    ∀ {Js : List JpR} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {W : List (FVarId × Nat)}
      {Z : List (FVarId × FVarId × Nat)} {B : Nat} {c : Code .impure},
      RCFragJ R Pg call BorB.Y Js env ρ O V W Z B c → ∀ Bk,
      CTripleJ ctx T call (JpsOK R Pg M Tx T call Js) (genCode env c) (CntPreZ R M env ρ O V W Z Tx (B + Bk))
        (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ c = .ok w) ∧ CntPostE R BorB.K0 BorB.G0 BorB.T0 M Tx Bk w rv m) := by
  intro Js env ρ O V W Z B c hc
  induction hc with
  | ret Js env ρ V B x q w hq hx hfc =>
    intro Bk
    exact CTripleJ.liftU fun U => CTripleJ.conseq (CTripleJ.of_CTriple (sim_ret_cnt (U := U) (V := V) (B := B + Bk) hret hq hx hfc))
      (fun _ _ _ _ h => h) (fun rv m h => ⟨w, ⟨1, by simp [evalCode, hx, Res.ofOption]⟩, U,
        h.budget (by omega)⟩)
  | inc Js env ρ W O V B x N cc pp k h q hq hacc hN hm _ ih =>
    intro Bk
    have e : B + Bk - N = B - N + Bk := by omega
    refine CTripleJ.liftU fun U => sim_inc_cntJ hT (maxFails_of_pgAlloc hcall) fi hinc hq hacc (by omega : N ≤ B + Bk) hm ?_
    rw [e]
    refine CTripleJ.conseq (ih Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    exact ⟨w, ⟨kf + 1, by simp only [evalCode]; exact hkf⟩, hpost⟩
  | dec Js env ρ W O' V V' B x N cc pp o k h q hq hV' _ ih =>
    intro Bk
    have e : B + Bk + N = B + N + Bk := by omega
    refine CTripleJ.liftU fun U => sim_dec_cntJ hT8 hT hT16 hTp fi hdec hfree (V := V) hq hV' hTx ?_
    rw [e]
    refine CTripleJ.conseq (ih Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    exact ⟨w, ⟨kf + 1, by simp only [evalCode]; exact hkf⟩, hpost⟩
  | oproj Js env ρ W O V B d k i x q ci objs sc w' hval hty hq hx htag hw hfc hacc hyO hyV hyY hyW _ ih =>
    intro Bk
    refine CTripleJ.liftU fun U => sim_oproj_cntJ hTp hval hty hq hx htag hw hfc hacc hyO hyV hE hyY hyW fun r =>
      CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok w' := by
      rw [hval]; simp [evalLet, hx, hw, Res.ofOption]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl]
    exact hk'
  | casesT Js env ρ W O V B cs q ci os sc code₀ hq hx hw halt hacc _ ih0 =>
    intro Bk
    refine CTripleJ.liftU fun U => sim_cases_cntJ hT8 hq hx hw halt hacc fun j hj => ?_
    by_cases hj0 : cs.alts[j].getCode = code₀
    · rw [hj0]
      refine CTripleJ.conseq (CTripleJ.frameStatic (code₀ = code₀) (ih0 Bk))
        (fun _ _ _ _ h => ⟨⟨U, h.1⟩, h.2⟩) ?_
      rintro rv m ⟨⟨w, ⟨kf, hkf⟩, hpost⟩, -⟩
      exact ⟨w, ⟨kf + 1, by simp [evalCode, hx, tagOf, halt, hkf]⟩, hpost⟩
    · exact CTripleJ.conseq (CTripleJ.of_CTriple (genCode_struct _ env _))
        (fun _ _ _ _ h => hj0 h.2) (fun _ _ h => h)
  | perm Js env ρ W Z O O' V B c hp _ ih =>
    intro Bk
    exact CTripleJ.conseq (ih Bk) (fun _ _ _ _ h => h.perm hp) (fun _ _ h => h)
  | ctor Js env ρ W xs O V B d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyO hyV hyY hyW
      hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.liftU fun U => sim_ctor_cntJ hcall hval hty hargs hxv hxo hsz htag hsz256 hpos hus
      hss hyO hyV hyY hyW (by omega : 1 ≤ B + Bk) fun r => ?_
    rw [e]
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hvl : vs.length = ci.size := by rw [← (listRel_get hxv).1, hsz]
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok (.ctor ci vs []) := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hxv, Res.bind_ok, hvl, beq_self_eq_true, ite_true]
    simp only [evalCode, hl, RC.mkInit]
    exact hkf
  | pap Js env ρ W xs O V B d k f fd ps rt args vs hval hty hsig hclo hRf har hargs hxv hxo hlt hyO hyV hyY hyW
      hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.liftU fun U => sim_pap_cntJ hcall hprog hval hty hsig hclo hRf har hargs hxv hxo hlt
      hyO hyV hyY hyW (by omega : 1 ≤ B + Bk) fun r => ?_
    rw [e]
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hvl : vs.length = xs.length := (listRel_get hxv).1.symm
    have hps : ps.length = fd.params.size := by
      have := mapM_rtyOf_length fd.params.toList ps hsig.2.2.1
      simpa using this
    have har' : Pg.arity? f = some ps.length := by
      simp [IProg.arity?, hsig.1, hps]
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok (.pap f vs) := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hxv, Res.bind_ok, har']
      rw [if_pos (by omega)]
    simp only [evalCode, hl, RC.mkInit]
    exact hkf
  | access Js env ρ W O V B c y q v hy hq hv hfc _ ih =>
    intro Bk
    exact CTripleJ.conseq (ih Bk) (fun _ _ _ _ ⟨U, hnb, hinv⟩ =>
      ⟨U, hnb, hinv.access hTx hy hq hv hfc⟩) (fun _ _ h => h)
  | callB Js env ρ W xs O V V' B Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps hlen hfl
      hbor hRC hspec hpre hV' hyO hyV hyY hyW hB _ ih =>
    intro Bk'
    refine CTripleJ.liftU fun U => CTripleJ.static (CTripleJ.of_CTriple (genCode_struct _ env _))
      (fun _ _ _ _ h => h.rcval hnat hRC.1 hRC.2) fun hR => ?_
    replace hRC := fun z v (h : z ∈ O ∨ z ∈ BorB.Y) => hR z v (h.imp (List.mem_append_right _) .inr)
    refine CTripleJ.conseq (sim_callB_cntJR (U := U) (V := V) (Bk := Bk + Bk')
      (Qw := fun w rv m => ∃ w', (∃ kf, evalCode Pg kf ((d.fvarId, w) :: ρ) k = .ok w') ∧
        CntPostE R BorB.K0 BorB.G0 BorB.T0 M Tx Bk' w' rv m) hprog hloop hval hty hargs hxv hxo hsig hps hlen hspec hpre hfl hbor
      hRC hTx hV' hyO hyV hyY hyW
      (by omega) (fun r => CTripleJ.of_CTriple (genCode_struct _ _ k))
      fun r w hfc hcd => ih r w hfc hcd Bk') (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kn, hkn⟩, w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hxv, Res.bind_ok]
      exact callDecl_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | appR Js env ρ W O V V' B Bf Pre Bk d k h x vh vx hval hty hqh hqx hρh hfh hρx hfx hspec hpre hRC hV' hyO hyV hyY
      hyW hB _ ih =>
    intro Bk'
    refine CTripleJ.liftU fun U => CTripleJ.static (CTripleJ.of_CTriple (genCode_struct _ env _))
      (fun _ _ _ _ h => h.rcval hnat hRC.1 hRC.2) fun hR => ?_
    replace hRC := fun z v (hz : z ∈ O ∨ z ∈ BorB.Y) => hR z v
      (hz.imp (fun hz => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)) .inr)
    refine CTripleJ.conseq (sim_app_cntJR (U := U) (V := V) (Bk := Bk + Bk')
      (Qw := fun w rv m => ∃ w', (∃ kf, evalCode Pg kf ((d.fvarId, w) :: ρ) k = .ok w') ∧
        CntPostE R BorB.K0 BorB.G0 BorB.T0 M Tx Bk' w' rv m) hN hval hty hqh hqx hρh hfh hρx hfx hspec hpre hV' hTx hRC hyO hyV hyY hyW
      (by omega) (fun r => CTripleJ.of_CTriple (genCode_struct _ _ k))
      fun r w hfc hcd => ih r w hfc hcd Bk') (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kn, hkn⟩, w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, List.mapM_cons, List.mapM_nil, argVal, hρx, hρh, Res.bind_ok]
      exact applyVal_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | lit Js env ρ W O V B d k n hval hn hty hyO hyV hyY hyW hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.liftU fun U => sim_boxLet_cntJ (v := .num n) hn
      (fun i a h h' => by rw [hval] at h'; cases h') (fun f a h h' => by rw [hval] at h'; cases h')
      (by rw [hval]; exact genLet_lit_box hn) (fun m => rv_box hn) hty hyO hyV hyY hyW (by omega) fun r => ?_
    rw [e]
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok (.num n) := by rw [hval]; simp [evalLet, litVal]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | erased Js env ρ W O V B d k hval hty hyO hyV hyY hyW hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.liftU fun U => sim_boxLet_cntJ (v := .erased) (kb := 0) (by decide)
      (fun i a h h' => by rw [hval] at h'; cases h') (fun f a h h' => by rw [hval] at h'; cases h')
      (by rw [hval]; exact genLet_erased_box) rv_erased_box hty hyO hyV hyY hyW (by omega) fun r => ?_
    rw [e]
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok .erased := by rw [hval]; simp [evalLet]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | ctor0 Js env ρ W O V B d k ci args hval hty hsz h0 hc hyO hyV hyY hyW hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.liftU fun U => sim_ctor0_cntJ hval hty hsz h0 hc hyO hyV hyY hyW (by omega : 1 ≤ B + Bk)
      fun r => ?_
    rw [e]
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hs0 : ci.size = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at h0; exact h0.1.1
    have hnil : args.toList = [] := List.eq_nil_of_length_eq_zero (by simp [hsz, hs0])
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok (.ctor ci [] []) := by
      rw [hval]
      simp [evalLet, argVals, hnil, hs0]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | slit Js env ρ W O V B d k l n w hval hl hty hyO hyV hyY hyW _ ih =>
    intro Bk
    refine CTripleJ.liftU fun U => sim_slit_cntJ hval hl hty hyO hyV hyY hyW fun r => ?_
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kf + 2, ?_⟩, hpost⟩
    have hl' : evalLet Pg (kf + 1) ρ d.value = .ok (.num n) := by
      rw [hval]; simp [evalLet, (litUInt_spec hl).2]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl', Res.bind_ok]
    exact hk'
  | scasesT Js env ρ W O V B cs q w kv code₀ hq hx hw halt _ ih0 =>
    intro Bk
    refine CTripleJ.liftU fun U => sim_scases_cntJ hq hx hw halt fun j hj => ?_
    by_cases hj0 : cs.alts[j].getCode = code₀
    · rw [hj0]
      refine CTripleJ.conseq (CTripleJ.frameStatic (code₀ = code₀) (ih0 Bk))
        (fun _ _ _ _ h => ⟨⟨U, h.1⟩, h.2⟩) ?_
      rintro rv m ⟨⟨w', ⟨kf, hkf⟩, hpost⟩, -⟩
      exact ⟨w', ⟨kf + 1, by simp [evalCode, hx, tagOf, halt, hkf]⟩, hpost⟩
    · exact CTripleJ.conseq (CTripleJ.of_CTriple (genCode_struct _ env _))
        (fun _ _ _ _ h => hj0 h.2) (fun _ _ h => h)
  | jmp Js env ρ V B s j args xs vs ps hs hjp hps hlen hargs hxo hxv hρj hxl hpre hB henv hown hownW hρ' =>
    intro Bk
    exact CTripleJ.liftU fun U => sim_jmp_cntJ hs hjp hps hlen hargs hxo hxv hρj hxl hpre hB henv hown hownW hρ'
  | jp Js env ρ W O V B d k ps own Wj Bj Pre hps hpo hnd hown hownW hjY _ _ ihk ihb =>
    intro Bk
    exact sim_jp_cntJ hps hpo hnd hown hownW hjY (fun l => ihk l Bk)
      (fun names vs Bk' hn hpre => ihb names vs hn hpre Bk')
  | casesN Js env ρ W O V B cs q kv code₀ hq hx hw halt hacc _ ih0 =>
    intro Bk
    refine CTripleJ.liftU fun U => sim_casesG_cntJ hT8 hq hx trivial (tagAt_num hnat) hw halt hacc
      fun j hj => ?_
    by_cases hj0 : cs.alts[j].getCode = code₀
    · rw [hj0]
      refine CTripleJ.conseq (CTripleJ.frameStatic (code₀ = code₀) (ih0 Bk))
        (fun _ _ _ _ h => ⟨⟨U, h.1⟩, h.2⟩) ?_
      rintro rv m ⟨⟨w, ⟨kf, hkf⟩, hpost⟩, -⟩
      exact ⟨w, ⟨kf + 1, by simp [evalCode, hx, tagOf, halt, hkf]⟩, hpost⟩
    · exact CTripleJ.conseq (CTripleJ.of_CTriple (genCode_struct _ env _))
        (fun _ _ _ _ h => hj0 h.2) (fun _ _ h => h)
  | primO Js env ρ W O V B d k f args xs vs ps w hval hty hargs hxt hxv hacc hsig hspec hcd hyO hyV hyY hyW hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.liftU fun U => sim_primO_cntJ hprog hloop hval hty hargs hxt hxv (acc_of hacc) hsig hspec hcd hyO
      hyV hyY hyW (by omega) fun r => ?_
    rw [e]
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w', ⟨kf, hkf⟩, hpost⟩
    obtain ⟨kn, hkn⟩ := hcd
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hxv, Res.bind_ok]
      exact callDecl_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | primS Js env ρ W O V B d k f args xs vs ps wd w hval hty hargs hxt hxv hacc hsig hspec hcd hyO hyV hyY hyW _ ih =>
    intro Bk
    refine CTripleJ.liftU fun U => sim_primS_cntJ hprog hloop hval hty hargs hxt hxv (acc_of hacc) hsig hspec hcd hyO
      hyV hyY hyW fun r => ?_
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w', ⟨kf, hkf⟩, hpost⟩
    obtain ⟨kn, hkn⟩ := hcd
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hxv, Res.bind_ok]
      exact callDecl_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | permW Js env ρ W W' O V B c hp _ ih =>
    intro Bk
    exact CTripleJ.conseq (ih Bk) (fun _ _ _ _ ⟨U, hnb, hinv⟩ => ⟨U, hnb, hinv.permW hp⟩) (fun _ _ h => h)
  | dropZ Js env ρ W Z O V B c _ ih =>
    intro Bk
    exact CTripleJ.conseq (ih Bk) (fun _ _ _ _ h => h.drop) (fun _ _ h => h)
  | oprojZ Js env ρ W Z O V B d k i x q ci objs sc w' hval hty hq hx htag hw hfc hacc hyO hyV hyY hyW hyZ _ ih =>
    intro Bk
    refine sim_oprojZ_cntJ hTp hval hty hq hx htag hw hfc hacc hyO hyV hyY hyW hyZ fun r =>
      CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok w' := by
      rw [hval]; simp [evalLet, hx, hw, Res.ofOption]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl]
    exact hk'
  | reset Js env ρ W Z O V V' zs B Bk' n M' d k f x fd q v₀ v hval hty hsig hspec hq hx hv₀ hzs hRC
      hV' hyO hyz hyY hyW hB hcd _ ih =>
    intro Bk
    refine CTripleJ.static (CTripleJ.of_CTriple (genCode_struct _ env _))
      (fun _ _ _ _ h => by obtain ⟨U, h⟩ := h.drop; exact h.rcval hnat hRC.1 hRC.2) fun hR => ?_
    replace hRC := fun z v (hz : z ∈ zs ∨ z ∈ O ∨ z ∈ BorB.Y) => hR z v (by
      rcases hz with hz | hz | hz
      · obtain ⟨i, -, hi⟩ := forall₂_mem hzs hz; exact .inr (.inl hi.2)
      · exact .inl (List.mem_cons_of_mem _ hz)
      · exact .inr (.inr hz))
    refine sim_resetM_cntJ (Bk := Bk' + Bk) hprog hloop hval hty hsig hspec hq hx hv₀ hzs hTx hRC
      hV' hyO hyz hyY hyW (by omega) fun r => CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w', ⟨kf, hkf⟩, hpost⟩
    obtain ⟨kn, hkn⟩ := hcd
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok v := by
      rw [hval]
      simp only [evalLet, argVals, List.mapM_cons, List.mapM_nil, argVal, hx, Res.bind_ok]
      exact callDecl_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | reuse Js env ρ W ys O V B n t d k f args w vw vs fd ps ci hval hty hargs hsig hps hlen hspec hw hfw hxv
      hxo hyn hci hcn hus hss hS hyO hyV hyY hyW hB hcd _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.liftU fun U => CTripleJ.static (CTripleJ.of_CTriple (genCode_struct _ env _))
      (fun _ _ _ _ h => h.rcval hnat hS.1 hS.2) fun hR => ?_
    have hRC := fun z v (hz : z ∈ O ∨ z ∈ V ∨ z ∈ BorB.Y) => hR z v (hz.imp (List.mem_append_right _) id)
    have hrc : RCVals vs := (RCVals_iff vs).mpr fun v hv => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      obtain ⟨hl, hg⟩ := listRel_get hxv
      have hj' : j < ys.length := by omega
      exact hR _ _ (.inl (List.mem_append_left _ (List.getElem_mem hj'))) (hg j hj' hj).1 (hg j hj' hj).2
    refine sim_reuse_cntJ hprog hloop hval hty hargs hsig hps hlen hspec hxv hxo hyn
      hci hcn hus hss hTx hrc hRC hyO hyV hyY hyW (by omega) fun r => ?_
    rw [e]
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w', ⟨kf, hkf⟩, hpost⟩
    obtain ⟨kn, hkn⟩ := hcd
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok (.ctor ci vs []) := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars (ListRel.cons ⟨hw, hfw⟩ hxv), Res.bind_ok]
      exact callDecl_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | decTok Js env ρ W O V V' B n w cc pp o k h q hq hV' _ ih =>
    intro Bk
    refine CTripleJ.liftU fun U => sim_decTok_cntJ hT8 hT hT16 hTp fi hdec hfree hq hV' hTx ?_
    refine CTripleJ.conseq (ih Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w', ⟨kf, hkf⟩, hpost⟩
    exact ⟨w', ⟨kf + 1, by simp only [evalCode]; exact hkf⟩, hpost⟩

theorem jpsOK_nil [BorB] {R : RtCtx} [NoKinds R] {Pg : IProg} {M : MemoryState} {Tx : List Nat} (bs : List MBlock) :
    JpsOK R Pg M Tx T call [] bs := fun _ h => by cases h

/-- **A declaration with join points under the counted heap**: as `compileDecl_cntL_correct`,
    for a body in the fragment with join points (`RCFragJ`, no join points around the body). -/
theorem compileDecl_cntJ_correct {Y : List FVarId} {N : Bool} {R : RtCtx} [NoKinds R] (hnat : R.nat = NatRep.none) {Pg : IProg}
    {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {tys : List RTy}
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys) (hobj : ∀ t ∈ tys, t = .obj)
    (hr : rtyOf d.type = .ok .obj) (hself : hasSelfTail d.name body = false)
    (hnd : (declParams d).Nodup) (hc : Compiler.compileDecl Pg ms d N = .ok (fn, ms')) (hN : N = false)
    {K U : List CEnt} {Tx : List Nat} {B : Nat} {vs : List IVal} {fl : List Bool}
    (hF : ∀ k, RCFragJ R Pg call Y [] { vars := foldVars (d.params.toList.zip
        (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ }
      (bindParams [] (declParams d) vs) (selT fl (declParams d)) [] [] [] B body)
    (hY : ∀ y ∈ Y, y ∈ declParams d → y ∈ selF fl (declParams d))
    {as : List Nat} (hlen : vs.length = d.params.size) (hlenA : as.length = d.params.size)
    (has : ∀ a ∈ as, a < 2 ^ 64)
    {m m₀ : MemoryState} {D : List Nat} {G : List CEnt}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (hbor : ∀ a ∈ selF fl as, Held G Tx a)
    (hch : CHeap K U m G (selT fl as ++ Tx)) (hcl : CClosed G (selT fl as ++ Tx))
    {Bk : Nat} (hb : total G (selT fl as ++ Tx) + (B + Bk) < CntBound.W) (f : Nat) :
    OkOrFail (runFuncCFG T call f fn
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R K G Tx m₀ Tx Bk w rv r.1 := by
  letI : BorB := ⟨Y, G, Tx, K⟩
  exact compileDecl_cnt_of (B := B + Bk) hbody htys hobj hr hself hnd hc
    (fun k M hE => CTriple.conseq (sim_frag_cntJ (ctx := declFnCtx Pg d tys N) (M := M) hT8 hT hT16 hT64
      hTp fi hinc hdec hfree hcall rfl hnat rfl rfl hN hE (fun _ h => h) (hF k) Bk)
      (fun bs _ _ _ h => ⟨jpsOK_nil bs, h⟩) (fun _ _ h => h))
    hlen hlenA has hv hinv hgl hrel hbor rfl rfl rfl hY hch hcl hb f

end PureVeir.Proof.RcMain.Live.Reu
