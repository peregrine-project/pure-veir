module

public import PureVeir.Proof.RCBorrowJYRules1
public import PureVeir.Proof.RCBorrowJYRules2
public import PureVeir.Proof.RCBorrowJYJoin
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Borrowed parameters kept throughout, with join points

`RCFragJY R Pg call Tx Yv`: the owned-only fragment with join points (`RCFragJ`, with borrowed calls
`RCFragJB`) where the borrowed parameters `Yv` of the declaration are accessible throughout the
body, as in `RCFragY`: `dec` and calls keep them, a call may pass them to borrowed parameters, no
`let` and no join-point parameter rebinds them, and a join point's body may use them (at a jump
their registers are those of the join point's definition, `hYd`).

* `sim_frag_cntJY`: the simulation (the rules `sim_*_cntYJ` of `RCBorrowJYRules1`–`2` and
  `RCBorrowJYJoin`), under the frame `JpsOKY` on the block list;
* `compileDecl_cntJY_correct`, `callSpecCBY_of_declJ`: the declaration theorem with parameter flags
  (owned parameters owned, borrowed ones in `Yv`) and the specification `CallSpecCB`;
* `callSpecCBY_knotJ`, `compileDecl_knotY_correctJ`, `KnotDeclYJ`, `callSpecCBY_knot_groupJ`: the
  knot;
* `RCFragY.toJ` (no join points), `RCFragJB.toJY` and `RCFragJ.toJY` (no borrowed variables kept
  throughout, `Yv = []`): the embeddings of the smaller fragments.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {Φ : List MBlock → Prop}

theorem CTripleJ.liftUY {g : GenM Unit} {R : RtCtx} {M : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {O V Yv : List FVarId} {Tx : List Nat} {B : Nat} {Q : RuntimeValue → MemoryState → Prop}
    (h : ∀ U, CTripleJ ctx T call Φ g (CntPreY R M U env ρ O V Yv Tx B) Q) :
    CTripleJ ctx T call Φ g (CntPreYE R M env ρ O V Yv Tx B) Q :=
  CTripleJ.of_forall (ι := List CEnt) (Pi := fun U => CntPreY R M U env ρ O V Yv Tx B) (Q := fun _ => Q) h
    (fun _ _ _ _ ⟨U, hU⟩ => ⟨U, hU, fun _ _ h => h⟩)

theorem jpsOKY_nil {R : RtCtx} {Pg : IProg} {M : MemoryState} {Tx : List Nat} {Yv : List FVarId}
    (bs : List MBlock) : JpsOKY R Pg M Tx Yv T call [] bs := fun _ h => by cases h

/-- **The fragment with join points and borrowed variables `Yv`**: the rules of `RCFragJB` with the
    borrowed variables accessible throughout (as `RCFragY`): `dec` and calls keep them, a call may
    pass them to borrowed parameters, no `let` rebinds them; `jmp` to a join point whose definition's
    environment has the same entries for `Yv`; `jp` whose parameters are not in `Yv`. -/
inductive RCFragJY (R : RtCtx) (Pg : IProg) (call : CallOracle) (Tx : List Nat) (Yv : List FVarId) :
    List JpC → Compiler.Env → IEnv → List FVarId → List FVarId → Nat → Code .impure → Prop
  | ret (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (V : List FVarId) (B : Nat) (x : FVarId) (q : String)
      (w : IVal) : env.vars[x]? = some (q, .obj) → ρ.find? x = some w → IVal.FirstClass w →
      RCFragJY R Pg call Tx Yv Js env ρ [x] V B (.return x)
  | inc (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (x : FVarId) (N : Nat)
      (cc pp : Bool) (k : Code .impure) (h : Purity.impure = .impure) (q : String) :
      env.vars[x]? = some (q, .obj) → (x ∈ O ∨ x ∈ V ∨ x ∈ Yv) → N ≤ B → (!cc && pp) = false →
      RCFragJY R Pg call Tx Yv Js env ρ (List.replicate N x ++ O) V (B - N) k →
      RCFragJY R Pg call Tx Yv Js env ρ O V B (.inc x N cc pp k h)
  | dec (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (O' V V' : List FVarId) (B : Nat) (x : FVarId) (N : Nat)
      (cc pp : Bool) (o : Option Nat) (k : Code .impure) (h : Purity.impure = .impure) (q : String) :
      env.vars[x]? = some (q, .obj) → (∀ y ∈ V', y ∈ O') →
      RCFragJY R Pg call Tx Yv Js env ρ O' V' (B + N) k →
      RCFragJY R Pg call Tx Yv Js env ρ (List.replicate N x ++ O') V B (.dec x N cc pp o k h)
  | oproj (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (i : Nat) (x : FVarId) (q : String) (ci : CtorInfo) (objs : List IVal)
      (sc : List (Nat × Nat)) (w : IVal) :
      d.value = .oproj i x → rtyOf d.type = .ok .obj → env.vars[x]? = some (q, .obj) →
      ρ.find? x = some (.ctor ci objs sc) → ci.cidx < 245 → objs[i]? = some w → IVal.FirstClass w →
      (x ∈ O ∨ x ∈ V ∨ x ∈ Yv) → d.fvarId ∉ O → d.fvarId ∉ V → d.fvarId ∉ Yv →
      (∀ r, RCFragJY R Pg call Tx Yv Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, w) :: ρ) O (d.fvarId :: V) B k) →
      RCFragJY R Pg call Tx Yv Js env ρ O V B (.let d k)
  | cases (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (cs : Cases .impure)
      (q : String) (ci : CtorInfo) (os : List IVal) (sc : List (Nat × Nat)) (code₀ : Code .impure)
      (ρs : Nat → IEnv) (Os Vs : Nat → List FVarId) (Bs : Nat → Nat) (Jss : Nat → List JpC) :
      env.vars[cs.discr]? = some (q, .obj) → ρ.find? cs.discr = some (.ctor ci os sc) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      altForTag cs.alts.toList ci.cidx = some code₀ → (cs.discr ∈ O ∨ cs.discr ∈ V ∨ cs.discr ∈ Yv) →
      RCFragJY R Pg call Tx Yv Js env ρ O V B code₀ →
      (∀ (j : Nat) (h : j < cs.alts.size), deadTail cs.alts[j].getCode = false →
        RCFragJY R Pg call Tx Yv (Jss j) env (ρs j) (Os j) (Vs j) (Bs j) cs.alts[j].getCode) →
      RCFragJY R Pg call Tx Yv Js env ρ O V B (.cases cs)
  /-- `cases` with a derivation of the taken alternative only (`RCFragJ.casesT`). -/
  | casesT (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat)
      (cs : Cases .impure) (q : String) (ci : CtorInfo) (os : List IVal) (sc : List (Nat × Nat))
      (code₀ : Code .impure) :
      env.vars[cs.discr]? = some (q, .obj) → ρ.find? cs.discr = some (.ctor ci os sc) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      altForTag cs.alts.toList ci.cidx = some code₀ → (cs.discr ∈ O ∨ cs.discr ∈ V ∨ cs.discr ∈ Yv) →
      RCFragJY R Pg call Tx Yv Js env ρ O V B code₀ →
      RCFragJY R Pg call Tx Yv Js env ρ O V B (.cases cs)
  | perm (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (O O' V : List FVarId) (B : Nat) (c : Code .impure) :
      O.Perm O' → RCFragJY R Pg call Tx Yv Js env ρ O' V B c → RCFragJY R Pg call Tx Yv Js env ρ O V B c
  | ctor (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (xs O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (ci : CtorInfo) (args : Array (Arg .impure)) (vs : List IVal) :
      d.value = .ctor ci args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) → xs.length = ci.size → ci.cidx < 245 →
      ci.size < 256 → 0 < ci.size → ci.usize = 0 → ci.ssize = 0 → d.fvarId ∉ O → d.fvarId ∉ V →
      d.fvarId ∉ Yv → 1 ≤ B →
      (∀ r, RCFragJY R Pg call Tx Yv Js (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ)
        (d.fvarId :: O) V (B - 1) k) →
      RCFragJY R Pg call Tx Yv Js env ρ (xs ++ O) V B (.let d (RC.mkInit d.fvarId
        (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)) k))
  | callB (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (xs O V V' : List FVarId) (B : Nat)
      (Bf : List IVal → Nat) (Pre : List IVal → Prop) (Bk : Nat)
      (d : LetDecl .impure) (k : Code .impure) (f : Name) (args : Array (Arg .impure))
      (vs : List IVal) (fd : Decl .impure) (ps : List RTy) (fl : List Bool) :
      d.value = .fap f args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) →
      SigT Pg f fd ps .obj → (∀ t ∈ ps, t = .obj) → xs.length = ps.length → fl.length = ps.length →
      CallSpecCB R Pg call f fl Bf Pre → Pre vs → (∀ x ∈ selF fl xs, x ∈ O ∨ x ∈ Yv) →
      (∀ y ∈ V', y ∈ O) → d.fvarId ∉ O → d.fvarId ∉ V' → d.fvarId ∉ Yv →
      Bf vs + Bk ≤ B →
      (∀ r w, IVal.FirstClass w → RCFragJY R Pg call Tx Yv Js
        { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' Bk k) →
      RCFragJY R Pg call Tx Yv Js env ρ (selT fl xs ++ O) V B (.let d k)
  /-- A borrowed call whose continuation is derived for the call's results only. -/
  | callBR (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (xs O V V' : List FVarId) (B : Nat)
      (Bf : List IVal → Nat) (Pre : List IVal → Prop) (Bk : Nat)
      (d : LetDecl .impure) (k : Code .impure) (f : Name) (args : Array (Arg .impure))
      (vs : List IVal) (fd : Decl .impure) (ps : List RTy) (fl : List Bool) :
      d.value = .fap f args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) →
      SigT Pg f fd ps .obj → (∀ t ∈ ps, t = .obj) → xs.length = ps.length → fl.length = ps.length →
      CallSpecCB R Pg call f fl Bf Pre → Pre vs → (∀ x ∈ selF fl xs, x ∈ O ∨ x ∈ Yv) →
      (∀ y ∈ V', y ∈ O) → d.fvarId ∉ O → d.fvarId ∉ V' → d.fvarId ∉ Yv →
      Bf vs + Bk ≤ B →
      (∀ r w, IVal.FirstClass w → (∃ n, callDecl Pg n f vs = .ok w) → RCFragJY R Pg call Tx Yv Js
        { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' Bk k) →
      RCFragJY R Pg call Tx Yv Js env ρ (selT fl xs ++ O) V B (.let d k)
  | pap (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (xs O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (f : Name) (fd : Decl .impure) (ps : List RTy) (rt : RTy)
      (args : Array (Arg .impure)) (vs : List IVal) :
      Yv = [] → d.value = .pap f args → rtyOf d.type = .ok .obj → SigT Pg f fd ps rt →
      R.cloSym f = sym (mangle (nameStr f) ++ "._clo") → R.arity f = ps.length → R.arity f < 2 ^ 16 →
      args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) → xs.length < ps.length → d.fvarId ∉ O →
      d.fvarId ∉ V → 1 ≤ B →
      (∀ r, RCFragJY R Pg call Tx Yv Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .pap f vs) :: ρ) (d.fvarId :: O) V (B - 1) k) →
      RCFragJY R Pg call Tx Yv Js env ρ (xs ++ O) V B (.let d (RC.mkInit d.fvarId
        (RC.initWord cloTag 0 (cloObjOff args.size)) k))
  | app (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (O V V' : List FVarId) (B : Nat)
      (Bf : IVal → IVal → Nat) (Pre : IVal → IVal → Prop) (Bk : Nat) (d : LetDecl .impure)
      (k : Code .impure) (h x : FVarId) (vh vx : IVal) :
      Yv = [] → d.value = .fvar h #[.fvar x] → rtyOf d.type = .ok .obj →
      (∃ q, env.vars[h]? = some (q, .obj)) → (∃ q, env.vars[x]? = some (q, .obj)) →
      ρ.find? h = some vh → IVal.FirstClass vh → ρ.find? x = some vx → IVal.FirstClass vx →
      ApplySpecC R Pg call Bf Pre → Pre vh vx → (∀ y ∈ V', y ∈ O) → d.fvarId ∉ O → d.fvarId ∉ V' →
      Bf vh vx + Bk ≤ B →
      (∀ r w, IVal.FirstClass w → RCFragJY R Pg call Tx Yv Js
        { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' Bk k) →
      RCFragJY R Pg call Tx Yv Js env ρ (h :: x :: O) V B (.let d k)
  /-- `app` with the continuation derived for the application's results only. -/
  | appR (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (O V V' : List FVarId) (B : Nat)
      (Bf : IVal → IVal → Nat) (Pre : IVal → IVal → Prop) (Bk : Nat) (d : LetDecl .impure)
      (k : Code .impure) (h x : FVarId) (vh vx : IVal) :
      Yv = [] → d.value = .fvar h #[.fvar x] → rtyOf d.type = .ok .obj →
      (∃ q, env.vars[h]? = some (q, .obj)) → (∃ q, env.vars[x]? = some (q, .obj)) →
      ρ.find? h = some vh → IVal.FirstClass vh → ρ.find? x = some vx → IVal.FirstClass vx →
      ApplySpecC R Pg call Bf Pre → Pre vh vx → (∀ y ∈ V', y ∈ O) → d.fvarId ∉ O → d.fvarId ∉ V' →
      Bf vh vx + Bk ≤ B →
      (∀ r w, IVal.FirstClass w → (∃ n, applyVal Pg n vh [vx] = .ok w) → RCFragJY R Pg call Tx Yv Js
        { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' Bk k) →
      RCFragJY R Pg call Tx Yv Js env ρ (h :: x :: O) V B (.let d k)
  | appN (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (O V V' : List FVarId) (B : Nat)
      (Bf : IVal → IVal → Nat) (Pre : IVal → IVal → Prop) (A Bk : Nat) (d : LetDecl .impure)
      (k : Code .impure) (h : FVarId) (args : Array (Arg .impure)) (xs : List FVarId) (vh : IVal)
      (vs : List IVal) :
      Yv = [] → d.value = .fvar h args → args.toList = xs.map Arg.fvar → rtyOf d.type = .ok .obj →
      (∃ q, env.vars[h]? = some (q, .obj)) → (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) →
      ρ.find? h = some vh → IVal.FirstClass vh →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      ApplySpecC R Pg call Bf Pre → ChainC Pg Bf Pre A vh vs → (∀ y ∈ V', y ∈ O) → d.fvarId ∉ O →
      d.fvarId ∉ V' → xs.length * A + Bk ≤ B →
      (∀ r w, IVal.FirstClass w → RCFragJY R Pg call Tx Yv Js
        { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' Bk k) →
      RCFragJY R Pg call Tx Yv Js env ρ (h :: (xs ++ O)) V B (.let d k)
  /-- `appN` with the continuation derived for the application's results only. -/
  | appNR (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (O V V' : List FVarId) (B : Nat)
      (Bf : IVal → IVal → Nat) (Pre : IVal → IVal → Prop) (A Bk : Nat) (d : LetDecl .impure)
      (k : Code .impure) (h : FVarId) (args : Array (Arg .impure)) (xs : List FVarId) (vh : IVal)
      (vs : List IVal) :
      Yv = [] → d.value = .fvar h args → args.toList = xs.map Arg.fvar → rtyOf d.type = .ok .obj →
      (∃ q, env.vars[h]? = some (q, .obj)) → (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) →
      ρ.find? h = some vh → IVal.FirstClass vh →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      ApplySpecC R Pg call Bf Pre → ChainC Pg Bf Pre A vh vs → (∀ y ∈ V', y ∈ O) → d.fvarId ∉ O →
      d.fvarId ∉ V' → xs.length * A + Bk ≤ B →
      (∀ r w, IVal.FirstClass w → (∃ n, applyVal Pg n vh vs = .ok w) → RCFragJY R Pg call Tx Yv Js
        { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' Bk k) →
      RCFragJY R Pg call Tx Yv Js env ρ (h :: (xs ++ O)) V B (.let d k)
  | lit (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (n : Nat) :
      d.value = .lit (.nat n) → n < 2 ^ 63 → rtyOf d.type = .ok .obj → d.fvarId ∉ O → d.fvarId ∉ V →
      d.fvarId ∉ Yv → 1 ≤ B →
      (∀ r, RCFragJY R Pg call Tx Yv Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .num n) :: ρ) (d.fvarId :: O) V (B - 1) k) →
      RCFragJY R Pg call Tx Yv Js env ρ O V B (.let d k)
  | erased (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) :
      d.value = .erased → rtyOf d.type = .ok .obj → d.fvarId ∉ O → d.fvarId ∉ V → d.fvarId ∉ Yv →
      1 ≤ B →
      (∀ r, RCFragJY R Pg call Tx Yv Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .erased) :: ρ) (d.fvarId :: O) V (B - 1) k) →
      RCFragJY R Pg call Tx Yv Js env ρ O V B (.let d k)
  | ctor0 (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (ci : CtorInfo) (args : Array (Arg .impure)) :
      d.value = .ctor ci args → rtyOf d.type = .ok .obj → args.size = ci.size →
      (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = true → ci.cidx < 2 ^ 63 →
      d.fvarId ∉ O → d.fvarId ∉ V → d.fvarId ∉ Yv → 1 ≤ B →
      (∀ r, RCFragJY R Pg call Tx Yv Js (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci [] []) :: ρ)
        (d.fvarId :: O) V (B - 1) k) →
      RCFragJY R Pg call Tx Yv Js env ρ O V B (.let d k)
  | slit (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat)
      (d : LetDecl .impure) (k : Code .impure) (l : LitValue) (n w : Nat) :
      d.value = .lit l → litUInt l = some (n, w) → rtyOf d.type = .ok (.u w) → d.fvarId ∉ O →
      d.fvarId ∉ V → d.fvarId ∉ Yv →
      (∀ r, RCFragJY R Pg call Tx Yv Js { env with vars := env.vars.insert d.fvarId (r, .u w) }
        ((d.fvarId, .num n) :: ρ) O V B k) →
      RCFragJY R Pg call Tx Yv Js env ρ O V B (.let d k)
  | sproj (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat)
      (d : LetDecl .impure) (k : Code .impure) (n off : Nat) (x : FVarId) (q : String) (w : Nat)
      (ci : CtorInfo) (objs : List IVal) (sc : List (Nat × Nat)) (v : Nat) :
      d.value = .sproj n off x → rtyOf d.type = .ok (.u w) → (w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) →
      env.vars[x]? = some (q, .obj) → ρ.find? x = some (.ctor ci objs sc) →
      (sc.find? (·.1 == n + off)).map (·.2) = some v →
      n = ctorWords ci → scalarWidth R ci (n + off) = w / 8 → off + w / 8 ≤ ci.ssize →
      (x ∈ O ∨ x ∈ V ∨ x ∈ Yv) → d.fvarId ∉ O → d.fvarId ∉ V → d.fvarId ∉ Yv →
      (∀ r, RCFragJY R Pg call Tx Yv Js { env with vars := env.vars.insert d.fvarId (r, .u w) }
        ((d.fvarId, .num v) :: ρ) O V B k) →
      RCFragJY R Pg call Tx Yv Js env ρ O V B (.let d k)
  | uproj (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat)
      (d : LetDecl .impure) (k : Code .impure) (n : Nat) (x : FVarId) (q : String)
      (ci : CtorInfo) (objs : List IVal) (sc : List (Nat × Nat)) (v : Nat) :
      d.value = .uproj n x → rtyOf d.type = .ok (.u 64) →
      env.vars[x]? = some (q, .obj) → ρ.find? x = some (.ctor ci objs sc) →
      (sc.find? (·.1 == n)).map (·.2) = some v → n < ctorWords ci →
      (x ∈ O ∨ x ∈ V ∨ x ∈ Yv) → d.fvarId ∉ O → d.fvarId ∉ V → d.fvarId ∉ Yv →
      (∀ r, RCFragJY R Pg call Tx Yv Js { env with vars := env.vars.insert d.fvarId (r, .u 64) }
        ((d.fvarId, .num v) :: ρ) O V B k) →
      RCFragJY R Pg call Tx Yv Js env ρ O V B (.let d k)
  | scases (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat)
      (cs : Cases .impure) (q : String) (w kv : Nat) (code₀ : Code .impure)
      (ρs : Nat → IEnv) (Os Vs : Nat → List FVarId) (Bs : Nat → Nat) (Jss : Nat → List JpC) :
      env.vars[cs.discr]? = some (q, .u w) → ρ.find? cs.discr = some (.num kv) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w) →
      altForTag cs.alts.toList kv = some code₀ →
      RCFragJY R Pg call Tx Yv Js env ρ O V B code₀ →
      (∀ (j : Nat) (h : j < cs.alts.size), deadTail cs.alts[j].getCode = false →
        RCFragJY R Pg call Tx Yv (Jss j) env (ρs j) (Os j) (Vs j) (Bs j) cs.alts[j].getCode) →
      RCFragJY R Pg call Tx Yv Js env ρ O V B (.cases cs)
  /-- `scases` with a derivation of the taken alternative only (`RCFragJ.casesT`). -/
  | scasesT (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat)
      (cs : Cases .impure) (q : String) (w kv : Nat) (code₀ : Code .impure) :
      env.vars[cs.discr]? = some (q, .u w) → ρ.find? cs.discr = some (.num kv) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w) →
      altForTag cs.alts.toList kv = some code₀ →
      RCFragJY R Pg call Tx Yv Js env ρ O V B code₀ →
      RCFragJY R Pg call Tx Yv Js env ρ O V B (.cases cs)
  | jmp (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (V : List FVarId) (B : Nat) (s : JpC)
      (j : FVarId) (args : Array (Arg .impure)) (xs : List FVarId) (vs : List IVal) (ps : List RTy) :
      s ∈ Js → env.jps[j]? = some (s.l, ps) → (∀ t ∈ ps, t = .obj) → xs.length = ps.length →
      args.toList = xs.map Arg.fvar → (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      ρ.find? j = some (.jp s.ρ' s.xs s.body) → s.xs.length = vs.length → s.Pre vs → s.Bj vs ≤ B →
      (∀ (z : FVarId) (q : String) (t : RTy), s.envD.vars[z]? = some (q, t) → env.vars[z]? = some (q, t)) →
      (∀ z ∈ s.own, ∃ q, s.envD.vars[z]? = some (q, .obj)) →
      (∀ x v, s.ρ'.find? x = some v → IVal.FirstClass v →
        ρ.find? x = some v ∧ ∃ e, s.envD.vars[x]? = some e) →
      (∀ y ∈ Yv, ∀ (q : String) (t : RTy), env.vars[y]? = some (q, t) → s.envD.vars[y]? = some (q, t)) →
      RCFragJY R Pg call Tx Yv Js env ρ (xs ++ s.own) V B (.jmp j args)
  | jp (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat)
      (d : FunDecl .impure) (k : Code .impure) (ps : List RTy) (own : List FVarId)
      (Bj : List IVal → Nat) (Pre : List IVal → Prop) :
      d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps → (∀ t ∈ ps, t = .obj) →
      (jpParams d).Nodup → (∀ z ∈ own, z ∉ jpParams d) → (∃ vs, Pre vs) →
      (∀ y ∈ Yv, y ∉ jpParams d) →
      (∀ l : String, RCFragJY R Pg call Tx Yv
        ((⟨d.fvarId, l, env, ρ, jpParams d, d.value, own, Bj, Pre⟩ : JpC) :: Js)
        { env with jps := env.jps.insert d.fvarId (l, ps) }
        ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) O V B k) →
      (∀ (names : List String) (vs : List IVal), names.length = d.params.size → Pre vs →
        RCFragJY R Pg call Tx Yv Js { env with vars := foldVars (d.params.toList.zip (names.zip ps)) env.vars }
          (bindParams ρ (jpParams d) vs) (jpParams d ++ own) [] (Bj vs) d.value) →
      RCFragJY R Pg call Tx Yv Js env ρ O V B (.jp d k)

/-! ## Embeddings -/

section
variable {R : RtCtx} {Pg : IProg} {Tx : List Nat}

/-- **The fragment with borrowed variables is in the one with join points** (no join points:
    `Js = []`, every alternative derived). -/
theorem RCFragY.toJ {Yv : List FVarId} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {B : Nat}
    {c : Code .impure} (h : RCFragY R Pg call Tx Yv env ρ O V B c) :
    RCFragJY R Pg call Tx Yv [] env ρ O V B c := by
  induction h with
  | ret env ρ V B x q w hq hx hfc =>
    exact .ret [] env ρ V B x q w hq hx hfc
  | inc env ρ O V B x N cc pp k h q hq hacc hN hm _ ih =>
    exact .inc [] env ρ O V B x N cc pp k h q hq hacc hN hm ih
  | dec env ρ O' V V' B x N cc pp o k h q hq hV' _ ih =>
    exact .dec [] env ρ O' V V' B x N cc pp o k h q hq hV' ih
  | oproj env ρ O V B d k i x q ci objs sc w' hval hty hq hx htag hw hfc hacc hyO hyV hyY _ ih =>
    exact .oproj [] env ρ O V B d k i x q ci objs sc w' hval hty hq hx htag hw hfc hacc hyO hyV hyY ih
  | cases env ρ O V B cs q ci os sc code₀ ρs Os Vs Bs hq hx hw halt hacc _ _ ih0 ih =>
    exact .cases [] env ρ O V B cs q ci os sc code₀ ρs Os Vs Bs (fun _ => []) hq hx hw halt hacc ih0
      (fun j h _ => ih j h)
  | perm env ρ O O' V B c hp _ ih =>
    exact .perm [] env ρ O O' V B c hp ih
  | ctor env ρ xs O V B d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyO hyV hyY
      hB _ ih =>
    exact .ctor [] env ρ xs O V B d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyO
      hyV hyY hB ih
  | callB env ρ xs O V V' B Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps hlen hfl
      hspec hpre hbor hV' hyO hyV hyY hB _ ih =>
    exact .callB [] env ρ xs O V V' B Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps
      hlen hfl hspec hpre hbor hV' hyO hyV hyY hB ih
  | lit env ρ O V B d k n hval hn hty hyO hyV hyY hB _ ih =>
    exact .lit [] env ρ O V B d k n hval hn hty hyO hyV hyY hB ih
  | erased env ρ O V B d k hval hty hyO hyV hyY hB _ ih =>
    exact .erased [] env ρ O V B d k hval hty hyO hyV hyY hB ih
  | ctor0 env ρ O V B d k ci args hval hty hsz h0 hc hyO hyV hyY hB _ ih =>
    exact .ctor0 [] env ρ O V B d k ci args hval hty hsz h0 hc hyO hyV hyY hB ih

/-- **The fragment with join points and borrowed calls is the one with no borrowed variables kept
    throughout** (`Yv = []`). -/
theorem RCFragJB.toJY {Js : List JpC} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {B : Nat}
    {c : Code .impure} (h : RCFragJB R Pg call Tx Js env ρ O V B c) :
    RCFragJY R Pg call Tx [] Js env ρ O V B c := by
  have hn : ∀ y : FVarId, y ∉ ([] : List FVarId) := fun _ h => by cases h
  have ha : ∀ {x : FVarId} {O V : List FVarId}, x ∈ O ∨ x ∈ V → x ∈ O ∨ x ∈ V ∨ x ∈ ([] : List FVarId) :=
    fun h => h.imp_right Or.inl
  induction h with
  | pap Js env ρ xs O V B d k f fd ps rt args vs hval hty hsig hclo hRf har hargs hxv hxo hlt hyO hyV
      hB _ ih =>
    exact .pap Js env ρ xs O V B d k f fd ps rt args vs rfl hval hty hsig hclo hRf har hargs hxv hxo hlt
      hyO hyV hB ih
  | app Js env ρ O V V' B Bf Pre Bk d k h x vh vx hval hty hqh hqx hρh hfh hρx hfx hspec hpre hV' hyO hyV
      hB _ ih =>
    exact .app Js env ρ O V V' B Bf Pre Bk d k h x vh vx rfl hval hty hqh hqx hρh hfh hρx hfx hspec hpre
      hV' hyO hyV hB ih
  | appR Js env ρ O V V' B Bf Pre Bk d k h x vh vx hval hty hqh hqx hρh hfh hρx hfx hspec hpre hV' hyO hyV
      hB _ ih =>
    exact .appR Js env ρ O V V' B Bf Pre Bk d k h x vh vx rfl hval hty hqh hqx hρh hfh hρx hfx hspec hpre
      hV' hyO hyV hB ih
  | appN Js env ρ O V V' B Bf Pre A Bk d k h args xs vh vs hval hargs hty hqh hqx hρh hfh hρx hspec hchain
      hV' hyO hyV hB _ ih =>
    exact .appN Js env ρ O V V' B Bf Pre A Bk d k h args xs vh vs rfl hval hargs hty hqh hqx hρh hfh hρx
      hspec hchain hV' hyO hyV hB ih
  | appNR Js env ρ O V V' B Bf Pre A Bk d k h args xs vh vs hval hargs hty hqh hqx hρh hfh hρx hspec hchain
      hV' hyO hyV hB _ ih =>
    exact .appNR Js env ρ O V V' B Bf Pre A Bk d k h args xs vh vs rfl hval hargs hty hqh hqx hρh hfh hρx
      hspec hchain hV' hyO hyV hB ih
  | ret Js env ρ V B x q w hq hx hfc =>
    exact .ret Js env ρ V B x q w hq hx hfc
  | inc Js env ρ O V B x N cc pp k h q hq hacc hN hm _ ih =>
    exact .inc Js env ρ O V B x N cc pp k h q hq (ha hacc) hN hm ih
  | dec Js env ρ O' V V' B x N cc pp o k h q hq hV' _ ih =>
    exact .dec Js env ρ O' V V' B x N cc pp o k h q hq hV' ih
  | oproj Js env ρ O V B d k i x q ci objs sc w' hval hty hq hx htag hw hfc hacc hyO hyV _ ih =>
    exact .oproj Js env ρ O V B d k i x q ci objs sc w' hval hty hq hx htag hw hfc (ha hacc) hyO hyV (hn _) ih
  | cases Js env ρ O V B cs q ci os sc code₀ ρs Os Vs Bs Jss hq hx hw halt hacc _ _ ih0 ih =>
    exact .cases Js env ρ O V B cs q ci os sc code₀ ρs Os Vs Bs Jss hq hx hw halt (ha hacc) ih0 ih
  | casesT Js env ρ O V B cs q ci os sc code₀ hq hx hw halt hacc _ ih0 =>
    exact .casesT Js env ρ O V B cs q ci os sc code₀ hq hx hw halt (ha hacc) ih0
  | perm Js env ρ O O' V B c hp _ ih =>
    exact .perm Js env ρ O O' V B c hp ih
  | ctor Js env ρ xs O V B d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyO hyV hB _ ih =>
    exact .ctor Js env ρ xs O V B d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyO hyV
      (hn _) hB ih
  | callB Js env ρ xs O V V' B Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps hlen hfl
      hspec hpre hbor hV' hyO hyV hB _ ih =>
    exact .callB Js env ρ xs O V V' B Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps hlen
      hfl hspec hpre (fun x hx => .inl (hbor x hx)) hV' hyO hyV (hn _) hB ih
  | callBR Js env ρ xs O V V' B Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps hlen hfl
      hspec hpre hbor hV' hyO hyV hB _ ih =>
    exact .callBR Js env ρ xs O V V' B Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps hlen
      hfl hspec hpre (fun x hx => .inl (hbor x hx)) hV' hyO hyV (hn _) hB ih
  | lit Js env ρ O V B d k n hval hn' hty hyO hyV hB _ ih =>
    exact .lit Js env ρ O V B d k n hval hn' hty hyO hyV (hn _) hB ih
  | erased Js env ρ O V B d k hval hty hyO hyV hB _ ih =>
    exact .erased Js env ρ O V B d k hval hty hyO hyV (hn _) hB ih
  | ctor0 Js env ρ O V B d k ci args hval hty hsz h0 hc hyO hyV hB _ ih =>
    exact .ctor0 Js env ρ O V B d k ci args hval hty hsz h0 hc hyO hyV (hn _) hB ih
  | slit Js env ρ O V B d k l n w hval hl hty hyO hyV _ ih =>
    exact .slit Js env ρ O V B d k l n w hval hl hty hyO hyV (hn _) ih
  | sproj Js env ρ O V B d k n off x q w ci objs sc v hval hty hw hq hx hv hn' hwid hss hacc hyO hyV _ ih =>
    exact .sproj Js env ρ O V B d k n off x q w ci objs sc v hval hty hw hq hx hv hn' hwid hss (ha hacc) hyO
      hyV (hn _) ih
  | uproj Js env ρ O V B d k n x q ci objs sc v hval hty hq hx hv hn' hacc hyO hyV _ ih =>
    exact .uproj Js env ρ O V B d k n x q ci objs sc v hval hty hq hx hv hn' (ha hacc) hyO hyV (hn _) ih
  | scases Js env ρ O V B cs q w kv code₀ ρs Os Vs Bs Jss hq hx hw halt _ _ ih0 ih =>
    exact .scases Js env ρ O V B cs q w kv code₀ ρs Os Vs Bs Jss hq hx hw halt ih0 ih
  | scasesT Js env ρ O V B cs q w kv code₀ hq hx hw halt _ ih0 =>
    exact .scasesT Js env ρ O V B cs q w kv code₀ hq hx hw halt ih0
  | jmp Js env ρ V B s j args xs vs ps hs hjp hps hlen hargs hxo hxv hρj hxl hpre hB henv hown hρ' =>
    exact .jmp Js env ρ V B s j args xs vs ps hs hjp hps hlen hargs hxo hxv hρj hxl hpre hB henv hown hρ'
      (fun y hy => by cases hy)
  | jp Js env ρ O V B d k ps own Bj Pre hps hpo hnd hown hinh _ _ ihk ihb =>
    exact .jp Js env ρ O V B d k ps own Bj Pre hps hpo hnd hown hinh (fun y hy => by cases hy) ihk ihb

/-- **The owned-only fragment with join points is in the fragment with join points and borrowed
    variables** (`Yv = []`). -/
theorem RCFragJ.toJY {Js : List JpC} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {B : Nat}
    {c : Code .impure} (h : RCFragJ R Pg call Tx Js env ρ O V B c) :
    RCFragJY R Pg call Tx [] Js env ρ O V B c :=
  h.toB.toJY

end

/-! ## The simulation -/

/-- **The counted simulation for the fragment with join points and borrowed variables**: as
    `sim_frag_cntJB`, with the borrowed variables `Yv` accessible throughout, for block lists in which
    the join points `Js` behave as their bodies when entered with `Yv` at boxes or among `Tx`. -/
theorem sim_frag_cntJY {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hret : ctx.selfRet = .obj) {R : RtCtx} [NoKinds R] {Pg : IProg} (hprog : ctx.prog = Pg)
    (hloop : ctx.loop = none) (hN : ctx.applyN = false) {Tx : List Nat} {Yv : List FVarId} {M : MemoryState} :
    ∀ {Js : List JpC} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {B : Nat} {c : Code .impure},
      RCFragJY R Pg call Tx Yv Js env ρ O V B c → ∀ Bk,
      CTripleJ ctx T call (JpsOKY R Pg M Tx Yv T call Js) (genCode env c)
        (CntPreYE R M env ρ O V Yv Tx (B + Bk))
        (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ c = .ok w) ∧ CntPostE R M Tx Bk w rv m) := by
  intro Js env ρ O V B c hc
  induction hc with
  | ret Js env ρ V B x q w hq hx hfc =>
    intro Bk
    exact CTripleJ.liftUY fun U => CTripleJ.conseq
      (sim_ret_cntYJ (U := U) (V := V) (Yv := Yv) (B := B + Bk) hret hq hx hfc)
      (fun _ _ _ _ h => h) (fun rv m h => ⟨w, ⟨1, by simp [evalCode, hx, Res.ofOption]⟩, U,
        h.budget (by omega)⟩)
  | inc Js env ρ O V B x N cc pp k h q hq hacc hN hm _ ih =>
    intro Bk
    have e : B + Bk - N = B - N + Bk := by omega
    refine CTripleJ.liftUY fun U => sim_inc_cntYJ hT fi hinc hq hacc (by omega : N ≤ B + Bk) hm ?_
    rw [e]
    refine CTripleJ.conseq (ih Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    exact ⟨w, ⟨kf + 1, by simp only [evalCode]; exact hkf⟩, hpost⟩
  | dec Js env ρ O' V V' B x N cc pp o k h q hq hV' _ ih =>
    intro Bk
    have e : B + Bk + N = B + N + Bk := by omega
    refine CTripleJ.liftUY fun U => sim_dec_cntYJ hT8 hT hT16 hTp fi hdec hfree (V := V) hq hV' ?_
    rw [e]
    refine CTripleJ.conseq (ih Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    exact ⟨w, ⟨kf + 1, by simp only [evalCode]; exact hkf⟩, hpost⟩
  | oproj Js env ρ O V B d k i x q ci objs sc w' hval hty hq hx htag hw hfc hacc hyO hyV hyY _ ih =>
    intro Bk
    refine CTripleJ.liftUY fun U => sim_oproj_cntYJ hTp hval hty hq hx htag hw hfc hacc hyO hyV hyY fun r =>
      CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok w' := by
      rw [hval]; simp [evalLet, hx, hw, Res.ofOption]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl]
    exact hk'
  | cases Js env ρ O V B cs q ci os sc code₀ ρs Os Vs Bs Jss hq hx hw halt hacc _ _ ih0 ih =>
    intro Bk
    refine CTripleJ.liftUY fun U => sim_cases_cntYJ hT8 hq hx hw halt hacc fun j hj => ?_
    by_cases hj0 : cs.alts[j].getCode = code₀
    · rw [hj0]
      refine CTripleJ.conseq (CTripleJ.frameStatic (code₀ = code₀) (ih0 Bk))
        (fun _ _ _ _ h => ⟨⟨U, h.1⟩, h.2⟩) ?_
      rintro rv m ⟨⟨w, ⟨kf, hkf⟩, hpost⟩, -⟩
      exact ⟨w, ⟨kf + 1, by simp [evalCode, hx, tagOf, halt, hkf]⟩, hpost⟩
    · by_cases hdt : deadTail cs.alts[j].getCode = true
      · exact CTripleJ.conseq (ctripleJ_deadTail env _ hdt) (fun _ _ _ _ h => hj0 h.2) (fun _ _ h => h)
      · exact CTripleJ.conseq (CTripleJ.falsePre (ih j hj (by simpa using hdt) 0) _)
          (fun _ _ _ _ h => hj0 h.2) (fun _ _ h => h)
  | casesT Js env ρ O V B cs q ci os sc code₀ hq hx hw halt hacc _ ih0 =>
    intro Bk
    refine CTripleJ.liftUY fun U => sim_cases_cntYJ hT8 hq hx hw halt hacc fun j hj => ?_
    by_cases hj0 : cs.alts[j].getCode = code₀
    · rw [hj0]
      refine CTripleJ.conseq (CTripleJ.frameStatic (code₀ = code₀) (ih0 Bk))
        (fun _ _ _ _ h => ⟨⟨U, h.1⟩, h.2⟩) ?_
      rintro rv m ⟨⟨w, ⟨kf, hkf⟩, hpost⟩, -⟩
      exact ⟨w, ⟨kf + 1, by simp [evalCode, hx, tagOf, halt, hkf]⟩, hpost⟩
    · exact CTripleJ.conseq (CTripleJ.of_CTriple (genCode_struct _ env _))
        (fun _ _ _ _ h => hj0 h.2) (fun _ _ h => h)
  | perm Js env ρ O O' V B c hp _ ih =>
    intro Bk
    exact CTripleJ.conseq (ih Bk) (fun _ _ _ _ ⟨U, h⟩ => ⟨U, h.perm hp⟩) (fun _ _ h => h)
  | ctor Js env ρ xs O V B d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyO hyV
      hyY hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.liftUY fun U => sim_ctor_cntYJ hcall hval hty hargs hxv hxo hsz htag hsz256 hpos hus
      hss hyO hyV hyY (by omega : 1 ≤ B + Bk) fun r => ?_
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
  | pap Js env ρ xs O V B d k f fd ps rt args vs hY hval hty hsig hclo hRf har hargs hxv hxo hlt hyO hyV
      hB _ ih =>
    subst hY
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.conseq (P := CntPreE R M env ρ (xs ++ O) V Tx (B + Bk)) ?_
      (fun _ _ _ _ h => by obtain ⟨U, h, -⟩ := h; exact ⟨U, h⟩) (fun _ _ h => h)
    refine CTripleJ.liftU fun U => sim_pap_cntJ hcall hprog hval hty hsig hclo hRf har hargs hxv hxo hlt
      hyO hyV (by omega : 1 ≤ B + Bk) fun r => ?_
    rw [e]
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => by
      obtain ⟨U', h'⟩ := h; exact ⟨U', h', fun y hy => nomatch hy⟩) ?_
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
  | app Js env ρ O V V' B Bf Pre Bk d k h x vh vx hY hval hty hqh hqx hρh hfh hρx hfx hspec hpre hV' hyO hyV
      hB _ ih =>
    subst hY
    intro Bk'
    refine CTripleJ.conseq (P := CntPreE R M env ρ (h :: x :: O) V Tx (B + Bk')) ?_
      (fun _ _ _ _ h => by obtain ⟨U, h, -⟩ := h; exact ⟨U, h⟩) (fun _ _ h => h)
    refine CTripleJ.liftU fun U => CTripleJ.conseq (sim_app_cntJ (U := U) (V := V) (Bk := Bk + Bk')
      (Qw := fun w rv m => ∃ w', (∃ kf, evalCode Pg kf ((d.fvarId, w) :: ρ) k = .ok w') ∧
        CntPostE R M Tx Bk' w' rv m) hN hval hty hqh hqx hρh hfh hρx hfx hspec hpre hV' hyO hyV
      (by omega) fun r w hfc => CTripleJ.conseq (ih r w hfc Bk') (fun _ _ _ _ h => by
        obtain ⟨U', h'⟩ := h; exact ⟨U', h', fun y hy => nomatch hy⟩) (fun _ _ h => h))
      (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kn, hkn⟩, w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, List.mapM_cons, List.mapM_nil, argVal, hρx, hρh, Res.bind_ok]
      exact applyVal_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | appR Js env ρ O V V' B Bf Pre Bk d k h x vh vx hY hval hty hqh hqx hρh hfh hρx hfx hspec hpre hV' hyO hyV
      hB _ ih =>
    subst hY
    intro Bk'
    refine CTripleJ.conseq (P := CntPreE R M env ρ (h :: x :: O) V Tx (B + Bk')) ?_
      (fun _ _ _ _ h => by obtain ⟨U, h, -⟩ := h; exact ⟨U, h⟩) (fun _ _ h => h)
    refine CTripleJ.liftU fun U => CTripleJ.conseq (sim_app_cntJR (U := U) (V := V) (Bk := Bk + Bk')
      (Qw := fun w rv m => ∃ w', (∃ kf, evalCode Pg kf ((d.fvarId, w) :: ρ) k = .ok w') ∧
        CntPostE R M Tx Bk' w' rv m) hN hval hty hqh hqx hρh hfh hρx hfx hspec hpre hV' hyO hyV
      (by omega) (fun r => CTripleJ.of_CTriple (genCode_struct _ _ k))
      fun r w hfc hcd => CTripleJ.conseq (ih r w hfc hcd Bk') (fun _ _ _ _ h => by
        obtain ⟨U', h'⟩ := h; exact ⟨U', h', fun y hy => nomatch hy⟩) (fun _ _ h => h))
      (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kn, hkn⟩, w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, List.mapM_cons, List.mapM_nil, argVal, hρx, hρh, Res.bind_ok]
      exact applyVal_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | appN Js env ρ O V V' B Bf Pre A Bk d k h args xs vh vs hY hval hargs hty hqh hqx hρh hfh hρx hspec hchain
      hV' hyO hyV hB _ ih =>
    subst hY
    intro Bk'
    refine CTripleJ.conseq (P := CntPreE R M env ρ (h :: (xs ++ O)) V Tx (B + Bk')) ?_
      (fun _ _ _ _ h => by obtain ⟨U, h, -⟩ := h; exact ⟨U, h⟩) (fun _ _ h => h)
    refine CTripleJ.liftU fun U => CTripleJ.conseq (sim_appN_cntJ (U := U) (V := V) (Bk := Bk + Bk')
      (Qw := fun w rv m => ∃ w', (∃ kf, evalCode Pg kf ((d.fvarId, w) :: ρ) k = .ok w') ∧
        CntPostE R M Tx Bk' w' rv m) hN hval hargs hty hqh hqx hρh hfh hρx hspec hchain hV' hyO hyV
      (by omega) fun r w hfc => CTripleJ.conseq (ih r w hfc Bk') (fun _ _ _ _ h => by
        obtain ⟨U', h'⟩ := h; exact ⟨U', h', fun y hy => nomatch hy⟩) (fun _ _ h => h))
      (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kn, hkn⟩, w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hρx, hρh, Res.bind_ok]
      exact applyVal_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | appNR Js env ρ O V V' B Bf Pre A Bk d k h args xs vh vs hY hval hargs hty hqh hqx hρh hfh hρx hspec hchain
      hV' hyO hyV hB _ ih =>
    subst hY
    intro Bk'
    refine CTripleJ.conseq (P := CntPreE R M env ρ (h :: (xs ++ O)) V Tx (B + Bk')) ?_
      (fun _ _ _ _ h => by obtain ⟨U, h, -⟩ := h; exact ⟨U, h⟩) (fun _ _ h => h)
    refine CTripleJ.liftU fun U => CTripleJ.conseq (sim_appN_cntJR (U := U) (V := V) (Bk := Bk + Bk')
      (Qw := fun w rv m => ∃ w', (∃ kf, evalCode Pg kf ((d.fvarId, w) :: ρ) k = .ok w') ∧
        CntPostE R M Tx Bk' w' rv m) hN hval hargs hty hqh hqx hρh hfh hρx hspec hchain hV' hyO hyV
      (by omega) (fun r => CTripleJ.of_CTriple (genCode_struct _ _ k))
      fun r w hfc hcd => CTripleJ.conseq (ih r w hfc hcd Bk') (fun _ _ _ _ h => by
        obtain ⟨U', h'⟩ := h; exact ⟨U', h', fun y hy => nomatch hy⟩) (fun _ _ h => h))
      (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kn, hkn⟩, w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hρx, hρh, Res.bind_ok]
      exact applyVal_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | callB Js env ρ xs O V V' B Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps hlen hfl
      hspec hpre hbor hV' hyO hyV hyY hB _ ih =>
    intro Bk'
    refine CTripleJ.liftUY fun U => CTripleJ.conseq (sim_callB_cntYJ (U := U) (V := V) (Bk := Bk + Bk')
      (Qw := fun w rv m => ∃ w', (∃ kf, evalCode Pg kf ((d.fvarId, w) :: ρ) k = .ok w') ∧
        CntPostE R M Tx Bk' w' rv m) hprog hloop hval hty hargs hxv hxo hsig hps hlen hfl hspec hpre
      hbor hyY hV' hyO hyV (by omega) fun r w hfc => ih r w hfc Bk') (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kn, hkn⟩, w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hxv, Res.bind_ok]
      exact callDecl_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | callBR Js env ρ xs O V V' B Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps hlen hfl
      hspec hpre hbor hV' hyO hyV hyY hB _ ih =>
    intro Bk'
    refine CTripleJ.liftUY fun U => CTripleJ.conseq (sim_callB_cntYJR (U := U) (V := V) (Bk := Bk + Bk')
      (Qw := fun w rv m => ∃ w', (∃ kf, evalCode Pg kf ((d.fvarId, w) :: ρ) k = .ok w') ∧
        CntPostE R M Tx Bk' w' rv m) hprog hloop hval hty hargs hxv hxo hsig hps hlen hfl hspec hpre
      hbor hyY hV' hyO hyV (by omega) (fun r => CTripleJ.of_CTriple (genCode_struct _ _ k))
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
  | lit Js env ρ O V B d k n hval hn hty hyO hyV hyY hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.liftUY fun U => sim_boxLet_cntYJ (v := .num n) hn
      (fun i a h h' => by rw [hval] at h'; cases h') (fun f a h h' => by rw [hval] at h'; cases h')
      (by rw [hval]; exact genLet_lit_box hn) (fun m => rv_box hn) hty hyO hyV hyY (by omega) fun r => ?_
    rw [e]
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok (.num n) := by rw [hval]; simp [evalLet, litVal]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | erased Js env ρ O V B d k hval hty hyO hyV hyY hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.liftUY fun U => sim_boxLet_cntYJ (v := .erased) (kb := 0) (by decide)
      (fun i a h h' => by rw [hval] at h'; cases h') (fun f a h h' => by rw [hval] at h'; cases h')
      (by rw [hval]; exact genLet_erased_box) rv_erased_box hty hyO hyV hyY (by omega) fun r => ?_
    rw [e]
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok .erased := by rw [hval]; simp [evalLet]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | ctor0 Js env ρ O V B d k ci args hval hty hsz h0 hc hyO hyV hyY hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.liftUY fun U => sim_ctor0_cntYJ hval hty hsz h0 hc hyO hyV hyY (by omega : 1 ≤ B + Bk)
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
  | slit Js env ρ O V B d k l n w hval hl hty hyO hyV hyY _ ih =>
    intro Bk
    refine CTripleJ.liftUY fun U => sim_slit_cntYJ hval hl hty hyO hyV hyY fun r => ?_
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kf + 2, ?_⟩, hpost⟩
    have hl' : evalLet Pg (kf + 1) ρ d.value = .ok (.num n) := by
      rw [hval]; simp [evalLet, (litUInt_spec hl).2]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl', Res.bind_ok]
    exact hk'
  | sproj Js env ρ O V B d k n off x q w ci objs sc v hval hty hw hq hx hv hn hwid hss hacc hyO hyV
      hyY _ ih =>
    intro Bk
    obtain ⟨sgw, hTw⟩ : ∃ sgw, (T (.i w)).val = .integerType ⟨w, sgw⟩ := by
      rcases hw with rfl | rfl | rfl | rfl
      · exact ⟨_, hT8⟩
      · exact ⟨_, hT16⟩
      · exact ⟨_, hT⟩
      · exact ⟨_, hT64⟩
    refine CTripleJ.liftUY fun U => sim_sproj_cntYJ hTw hw hval hty
      hq hx hv hn hwid hss hacc hyO hyV hyY fun r => ?_
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kf + 2, ?_⟩, hpost⟩
    have hl' : evalLet Pg (kf + 1) ρ d.value = .ok (.num v) := by
      rw [hval]
      cases hf : sc.find? (·.1 == n + off) with
      | none => rw [hf] at hv; cases hv
      | some e =>
        rw [hf] at hv
        simp only [Option.map_some, Option.some.injEq] at hv
        simp [evalLet, scalarAt, hx, hf, hv, Res.ofOption]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl', Res.bind_ok]
    exact hk'
  | uproj Js env ρ O V B d k n x q ci objs sc v hval hty hq hx hv hn hacc hyO hyV hyY _ ih =>
    intro Bk
    refine CTripleJ.liftUY fun U => sim_uproj_cntYJ hT64 hval hty hq hx hv hn hacc hyO hyV hyY
      fun r => ?_
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kf + 2, ?_⟩, hpost⟩
    have hl' : evalLet Pg (kf + 1) ρ d.value = .ok (.num v) := by
      rw [hval]
      cases hf : sc.find? (·.1 == n) with
      | none => rw [hf] at hv; cases hv
      | some e =>
        rw [hf] at hv
        simp only [Option.map_some, Option.some.injEq] at hv
        simp [evalLet, scalarAt, hx, hf, hv, Res.ofOption]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl', Res.bind_ok]
    exact hk'
  | scases Js env ρ O V B cs q w kv code₀ ρs Os Vs Bs Jss hq hx hw halt _ _ ih0 ih =>
    intro Bk
    refine CTripleJ.liftUY fun U => sim_scases_cntYJ hq hx hw halt fun j hj => ?_
    by_cases hj0 : cs.alts[j].getCode = code₀
    · rw [hj0]
      refine CTripleJ.conseq (CTripleJ.frameStatic (code₀ = code₀) (ih0 Bk))
        (fun _ _ _ _ h => ⟨⟨U, h.1⟩, h.2⟩) ?_
      rintro rv m ⟨⟨w', ⟨kf, hkf⟩, hpost⟩, -⟩
      exact ⟨w', ⟨kf + 1, by simp [evalCode, hx, tagOf, halt, hkf]⟩, hpost⟩
    · by_cases hdt : deadTail cs.alts[j].getCode = true
      · exact CTripleJ.conseq (ctripleJ_deadTail env _ hdt) (fun _ _ _ _ h => hj0 h.2) (fun _ _ h => h)
      · exact CTripleJ.conseq (CTripleJ.falsePre (ih j hj (by simpa using hdt) 0) _)
          (fun _ _ _ _ h => hj0 h.2) (fun _ _ h => h)
  | scasesT Js env ρ O V B cs q w kv code₀ hq hx hw halt _ ih0 =>
    intro Bk
    refine CTripleJ.liftUY fun U => sim_scases_cntYJ hq hx hw halt fun j hj => ?_
    by_cases hj0 : cs.alts[j].getCode = code₀
    · rw [hj0]
      refine CTripleJ.conseq (CTripleJ.frameStatic (code₀ = code₀) (ih0 Bk))
        (fun _ _ _ _ h => ⟨⟨U, h.1⟩, h.2⟩) ?_
      rintro rv m ⟨⟨w', ⟨kf, hkf⟩, hpost⟩, -⟩
      exact ⟨w', ⟨kf + 1, by simp [evalCode, hx, tagOf, halt, hkf]⟩, hpost⟩
    · exact CTripleJ.conseq (CTripleJ.of_CTriple (genCode_struct _ env _))
        (fun _ _ _ _ h => hj0 h.2) (fun _ _ h => h)
  | jmp Js env ρ V B s j args xs vs ps hs hjp hps hlen hargs hxo hxv hρj hxl hpre hB henv hown hρ' hYd =>
    intro Bk
    exact CTripleJ.liftUY fun U => sim_jmp_cntYJ hs hjp hps hlen hargs hxo hxv hρj hxl hpre hB henv hown
      hρ' hYd
  | jp Js env ρ O V B d k ps own Bj Pre hps hpo hnd hown hinh hYp _ _ ihk ihb =>
    intro Bk
    exact sim_jp_cntYJ hps hpo hnd hown hinh hYp (fun l => ihk l Bk)
      (fun names vs Bk' hn hpre => ihb names vs hn hpre Bk')

/-! ## Declarations -/

/-- **A declaration with join points and borrowed parameters under the counted heap**: as
    `compileDecl_cntY_correct`, for a body in `RCFragJY` (no join points around the body) with the
    owned parameters owned and the borrowed ones (`selF fl (declParams d)`) kept throughout. -/
theorem compileDecl_cntJY_correct {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg}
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
    {U : List CEnt} {Tx : List Nat} {B : Nat} {vs : List IVal} {fl : List Bool}
    (hF : ∀ k, RCFragJY R Pg call Tx (selF fl (declParams d)) []
      { vars := foldVars (d.params.toList.zip (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ }
      (bindParams [] (declParams d) vs) (selT fl (declParams d)) [] B body)
    {as : List Nat} (hlen : vs.length = d.params.size) (hlenA : as.length = d.params.size)
    (has : ∀ a ∈ as, a < 2 ^ 64)
    {m m₀ : MemoryState} {D : List Nat} {G : List CEnt}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (hbor : ∀ a ∈ selF fl as, a % 2 = 1 ∨ a ∈ Tx)
    (hch : CHeap U m G (selT fl as ++ Tx)) (hcl : CClosed G (selT fl as ++ Tx))
    {Bk : Nat} (hb : total G (selT fl as ++ Tx) + (B + Bk) < 2 ^ 32) (f : Nat) :
    OkOrFail (runFuncCFG T call f fn
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 :=
  compileDecl_cntY_of (B := B + Bk) hbody htys hobj hr hself hnd hc
    (fun k M => CTriple.conseq (sim_frag_cntJY (ctx := declFnCtx Pg d tys N) (M := M) hT8 hT hT16 hT64 hTp
      fi hinc hdec hfree hcall rfl rfl rfl hN (hF k) Bk) (fun bs _ _ _ h => ⟨jpsOKY_nil bs, h⟩)
      (fun _ _ h => h))
    hlen hlenA has hv hinv hgl hrel hbor hch hcl hb f

/-- **`CallSpecCB` from the declaration theorem with join points and borrowed parameters**: a
    declaration `f` with code (object parameters, distinct, no self tail call) and parameter flags
    `fl`, compiled by `compileDecl` to `fn` and called through an oracle that runs `fn`, whose body
    is in `RCFragJY` (owned parameters owned, borrowed ones kept throughout) with budget `Bf vs` for
    every input `vs` with `Pre vs`, satisfies `CallSpecCB` with the flags `fl`. -/
theorem callSpecCBY_of_declJ {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {ms ms' : ModState} {f : Name} {fd : Decl .impure}
    {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd) (hbody : fd.value = .code body)
    {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd N = .ok (fn, ms')) (hN : N = false) {fuel : Nat} {call' : CallOracle}
    (hfn : ∀ args m, call' (sym (mangle (nameStr f))) args m = runFuncCFG T call fuel fn args m)
    {fl : List Bool} (hfl : fl.length = fd.params.size)
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hF : ∀ (Tx : List Nat) (vs : List IVal), vs.length = fd.params.size →
      (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragJY R Pg call Tx (selF fl (declParams fd)) [] { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (selT fl (declParams fd)) [] (Bf vs) body) :
    CallSpecCB R Pg call' f fl Bf Pre := by
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hbor hch hcl hbud hpre => ?_⟩
  rw [hfn]
  refine (compileDecl_cntJY_correct hT8 hT hT16 hT64 hTp fi hinc hdec hfree hcall hbody htys hobj hr hself
    hnd hc hN (hF Tx vs (by omega) (firstClass_of_rel hvl hrel) hpre) (by omega) (by omega) has hv hinv hgl hrel
    hbor hch hcl hbud fuel).mono ?_
  rintro r ⟨w, ⟨kf, hev⟩, rv, hr2, U', p, hp, hplt, m₀', D', G', hv', hinv', ⟨hrw, hext⟩, hch', hcl',
    hb', -⟩
  have hrw' : RObj R m₀' w p := by
    subst hp
    have e : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hplt)
    have h0 : RObj R m₀' w (UInt64.ofNat p).toNat := hrw
    rwa [e] at h0
  refine ⟨w, ⟨kf + 1, ?_⟩, hrw'.firstClass, p, by rw [hr2, hp], hplt, U', m₀', D', G', hv', hinv',
    hext, hrw', hch', hcl', hb'⟩
  have hsz : (fd.params.size == vs.length) = true := by simp; omega
  simp only [callDecl, hd, hbody, hsz, ite_true]
  exact hev

/-! ## The knot -/

/-- **The knot for a recursive declaration with join points and borrowed parameters**: a
    declaration `f` with code (object parameters, distinct, no self tail call), compiled by
    `compileDecl` to `fn`, listed in `fns` with its fuel, whose body is in `RCFragJY` with budget
    `Bf vs` for every input `vs` with `Pre vs` and every oracle that satisfies `f`'s specification
    (so the derivation may call `f`), satisfies its specification `CallSpecCB` at every level of the
    knot. -/
theorem callSpecCBY_knotJ [OvfRt] {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {ms ms' : ModState} {f : Name} {fd : Decl .impure}
    {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd) (hbody : fd.value = .code body)
    {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd N = .ok (fn, ms')) (hN : N = false) {fuel : Nat}
    (fns : List (ByteArray × Nat × MFunc))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr f))) = some (sym (mangle (nameStr f)), fuel, fn))
    (hn1 : sym (mangle (nameStr f)) ≠ sym "pg_inc") (hn2 : sym (mangle (nameStr f)) ≠ sym "pg_dec")
    (hn3 : sym (mangle (nameStr f)) ≠ sym "pg_free") (hn4 : sym (mangle (nameStr f)) ≠ sym "pg_alloc")
    {fl : List Bool} (hfl : fl.length = fd.params.size)
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hF : ∀ c : CallOracle, CallSpecCB R Pg c f fl Bf Pre →
      ∀ (Tx : List Nat) (vs : List IVal),
      vs.length = fd.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragJY R Pg c Tx (selF fl (declParams fd)) [] { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (selT fl (declParams fd)) [] (Bf vs) body) :
    ∀ n, CallSpecCB R Pg (knotRC T fi fns n) f fl Bf Pre := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun U G as Tx vs k m m₀ D _ _ _ _ _ _ _ _ _ _ _ _ => by
      rw [knotRC_zero_fn hn1 hn2 hn3 hn4]; exact .inl ⟨none, rfl⟩⟩
  | succ n ih =>
    obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi fns n
    exact callSpecCBY_of_declJ (call := knotRC T fi fns n) hT8 hT hT16 hT64 hTp fi hi hde hfr hal hd hbody
      htys hobj hr hself hnd hc hN (fun a m => knotRC_succ_fn hn1 hn2 hn3 hn4 hf a m) hfl (hF _ ih)

/-- **A recursive declaration with join points and borrowed parameters, at every level of the
    knot**: the function that `compileDecl` emits, run with level `n` of the knot (its recursive
    calls answered by level `n - 1`, the runtime functions by level `n` itself), returns an address
    related to the λpure result holding one reference, with the counting invariant for the caller's
    references (as `compileDecl_cntJY_correct`). -/
theorem compileDecl_knotY_correctJ [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {ms ms' : ModState} {f : Name} {fd : Decl .impure}
    {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd) (hbody : fd.value = .code body)
    {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd N = .ok (fn, ms')) (hN : N = false) {fuel : Nat}
    (fns : List (ByteArray × Nat × MFunc))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr f))) = some (sym (mangle (nameStr f)), fuel, fn))
    (hn1 : sym (mangle (nameStr f)) ≠ sym "pg_inc") (hn2 : sym (mangle (nameStr f)) ≠ sym "pg_dec")
    (hn3 : sym (mangle (nameStr f)) ≠ sym "pg_free") (hn4 : sym (mangle (nameStr f)) ≠ sym "pg_alloc")
    {fl : List Bool} (hfl : fl.length = fd.params.size)
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hF : ∀ c : CallOracle, CallSpecCB R Pg c f fl Bf Pre →
      ∀ (Tx : List Nat) (vs : List IVal),
      vs.length = fd.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragJY R Pg c Tx (selF fl (declParams fd)) [] { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (selT fl (declParams fd)) [] (Bf vs) body)
    (n : Nat) {U : List CEnt} {Tx : List Nat} {vs : List IVal}
    {as : List Nat} (hlen : vs.length = fd.params.size) (hlenA : as.length = fd.params.size)
    (has : ∀ a ∈ as, a < 2 ^ 64)
    {m m₀ : MemoryState} {D : List Nat} {G : List CEnt}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (hbor : ∀ a ∈ selF fl as, a % 2 = 1 ∨ a ∈ Tx)
    (hch : CHeap U m G (selT fl as ++ Tx)) (hcl : CClosed G (selT fl as ++ Tx))
    {Bk : Nat} (hb : total G (selT fl as ++ Tx) + (Bf vs + Bk) < 2 ^ 32) (hpre : Pre vs) (f' : Nat) :
    OkOrFail (runFuncCFG T (knotRC T fi fns n) f' fn
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams fd) vs) body = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 := by
  obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi fns n
  exact compileDecl_cntJY_correct (call := knotRC T fi fns n) hT8 hT hT16 hT64 hTp fi hi hde hfr hal hbody
    htys hobj hr hself hnd hc hN
    (hF _ (callSpecCBY_knotJ hT8 hT hT16 hT64 hTp fi hd hbody htys hobj hr hself hnd hc hN fns hf hn1 hn2 hn3
      hn4 hfl hF n) Tx vs hlen (firstClass_of_rel (by omega) hrel) hpre) hlen hlenA has hv hinv hgl hrel hbor
    hch hcl hb f'

/-- A declaration of a group `gs` of (mutually) recursive declarations for the knot with join points
    and borrowed parameters: compiled by `compileDecl` to a function listed in `fns`, its symbol not
    a runtime symbol, its parameter flags `fls g`, and its body in `RCFragJY` (the borrowed
    parameters kept throughout) with budget `Bf g vs` for every input `vs` with `Pre g vs` and every
    oracle that satisfies the specifications of the whole group. -/
def KnotDeclYJ (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (N : Bool)
    (fns : List (ByteArray × Nat × MFunc)) (gs : List Name) (fls : Name → List Bool)
    (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop) (g : Name) : Prop :=
  ∃ (fd : Decl .impure) (fn : MFunc) (body : Code .impure) (tys : List RTy) (ms ms' : ModState)
    (fuel : Nat),
    Pg.decl? g = some fd ∧ fd.value = .code body ∧
    fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys ∧ (∀ t ∈ tys, t = .obj) ∧
    rtyOf fd.type = .ok .obj ∧ hasSelfTail fd.name body = false ∧ (declParams fd).Nodup ∧
    Compiler.compileDecl Pg ms fd N = .ok (fn, ms') ∧
    fns.find? (fun q => q.1 == sym (mangle (nameStr g))) = some (sym (mangle (nameStr g)), fuel, fn) ∧
    sym (mangle (nameStr g)) ≠ sym "pg_inc" ∧ sym (mangle (nameStr g)) ≠ sym "pg_dec" ∧
    sym (mangle (nameStr g)) ≠ sym "pg_free" ∧ sym (mangle (nameStr g)) ≠ sym "pg_alloc" ∧
    (fls g).length = fd.params.size ∧
    ∀ c : CallOracle, (∀ g' ∈ gs, CallSpecCB R Pg c g' (fls g') (Bf g') (Pre g')) →
      ∀ (Tx : List Nat) (vs : List IVal), vs.length = fd.params.size →
        (∀ v ∈ vs, IVal.FirstClass v) → Pre g vs → ∀ k,
        RCFragJY R Pg c Tx (selF (fls g) (declParams fd)) [] { vars := foldVars (fd.params.toList.zip
          (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
          (bindParams [] (declParams fd) vs) (selT (fls g) (declParams fd)) [] (Bf g vs) body

/-- **The knot for a group of mutually recursive declarations with join points and borrowed
    parameters**: every declaration of the group satisfies its specification at every level of the
    knot. -/
theorem callSpecCBY_knot_groupJ [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} (fns : List (ByteArray × Nat × MFunc)) (gs : List Name)
    (fls : Name → List Bool) (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop)
    (hN : N = false) (hK : ∀ g ∈ gs, KnotDeclYJ T R Pg N fns gs fls Bf Pre g) :
    ∀ n, ∀ g ∈ gs, CallSpecCB R Pg (knotRC T fi fns n) g (fls g) (Bf g) (Pre g) := by
  intro n
  induction n with
  | zero =>
    intro g hg
    obtain ⟨fd, fn, body, tys, ms, ms', fuel, -, -, -, -, -, -, -, -, -, hn1, hn2, hn3, hn4, -, -⟩ :=
      hK g hg
    exact ⟨fun U G as Tx vs k m m₀ D _ _ _ _ _ _ _ _ _ _ _ _ => by
      rw [knotRC_zero_fn hn1 hn2 hn3 hn4]; exact .inl ⟨none, rfl⟩⟩
  | succ n ih =>
    intro g hg
    obtain ⟨fd, fn, body, tys, ms, ms', fuel, hd, hbody, htys, hobj, hr, hself, hnd, hc, hf, hn1, hn2,
      hn3, hn4, har, hF⟩ := hK g hg
    obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi fns n
    exact callSpecCBY_of_declJ (call := knotRC T fi fns n) hT8 hT hT16 hT64 hTp fi hi hde hfr hal hd hbody
      htys hobj hr hself hnd hc hN (fun a m => knotRC_succ_fn hn1 hn2 hn3 hn4 hf a m) har (hF _ ih)

/-- **A group declaration of the Y-model is one of the J-Y model** (`RCFragY.toJ`). -/
theorem KnotDeclY.toJ {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {N : Bool}
    {fns : List (ByteArray × Nat × MFunc)} {gs : List Name} {fls : Name → List Bool}
    {Bf : Name → List IVal → Nat} {Pre : Name → List IVal → Prop} {g : Name}
    (h : KnotDeclY T R Pg N fns gs fls Bf Pre g) : KnotDeclYJ T R Pg N fns gs fls Bf Pre g := by
  obtain ⟨fd, fn, body, tys, ms, ms', fuel, hd, hbody, htys, hobj, hr, hself, hnd, hc, hf, hn1, hn2,
    hn3, hn4, har, hF⟩ := h
  exact ⟨fd, fn, body, tys, ms, ms', fuel, hd, hbody, htys, hobj, hr, hself, hnd, hc, hf, hn1, hn2,
    hn3, hn4, har, fun c hc Tx vs hl hfc hpre k => (hF c hc Tx vs hl hfc hpre k).toJ⟩

/-! ## The owned-only derivations with all parameters owned -/

/-- **The owned-only knot hypothesis gives the J-Y one with all parameters owned** (`RCFragL` through
    `RCFragB` and `RCFragJB`, with no borrowed variables). -/
theorem knotHF_toYJ {R : RtCtx} {Pg : IProg} {f : Name} {fd : Decl .impure} {body : Code .impure}
    {tys : List RTy} {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hF : ∀ c : CallOracle, CallSpecC R Pg c f fd.params.size Bf Pre →
      ∀ (Tx : List Nat) (vs : List IVal),
      vs.length = fd.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragL R Pg c Tx { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (declParams fd) [] (Bf vs) body) :
    ∀ c : CallOracle, CallSpecCB R Pg c f (List.replicate fd.params.size true) Bf Pre →
      ∀ (Tx : List Nat) (vs : List IVal),
      vs.length = fd.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragJY R Pg c Tx (selF (List.replicate fd.params.size true) (declParams fd)) []
        { vars := foldVars (fd.params.toList.zip
          (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (selT (List.replicate fd.params.size true) (declParams fd))
        [] (Bf vs) body := by
  intro c hc Tx vs hl hfc hpre k
  rw [selT_replicate' (declParams_length fd), selF_replicate]
  exact (hF c hc.toC Tx vs hl hfc hpre k).toB.toJ.toJY

/-- **The owned-only group hypothesis with join points gives the J-Y one with all parameters owned.** -/
theorem KnotDeclJ.toYJ {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {N : Bool}
    {fns : List (ByteArray × Nat × MFunc)} {gs : List Name} {ar : Name → Nat}
    {Bf : Name → List IVal → Nat} {Pre : Name → List IVal → Prop} {g : Name}
    (h : KnotDeclJ T R Pg N fns gs ar Bf Pre g) :
    KnotDeclYJ T R Pg N fns gs (fun g => List.replicate (ar g) true) Bf Pre g := by
  obtain ⟨fd, fn, body, tys, ms, ms', fuel, hd, hbody, htys, hobj, hr, hself, hnd, hc, hf, hn1, hn2,
    hn3, hn4, har, hF⟩ := h
  refine ⟨fd, fn, body, tys, ms, ms', fuel, hd, hbody, htys, hobj, hr, hself, hnd, hc, hf, hn1, hn2,
    hn3, hn4, by simp [har], fun c hc Tx vs hl hfc hpre k => ?_⟩
  have e : List.replicate (ar g) true = List.replicate fd.params.size true := by rw [har]
  show RCFragJY R Pg c Tx (selF (List.replicate (ar g) true) (declParams fd)) [] _ _
    (selT (List.replicate (ar g) true) (declParams fd)) [] _ body
  rw [e, selT_replicate' (declParams_length fd), selF_replicate]
  exact RCFragJ.toJY (hF c (fun g' hg' => (hc g' hg').toC) Tx vs hl hfc hpre k)

end PureVeir.Proof
