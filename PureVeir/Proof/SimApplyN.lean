module

public import PureVeir.Proof.SimChain
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Closures by one call: `pg_apply_w<k>`

Under `FnCtx.applyN`, `let x := fvar f #[a₁, …, aₖ]` (`k ≥ 1`) is emitted as the argument
registers and one call `pg_apply_w<k>(c, x₁, …, xₖ)` (`genFvarN`). `ApplyNSpec R Pg call n`: the
oracle at `@"pg_apply_w<k>"`, on a pointer realising `v` and `k` pointers realising `vs`, fails or
returns one pointer realising `applyVal Pg (n + 1) v vs`, when the chain of `v` on `vs` consists of
partial applications with fewer arguments than their arities (`ChainOK`, the control-flow simulation development).

`sim_fvarN`: the simulation of the `let` under `ApplyNSpec` below the fuel, as `sim_fvar` for the
chain of `pg_apply_1`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- Pointers `xs` realising the values `vs`, one each. -/
def RObjs (R : RtCtx) (m : MemoryState) : List IVal → List Pointer → Prop
  | [], [] => True
  | v :: vs, x :: xs => RObj R m v x.address.toNat ∧ RObjs R m vs xs
  | _, _ => False

theorem RObjs.length {R : RtCtx} {m : MemoryState} :
    ∀ {vs : List IVal} {xs : List Pointer}, RObjs R m vs xs → vs.length = xs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [RObjs.length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem RObjs.concat {R : RtCtx} {m : MemoryState} {v : IVal} {x : Pointer}
    (hv : RObj R m v x.address.toNat) :
    ∀ {vs : List IVal} {xs : List Pointer}, RObjs R m vs xs → RObjs R m (vs ++ [v]) (xs ++ [x])
  | [], [], _ => ⟨hv, trivial⟩
  | _ :: _, _ :: _, h => ⟨h.1, RObjs.concat hv h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem RObjs.getElem {R : RtCtx} {m : MemoryState} :
    ∀ {vs : List IVal} {xs : List Pointer}, RObjs R m vs xs →
      ∀ k (h1 : k < vs.length) (h2 : k < xs.length), RObj R m vs[k] xs[k].address.toNat
  | [], [], _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _ :: _, _ :: _, h, 0, _, _ => h.1
  | _ :: _, _ :: _, h, k + 1, h1, h2 => RObjs.getElem h.2 k (by simpa using h1) (by simpa using h2)
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

/-- The runtime values of the arguments of `pg_apply_w<k>`: the closure, then the arguments. -/
def applyNArgs (c : Pointer) (xs : List Pointer) : Array RuntimeValue :=
  ((c :: xs).map fun p => RuntimeValue.addr (.val p)).toArray

/-- The specification of the oracle at `@"pg_apply_w<k>"` at fuel `n`. -/
def ApplyNSpec (R : RtCtx) (Pg : IProg) (call : CallOracle) (n : Nat) : Prop :=
  ∀ (m : MemoryState) (v : IVal) (vs : List IVal) (w : IVal) (c : Pointer) (xs : List Pointer),
    HeapInv m → RObj R m v c.address.toNat →
    RObjs R m vs xs → vs ≠ [] →
    ChainOK Pg v vs → applyVal Pg (n + 1) v vs = .ok w →
    OkOrFail (call (sym (applyWrapName vs.length)) (applyNArgs c xs) m)
      fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 .obj w rv

theorem genLet_fvarN {ctx : FnCtx} (hN : ctx.applyN = true) (env : Compiler.Env) (f : FVarId)
    (args : Array (Arg .impure)) :
    genLet env (.fvar f args) .obj ctx = genFvarN env f args .obj ctx := by
  simp only [genLet, genFvar, hN, ite_true]

/-- Register reads of names made before `n` are kept by registers that agree below `n`. -/
theorem mapM_regs_agree {n : Nat} {regs regs' : Regs} (h : AgreeBelow n regs regs') :
    ∀ (xs : List MArg), (∀ a ∈ xs, OldName n a.1) →
      xs.mapM (fun a => regs' a.1) = xs.mapM (fun a => regs a.1)
  | [], _ => rfl
  | a :: xs, hx => by
    simp only [List.mapM_cons]
    rw [h a.1 (hx a (List.mem_cons_self ..)),
      mapM_regs_agree h xs fun b hb => hx b (List.mem_cons_of_mem _ hb)]

/-- The invariant of the argument loop of `genFvarN`: the arguments `as` are left, the
    registers named in `xs` hold the closure `C` and pointers `ps` realising the values `done`
    of the arguments already handled, in the memory `m₀` of the `let`. -/
def ApArgsInv (R : RtCtx) (ρ : IEnv) (env : Compiler.Env) (vs : List IVal) (n₀ : Nat)
    (regs₀ : Regs) (m₀ : MemoryState) (C : Pointer) (as : List (Arg .impure)) (xs : Array MArg) :
    Nat → Regs → MemoryState → Prop :=
  fun n regs m => m = m₀ ∧ n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧ VarState R m₀ env ρ regs₀ ∧
    NamesBelow env n₀ ∧ RhoFC ρ ∧ (∀ a ∈ xs.toList, OldName n a.1) ∧
    ∃ (ps : List Pointer) (done rest : List IVal),
      xs.toList.mapM (fun a => regs a.1) = some ((C :: ps).map fun p => RuntimeValue.addr (.val p)) ∧
      RObjs R m₀ done ps ∧
      as.mapM (argVal ρ) = .ok rest ∧ done ++ rest = vs

theorem mapM_push_some {regs : Regs} {xs : Array MArg} {s : String} {t : MTy}
    {l : List RuntimeValue} {rv : RuntimeValue}
    (h : xs.toList.mapM (fun a => regs a.1) = some l) (hs : regs s = some rv) :
    (xs.push (s, t)).toList.mapM (fun a => regs a.1) = some (l ++ [rv]) := by
  rw [Array.toList_push, List.mapM_append, h]
  simp [hs]

theorem sim_apargs {R : RtCtx} {ρ : IEnv} {env : Compiler.Env} {vs : List IVal} {n₀ : Nat}
    {regs₀ : Regs} {m₀ : MemoryState} {C : Pointer} (X : Prop) :
    ∀ (as : List (Arg .impure)) (xs : Array MArg), (∀ a ∈ as, ObjArg env a) →
    Triple ctx T call (forIn as xs (applyArgStep env))
      (fun n regs m => ApArgsInv R ρ env vs n₀ regs₀ m₀ C as xs n regs m ∧ X)
      (fun xs' n regs m => ApArgsInv R ρ env vs n₀ regs₀ m₀ C [] xs' n regs m ∧ X)
  | [], xs, _ => by
    simp only [List.forIn_nil]
    exact Triple.pure xs (fun xs' n regs m => ApArgsInv R ρ env vs n₀ regs₀ m₀ C [] xs' n regs m ∧ X)
  | a :: as, xs, hargs => by
    simp only [List.forIn_cons, applyArgStep, bind_assoc, pure_bind]
    refine Triple.conseq (Triple.bind (argAs_spec (hargs a (List.mem_cons_self ..))
      (fun x n regs m => ApArgsInv R ρ env vs n₀ regs₀ m₀ C as (xs.push (x, .ptr)) n regs m ∧ X)) fun x =>
        sim_apargs X as (xs.push (x, .ptr)) fun b hb => hargs b (List.mem_cons_of_mem _ hb)) ?_
      (fun _ _ _ _ h => h)
    rintro n regs m ⟨⟨rfl, hn₀, hag, hvs0, hnb, hfc, hold, ps, done, rest, hmap, hdone, hrest, happ⟩, hX⟩
    simp only [List.mapM_cons] at hrest
    cases hxa : argVal ρ a with
    | stuck => rw [hxa] at hrest; cases hrest
    | timeout => rw [hxa] at hrest; cases hrest
    | ok xv =>
    rw [hxa] at hrest
    cases hrest' : as.mapM (argVal ρ) with
    | stuck => rw [hrest'] at hrest; cases hrest
    | timeout => rw [hrest'] at hrest; cases hrest
    | ok rest' =>
    rw [hrest'] at hrest; cases hrest
    constructor
    · intro y hy s hs
      subst hy
      have hyv : ρ.find? y = some xv := argVal_fvar hxa
      obtain ⟨s', t', rx, hs', hrx, hrelx⟩ := hvs0 y _ hyv (hfc y _ hyv)
      rw [hs] at hs'; cases hs'
      obtain ⟨Xp, rfl⟩ := rv_obj_addr hrelx
      have hsold : OldName n₀ s := hnb y s .obj hs
      have hrs : regs s = some (.addr (.val Xp)) := by rw [hag s hsold]; exact hrx
      refine ⟨⟨rfl, hn₀, hag, hvs0, hnb, hfc, ?_, ps ++ [Xp], done ++ [xv], rest', ?_, ?_, hrest', ?_⟩, hX⟩
      · intro b hb
        rw [Array.toList_push, List.mem_append] at hb
        rcases hb with hb | hb
        · exact hold b hb
        · simp at hb; subst hb; exact hsold.mono hn₀
      · rw [mapM_push_some hmap hrs]; simp
      · exact RObjs.concat hrelx hdone
      · simpa using happ
    · intro hnot
      have hxe : xv = .erased := by
        cases a with
        | fvar y => exact absurd rfl (hnot y)
        | erased => simpa [argVal] using hxa.symm
        | type e h => cases h
      subst hxe
      have hag2 : AgreeBelow n regs ((regs.set (nm "c" n) (cInt 64 (boxWord 0))).set (nm "v" (n + 1))
          (.addr (.val (ptrAt (boxWord 0))))) :=
        (AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _)
      refine ⟨⟨rfl, by omega, hag.trans (hag2.mono hn₀), hvs0, hnb, hfc, ?_, ps ++ [ptrAt (boxWord 0)],
        done ++ [.erased], rest', ?_, ?_, hrest', ?_⟩, hX⟩
      · intro b hb
        rw [Array.toList_push, List.mem_append] at hb
        rcases hb with hb | hb
        · exact (hold b hb).mono (by omega)
        · simp at hb; subst hb; exact oldName_new digitFree_v
      · rw [mapM_push_some (rv := .addr (.val (ptrAt (boxWord 0))))
          ((mapM_regs_agree hag2 _ hold).trans hmap) (Regs.set_same _ _ _)]
        simp
      · refine RObjs.concat ?_ hdone
        show RObj R m .erased (ptrAt (boxWord 0)).address.toNat
        rw [ptrAt_address (by decide)]; rfl
      · simpa using happ

theorem argVals_length {ρ : IEnv} {args : Array (Arg .impure)} {vs : List IVal}
    (h : argVals ρ args = .ok vs) : vs.length = args.size := by
  have key : ∀ (l : List (Arg .impure)) (vs : List IVal), l.mapM (argVal ρ) = .ok vs →
      vs.length = l.length := by
    intro l
    induction l with
    | nil => intro vs h; simp at h; cases h; rfl
    | cons a l ih =>
      intro vs h
      simp only [List.mapM_cons] at h
      cases ha : argVal ρ a with
      | stuck => rw [ha] at h; cases h
      | timeout => rw [ha] at h; cases h
      | ok x =>
        rw [ha] at h
        cases hl : l.mapM (argVal ρ) with
        | stuck => rw [hl] at h; cases h
        | timeout => rw [hl] at h; cases h
        | ok xs => rw [hl] at h; cases h; simp [ih xs hl]
  simpa using key args.toList vs h

/-- `let x := fvar f args` under `FnCtx.applyN`: one call of `pg_apply_w<k>`, under
    `ApplyNSpec` below the fuel. -/
theorem sim_fvarN {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {f : FVarId} {args : Array (Arg .impure)}
    (hN : ctx.applyN = true) (hobj : ObjVar env f) (hargs : ∀ a ∈ args.toList, ObjArg env a)
    (hap : ∀ k, k < kf → ApplyNSpec R Pg call k) :
    Triple ctx T call (genLet env (.fvar f args) .obj)
      (fun n regs m => SemPre R Pg kf ρ env (.fvar f args) w n₀ regs₀ m₀ n regs m ∧
        NamesBelow env n₀ ∧ RhoFC ρ ∧ FvarChain Pg ρ f args)
      (LetPost R n₀ regs₀ m₀ .obj w) := by
  refine Triple.of_run_eq (genLet_fvarN hN env f args) ?_
  unfold genFvarN
  refine Triple.bind_var fun ct hct => ?_
  obtain ⟨c, t⟩ := ct
  have ht := hobj c t hct; subst ht
  simp only [coerce, pure_bind]
  cases hE : args.isEmpty
  · -- one call of the wrapper
    simp only [Bool.false_eq_true, ite_false]
    -- the closure pointer and the argument values, determined by the start state
    let VS : List IVal := match argVals ρ args with | .ok vs => vs | _ => []
    let CC : Pointer := match regs₀ c with | some (.addr (.val P)) => P | _ => ptrAt 0
    let X : Prop := HeapInv m₀ ∧ evalLet Pg kf ρ (.fvar f args) = .ok w ∧ FvarChain Pg ρ f args ∧
      env.vars[f]? = some (c, .obj)
    let Q2 : Array MArg → String → Nat → Regs → MemoryState → Prop := fun xs r n regs m =>
      OkOrFail (execOp T call (.call r .ptr (applyWrapName args.size) xs.toList) (regs, m))
        fun s => LetPost R n₀ regs₀ m₀ .obj w r n s.1 s.2
    refine Triple.conseq (Triple.bind (sim_apargs (R := R) (ρ := ρ) (env := env) (n₀ := n₀)
        (regs₀ := regs₀) (m₀ := m₀) (vs := VS) (C := CC) X args.toList #[(c, .ptr)] hargs)
      fun xs => Triple.conseq (Triple.bind (Triple.fresh (p := "v") (Q2 xs)) fun r =>
        Triple.bind (Triple.emit (.call r .ptr (applyWrapName args.size) xs.toList)
          (fun _ => LetPost R n₀ regs₀ m₀ .obj w r)) fun _ =>
          Triple.pure r (LetPost R n₀ regs₀ m₀ .obj w)) ?key (fun _ _ _ _ h => h)) ?pre
      (fun _ _ _ _ h => h)
    case pre =>
      rintro n regs m ⟨⟨rfl, rfl, rfl, hvs, hinv, hsrc⟩, hnb, hfc, hch⟩
      obtain ⟨kf', vs, v, rfl, hav, hf, happ⟩ := evalLet_fvar_inv hsrc
      obtain ⟨sc, tc, rc, hsc, hrc, hrelc⟩ := hvs f _ hf (hfc f _ hf)
      rw [hct] at hsc; cases hsc
      obtain ⟨P, rfl⟩ := rv_obj_addr hrelc
      have hVS : VS = vs := by simp only [VS, hav]
      have hCC : CC = P := by simp only [CC, hrc]
      refine ⟨⟨rfl, Nat.le_refl _, AgreeBelow.refl _ _, hvs, hnb, hfc, ?_, [], [], VS, ?_, trivial,
        ?_, rfl⟩, hinv, hsrc, hch, hct⟩
      · intro a ha; simp at ha; subst ha; exact hnb f c .obj hct
      · simp [hrc, hCC]
      · rw [hVS]; exact hav
    case key =>
      rintro n regs m ⟨⟨rfl, hn₀, hag, hvs0, hnb, hfc, hold, ps, done, rest, hmap, hdone, hrest, happ⟩,
        hinv, hsrc, hch, hcv⟩
      simp only [List.mapM_nil] at hrest; cases hrest
      simp only [List.append_nil] at happ; subst happ
      obtain ⟨kf', vs, v, rfl, hav, hf, happv⟩ := evalLet_fvar_inv hsrc
      have hVS : VS = vs := by simp only [VS, hav]
      obtain ⟨sc, tc, rc, hsc, hrc, hrelc⟩ := hvs0 f _ hf (hfc f _ hf)
      rw [hcv] at hsc; cases hsc
      obtain ⟨P, rfl⟩ := rv_obj_addr hrelc
      have hCC : CC = P := by simp only [CC, hrc]
      rw [hCC] at hmap
      rw [hVS] at hdone
      obtain ⟨k, rfl⟩ : ∃ k, kf' = k + 1 := by
        cases kf' with
        | zero => simp [applyVal] at happv
        | succ k => exact ⟨k, rfl⟩
      have hlen : vs.length = args.size := argVals_length hav
      have hne : vs ≠ [] := by
        intro h0; rw [h0] at hlen
        have h0' : args.size = 0 := by simp at hlen; omega
        simp [Array.isEmpty, h0'] at hE
      simp only [Q2, execOp, hmap]
      have hargsv : (((P :: ps).map fun p => RuntimeValue.addr (.val p))).toArray = applyNArgs P ps := rfl
      rw [hargsv, ← hlen]
      refine (hap k (by omega) m v vs w P ps hinv hrelc hdone hne (hch v vs hf hav) happv).bind
        fun r ⟨hext', hinv', rv, hrv, hrel⟩ => ?_
      obtain ⟨m', rs⟩ := r
      simp only at hrv; subst hrv
      refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, ?_, hext', hinv', rv, Regs.set_same _ _ _, hrel⟩
      exact hag.trans (AgreeBelow.set digitFree_v (by omega) _)
  · -- no argument: the closure itself
    simp only [ite_true]
    refine Triple.conseq (Triple.pure c (LetPost R n₀ regs₀ m₀ .obj w)) ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨⟨rfl, rfl, rfl, hvs, hinv, hsrc⟩, hnb, hfc, -⟩
    obtain ⟨kf', vs, v, rfl, hav, hf, happ⟩ := evalLet_fvar_inv hsrc
    have hvs0 : vs = [] := by
      have := argVals_length hav
      simp only [Array.isEmpty_iff_size_eq_zero] at hE
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hvs0
    obtain ⟨k, rfl⟩ : ∃ k, kf' = k + 1 := by
      cases kf' with
      | zero => simp [applyVal] at happ
      | succ k => exact ⟨k, rfl⟩
    rw [applyVal_nil] at happ; cases happ
    obtain ⟨sc, tc, rc, hsc, hrc, hrelc⟩ := hvs f _ hf (hfc f _ hf)
    rw [hct] at hsc; cases hsc
    exact ⟨Nat.le_refl _, hnb f c .obj hct, AgreeBelow.refl _ _, Extends.refl _, hinv, rc, hrc, hrelc⟩

/-- The specification of the application protocol of the context: `ApplySpec` (`pg_apply_1`) or
    `ApplyNSpec` (`pg_apply_w<k>`). -/
def ApplySpecM : Bool → RtCtx → IProg → CallOracle → Nat → Prop
  | false => ApplySpec
  | true => ApplyNSpec

/-- `let x := fvar f args` under the protocol of the context. -/
theorem sim_fvarM {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {f : FVarId} {args : Array (Arg .impure)}
    (hobj : ObjVar env f) (hargs : ∀ a ∈ args.toList, ObjArg env a)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hap : ∀ k, k < kf → ApplySpecM ctx.applyN R Pg call k) :
    Triple ctx T call (genLet env (.fvar f args) .obj)
      (fun n regs m => SemPre R Pg kf ρ env (.fvar f args) w n₀ regs₀ m₀ n regs m ∧
        NamesBelow env n₀ ∧ RhoFC ρ ∧ FvarChain Pg ρ f args)
      (LetPost R n₀ regs₀ m₀ .obj w) := by
  cases hN : ctx.applyN
  · rw [hN] at hap; exact sim_fvar hN hobj hargs hRar hap
  · rw [hN] at hap; exact sim_fvarN hN hobj hargs hap

end PureVeir.Proof
