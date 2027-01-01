module

public import PureVeir.Proof.RcRet.RulesB
public import PureVeir.Proof.RcRet.Bound
public import PureVeir.Proof.RcFree.Prim
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The rules of builtins and of join points, for runs that return

The text of `RcFree/Prim.lean`. `primB f vs` is the number of bytes that the builtin `f` allocates on the values `vs`;
`PrimSpecC` says that the builtin returns when the memory has these bytes.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open PureVeir.Proof.RcBig.RcMain (numTag tagAt_numG regs_mapM_mem)
open PureVeir.Proof.RcMain (regs_mapM_var)
open PureVeir.Proof.RcMain.Free
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {Φ : List MBlock → Prop} [NumM] [LiveB] [LimB]

/-- **The bytes that the builtin `f` allocates on two numbers.** Below `2 ^ 63` a number is a box; a sum of boxes that
    does not fit is made from one word, a product from two. Comparisons allocate nothing. -/
def primNB (f : Name) (a b : Nat) : Nat :=
  let small := a < 2 ^ 63 ∧ b < 2 ^ 63
  match f with
  | ``Nat.add => if small then (if a + b < 2 ^ 63 then 0 else 64) else addB a b
  | ``Nat.sub => if small then 0 else subB a b
  | ``Nat.mul => if small then (if a * b < 2 ^ 63 then 0 else ovfB) else mulB a b
  | ``Nat.div => if small then 0 else dmB true a b
  | ``Nat.mod => if small then 0 else dmB false a b
  | ``Nat.shiftRight => if small then 0 else shrB a b
  | ``Nat.land => if small then 0 else bitB a b
  | ``Nat.lor => if small then 0 else bitB a b
  | ``Nat.xor => if small then 0 else bitB a b
  | _ => 0

/-- **The bytes that a linked primitive allocates**, of any arity. A kernel whose symbol the runtime of the module does
    not define does not return, so it has the bytes of a function that stops: `2 ^ 64`, which no memory has
    (`Room.absurd`). A runtime that defines the symbol replaces them by the bytes of its function. -/
def callB (f : Name) (ns : List Nat) : Nat :=
  match f, ns with
  | ``Nat.pow, [a, b] => powB a b
  | ``Nat.shiftLeft, [a, b] => shiftB a b
  | ``Nat.gcd, [a, b] => gcdB a b
  | ``Nat.log2, [a] => log2B a
  | _, _ => 2 ^ 64

omit [NumM] [LiveB] [LimB] in
/-- No runtime of the package defines the symbol of a kernel. -/
theorem callB_kernels : ∀ e ∈ natKernels, ∀ ns, callB e.name ns = 2 ^ 64 := by
  simp only [natKernels, natCalls, List.drop_succ_cons, List.drop_zero, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  and_intros <;> intro ns <;> rfl

/-- The number of a value. -/
def ivNum? : IVal → Option Nat
  | .num a => some a
  | _ => none

/-- The bytes that the builtin `f` allocates on values. -/
def primB (f : Name) (vs : List IVal) : Nat :=
  match natCall? f with
  | some _ => callB f (vs.filterMap ivNum?)
  | none => match vs with
    | [.num a, .num b] => primNB f a b
    | _ => 0

omit [NumM] [LiveB] [LimB] in
theorem primB_two {f : Name} (h : natCall? f = none) (a b : Nat) : primB f [.num a, .num b] = primNB f a b := by
  simp only [primB, h]

omit [NumM] [LiveB] [LimB] in
theorem primB_call {e : NatCall} (he : e ∈ natCalls) (ns : List Nat) : primB e.name (ns.map .num) = callB e.name ns := by
  simp only [primB, natCall?_mem e he, List.filterMap_map]
  congr 1
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [List.filterMap_cons, Function.comp_apply, ivNum?, ih]

/-- **The specification of a builtin under the counted heap**: as `RcMain.Free.PrimSpecC`, and the builtin returns and
    leaves the credit `c`. -/
def PrimSpecC (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (ps : List RTy) (rt : RTy) :
    Prop :=
  ∀ (U G : List CEnt) (Tk D : List Nat) (m m₀ : MemoryState) (vs : List IVal) (args : List RuntimeValue)
    (w : IVal) (c : Nat), CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → CHeap U m G Tk → CClosed G Tk →
    (rt = .obj → total G Tk + 1 < 2 ^ 32) → Room LimB.lim (primB f vs + c) m → Arena LimB.base m →
    RvListT R m₀ ps vs args →
    (∀ p : Pointer, .addr (.val p) ∈ args →
      p.address.toNat % 2 = 1 ∨ p.address.toNat ∈ Tk ++ G.flatMap CEnt.ws) →
    (∃ n, callDecl Pg n f vs = .ok w) →
    OkOrFail (call (sym (mangle (nameStr f))) args.toArray m)
      fun r => ∃ U' D' m₀' G' rv, r.2 = #[rv] ∧ CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧
        Extends m₀ m₀' ∧ Rv R m₀' rt w rv ∧ (∀ g ∈ G, g ∈ G') ∧ ResHeap U' r.1 G' Tk (total G Tk) rt rv ∧
        Room LimB.lim c r.1 ∧ Arena LimB.base r.1

/-- The state after the code of a builtin call: the invariant on a view that extends the one before
    (with the registers `regs₀` of before), and the result register `r` holds the result. The builtin took `A` bytes. -/
def PrimMid (R : RtCtx) (M : MemoryState) (env : Compiler.Env) (ρ : IEnv)
    (O V : List FVarId) (Tx : List Nat) (B : Bud) (A : Nat) (rt : RTy) (w : IVal) (n₀ : Nat) (regs₀ : Regs) :
    String → Nat → Regs → MemoryState → Prop :=
  fun r n regs m => n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ NamesBelow env n₀ ∧
    ∃ (L Bw : List Nat) (m₀ m₀' : MemoryState) (D : List Nat) (U G : List CEnt) (rv : RuntimeValue) (B₀ : Nat),
      ListRel (VarAddr env regs₀) O L ∧ ListRel (VarAddr env regs₀) V Bw ∧
      CountViewD (U.map CEnt.a) D m₀' m ∧ HeapInv m₀' ∧ VS R M env ρ regs₀ m₀ ∧
      Extends m₀ m₀' ∧ ResHeap U m G (L ++ Tx) B₀ rt rv ∧
      (B₀ + B.r < 2 ^ 32 ∧ Room LimB.lim (B.b - A) m ∧ Arena LimB.base m) ∧
      (∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ (L ++ Tx) ++ G.flatMap CEnt.ws) ∧
      regs r = some rv ∧ Rv R m₀' rt w rv

/-- **The code of a builtin call under the counted heap**: the invariant is kept, and the result
    register holds the result of the call. The object arguments are owned or borrowed variables. -/
theorem genLet_prim_spec {R : RtCtx} {Pg : IProg} {M : MemoryState} {U : List CEnt}
    {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {Tx : List Nat} {B : Bud} {f : Name}
    {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal} {ps : List RTy} {rt : RTy}
    {w : IVal} (hprog : ctx.prog = Pg) (hargs : args.toList = xs.map Arg.fvar)
    (hxt : ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hacc : ∀ x ∈ xs, ∀ q, env.vars[x]? = some (q, .obj) → x ∈ O ∨ x ∈ V)
    (hsig : PrimSig Pg f ps rt) (hspec : PrimSpecC R Pg call f ps rt) (hB : rt = .obj → 1 ≤ B.r)
    (hA : primB f vs ≤ B.b)
    (hcall : ∃ n, callDecl Pg n f vs = .ok w) (n₀ : Nat) (regs₀ : Regs) (m₁ : MemoryState) :
    Triple ctx T call (genLet env (.fap f args) rt)
      (fun n r m => (n = n₀ ∧ r = regs₀ ∧ m = m₁) ∧ CntPre R M U env ρ O V Tx B [] n₀ regs₀ m₁)
      (PrimMid R M env ρ O V Tx B (primB f vs) rt w n₀ regs₀) := by
  have hxl : xs.length = ps.length := listRel_length hxt
  have hasz : args.size = ps.length := by
    rw [← Array.length_toList, hargs, List.length_map, hxl]
  simp only [genLet]
  refine Triple.bind_det (sigOf_runF (d := default) hprog (.inr hsig)) ?_
  have hlen' : (ps.length != args.size) = false := by simp [hasz]
  simp only [hlen', Bool.false_eq_true, ite_false, coerce_self]
  rw [hargs]
  refine Triple.conseq (Triple.bind (Triple.frame (CntPre R M U env ρ O V Tx B [] n₀ regs₀ m₁)
      (argsVar_spec (n₀ := n₀) (regs₀ := regs₀) (m₁ := m₁) xs ps hxt)) fun names => ?_)
    (fun n r m h => h) (fun _ _ _ _ h => h)
  have hadd : ∀ Q : Unit → Nat → Regs → MemoryState → Prop,
      Triple ctx T call (addRef f) (Q ()) Q := fun Q => by
    unfold addRef; exact Triple.modifyMod _ Q
  refine Triple.conseq (Triple.bind (hadd _) fun _ => Triple.bind (Triple.fresh _) fun x =>
    Triple.bind (Triple.emit _ _) fun _ => Triple.pure x _) ?_ (fun _ _ _ _ h => h)
  rintro n regs m ⟨⟨rfl, rfl, rfl, hqs⟩, hnb, L, Bw, hL, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hbud, hBw⟩
  obtain ⟨rvs, hm, hrl⟩ := regs_mapM_var hvs.1 hxl hqs hxv
  have hrefs : ∀ p : Pointer, .addr (.val p) ∈ rvs →
      p.address.toNat % 2 = 1 ∨ p.address.toNat ∈ (L ++ Tx) ++ G.flatMap CEnt.ws := by
    intro p hp
    obtain ⟨x, hx, q, t, v, hq, hr, hfv, hfc⟩ := regs_mapM_mem hxl hqs hxv hm _ hp
    obtain ⟨s, t', rv, hs, hrv, hrel⟩ := hvs.1 x v hfv hfc
    rw [hq] at hs; cases hs
    rw [hr] at hrv; cases hrv
    cases t with
    | u k => simp [Rv] at hrel
    | obj =>
      have hget : ∀ a, VarAddr env regs x a → p.address.toNat = a := by
        rintro a ⟨q', hq', hr', hlt⟩
        rw [hq] at hq'; cases hq'
        rw [hr] at hr'; cases hr'
        exact UInt64.toNat_ofNat_of_lt hlt
      rcases hacc x hx q hq with hxa | hxa
      · obtain ⟨a, ha, hr'⟩ := forall₂_mem hL hxa
        rw [hget a hr']
        exact .inr (List.mem_append_left _ (List.mem_append_left _ ha))
      · obtain ⟨a, ha, hr'⟩ := forall₂_mem hV hxa
        rw [hget a hr']
        exact hBw a ha
  simp only [execOp, hm]
  refine (hspec U G (L ++ Tx) D m m₀ vs rvs w (B.b - primB f vs) hv hinv hch hcl
    (fun h => by have := hB h; have := hbud.refs; omega) (hbud.room.sub (by omega)) hbud.arena hrl hrefs
    hcall).bind fun res ⟨U', D', m₀', G', rv, hr2, hv', hinv', hext, hrel, hGG, hres, hrm, har⟩ => ?_
  obtain ⟨m', rs⟩ := res
  simp only at hr2
  subst hr2
  exact OkOrFail.ok ⟨by omega, oldName_new digitFree_v, AgreeBelow.set digitFree_v (Nat.le_refl _) _,
    hnb, L, Bw, m₀, m₀', D', U', G', rv, _, hL, hV, hv', hinv', hvs, hext, hres, ⟨hbud.refs, hrm, har⟩,
    fun p hp => (hBw p hp).imp id fun h => (List.mem_append.mp h).elim (List.mem_append_left _) fun h => by
      obtain ⟨g, hg, hgp⟩ := List.mem_flatMap.mp h
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hGG g hg, hgp⟩),
    Regs.set_same _ _ _, hrel⟩

/-- **A builtin call with an object result under the counted heap**: `let y := g xs`; the arguments
    are read, not consumed; the result is a number, owned by `y`. -/
theorem sim_primO_cntJ {R : RtCtx} {Pg : IProg} {M : MemoryState} {U : List CEnt}
    {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {Tx : List Nat} {B : Bud}
    {d : LetDecl .impure} {k : Code .impure} {f : Name} {args : Array (Arg .impure)}
    {xs : List FVarId} {vs : List IVal} {ps : List RTy} {w : IVal}
    (hprog : ctx.prog = Pg) (hloop : ctx.loop = none) (hval : d.value = .fap f args)
    (hty : rtyOf d.type = .ok .obj) (hargs : args.toList = xs.map Arg.fvar)
    (hxt : ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hacc : ∀ x ∈ xs, ∀ q, env.vars[x]? = some (q, .obj) → x ∈ O ∨ x ∈ V)
    (hsig : PrimSig Pg f ps .obj) (hspec : PrimSpecC R Pg call f ps .obj)
    (hcall : ∃ n, callDecl Pg n f vs = .ok w)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hB : (⟨1, primB f vs⟩ : Bud) ≤ B)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V Tx (B - (⟨1, primB f vs⟩ : Bud))) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ O V Tx B) Q := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f' args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hloop] at heq; exact absurd heq.2.2 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    refine CTripleJ.bind (Q' := fun _ => PrimMid R M env ρ O V Tx B (primB f vs) .obj w n₀ regs₀) (fun bs => ?_)
      fun r => ?_
    · rw [hval]
      exact Triple.conseq (genLet_prim_spec (M := M) (U := U) (O := O) (V := V) (Tx := Tx) (B := B)
        hprog hargs hxt hxv hacc hsig hspec (fun _ => hB.1) hB.2 hcall n₀ regs₀ m₁)
        (fun n r m ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, by subst h1 h2 h3; exact h4⟩) (fun _ _ _ _ h => h)
    · rw [hval]
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, hnb, L, Bw, m₀, m₀', D, U', G, rv, B₀, hO, hV, hv, hinv, hvs, hext,
        ⟨p, hbl, rfl, hch, hcl, htot⟩, hbud, hBw, hr, hrel⟩
      refine ⟨U', namesBelow_let hnb hle hold, p :: L, Bw,
        .cons ⟨r, by simp, hr, hbl⟩ (listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag),
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀', D, G, hv, hinv,
        ⟨varState_let (x := d.fvarId) hvs.1 hnb hext hag hr hrel, hvs.2.1.trans hext, hvs.2.2⟩,
        hch, hcl, ⟨?_, hbud.2.1, hbud.2.2⟩, ?_⟩
      · have h1 := hbud.1
        have h2 : 1 ≤ B.r := hB.1
        change total G (p :: (L ++ Tx)) + (B.r - 1) < 2 ^ 32
        rw [htot]; omega
      · intro q hq
        rcases hBw q hq with h1 | h1
        · exact .inl h1
        · rcases List.mem_append.mp h1 with h2 | h2
          · exact .inr (List.mem_append_left _ (List.mem_cons_of_mem _ h2))
          · exact .inr (List.mem_append_right _ h2)

/-- **A builtin call with a scalar result under the counted heap**: `y` is not a reference. -/
theorem sim_primS_cntJ {R : RtCtx} {Pg : IProg} {M : MemoryState} {U : List CEnt}
    {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {Tx : List Nat} {B : Bud} {wd : Nat}
    {d : LetDecl .impure} {k : Code .impure} {f : Name} {args : Array (Arg .impure)}
    {xs : List FVarId} {vs : List IVal} {ps : List RTy} {w : IVal}
    (hprog : ctx.prog = Pg) (hloop : ctx.loop = none) (hval : d.value = .fap f args)
    (hty : rtyOf d.type = .ok (.u wd)) (hargs : args.toList = xs.map Arg.fvar)
    (hxt : ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hacc : ∀ x ∈ xs, ∀ q, env.vars[x]? = some (q, .obj) → x ∈ O ∨ x ∈ V)
    (hsig : PrimSig Pg f ps (.u wd)) (hspec : PrimSpecC R Pg call f ps (.u wd))
    (hcall : ∃ n, callDecl Pg n f vs = .ok w)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hB : primB f vs ≤ B.b)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .u wd) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .u wd) } ((d.fvarId, w) :: ρ)
        O V Tx (B - (⟨0, primB f vs⟩ : Bud))) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ O V Tx B) Q := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f' args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hloop] at heq; exact absurd heq.2.2 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    refine CTripleJ.bind (Q' := fun _ => PrimMid R M env ρ O V Tx B (primB f vs) (.u wd) w n₀ regs₀) (fun bs => ?_)
      fun r => ?_
    · rw [hval]
      exact Triple.conseq (genLet_prim_spec (M := M) (U := U) (O := O) (V := V) (Tx := Tx) (B := B)
        hprog hargs hxt hxv hacc hsig hspec (fun h => by cases h) hB hcall n₀ regs₀ m₁)
        (fun n r m ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, by subst h1 h2 h3; exact h4⟩) (fun _ _ _ _ h => h)
    · rw [hval]
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, hnb, L, Bw, m₀, m₀', D, U', G, rv, B₀, hO, hV, hv, hinv, hvs, hext,
        ⟨hch, hcl, htot⟩, hbud, hBw, hr, hrel⟩
      exact ⟨U', namesBelow_let hnb hle hold, L, Bw,
        listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag,
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀', D, G, hv, hinv,
        ⟨varState_let (x := d.fvarId) hvs.1 hnb hext hag hr hrel,
          hvs.2.1.trans hext, hvs.2.2⟩, hch, hcl, ⟨by rw [htot]; exact hbud.1, hbud.2.1, hbud.2.2⟩, hBw⟩

/-- **`cases` on an object under the counted heap, for a value with a known tag**: as
    `sim_cases_cntJ`, for any first-class value `v` whose representation has the tag `t`. -/
theorem sim_casesG_cntJ {sg8 : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    {R : RtCtx} {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId}
    {Tx : List Nat} {B : Bud} {cs : Cases .impure} {q : String} {v : IVal} {t : Nat}
    {code₀ : Code .impure}
    (hq : env.vars[cs.discr]? = some (q, .obj)) (hx : ρ.find? cs.discr = some v)
    (hfc : IVal.FirstClass v)
    (htg : ∀ (m₀ : MemoryState) (p : Pointer), HeapInv m₀ →
      (NumM.cnt = .none → ∀ k, ¬ R.nat.At m₀ p.address.toNat k) → Rv R m₀ .obj v (.addr (.val p)) →
      TagAt m₀ p.address.toNat t)
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (halt : altForTag cs.alts.toList t = some code₀) (hacc : cs.discr ∈ O ∨ cs.discr ∈ V)
    {Q : RuntimeValue → MemoryState → Prop}
    (halts : ∀ (j : Nat) (h : j < cs.alts.size),
      CTripleJ ctx T call Φ (genCode env cs.alts[j].getCode)
        (fun bs n regs m => CntPre R M U env ρ O V Tx B bs n regs m ∧ cs.alts[j].getCode = code₀) Q) :
    CTripleJ ctx T call Φ (genCode env (.cases cs)) (CntPre R M U env ρ O V Tx B) Q := by
  rw [genCode_cases]
  refine CTripleJ.bind_var fun st hst => ?_
  obtain ⟨p, t'⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = p ∧ RTy.obj = t' := by simpa using hst
  refine CTripleJ.conseq (objCases_specJ (genCode env) cs q hw
    (fun code bs n regs m => CntPre R M U env ρ O V Tx B bs n regs m ∧ code = code₀) Q
    halts hT8) ?_ (fun _ _ h => h)
  rintro bs n regs m hpre
  obtain ⟨hnb, hinvC⟩ := id hpre
  obtain ⟨L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hb, hBw⟩ := id hinvC
  obtain ⟨a, hpref, hpx⟩ : ∃ a, (a ∈ L ++ Tx ∨ a ∈ Bw) ∧ VarAddr env regs cs.discr a := by
    rcases hacc with hxa | hxa
    · obtain ⟨p, hp, hr⟩ := forall₂_mem hO hxa; exact ⟨p, .inl (List.mem_append_left _ hp), hr⟩
    · obtain ⟨p, hp, hr⟩ := forall₂_mem hV hxa; exact ⟨p, .inr hp, hr⟩
  obtain ⟨q', hq', hrq, halt'⟩ := hpx
  rw [hq] at hq'; cases hq'
  obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvs.1 cs.discr _ hx hfc
  rw [hq] at hs; cases hs
  rw [hrq] at hr; cases hr
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 from halt')
  have haG : a % 2 = 1 ∨ a ∈ G.map CEnt.a := by
    have h1 : a % 2 = 1 ∨ a ∈ (L ++ Tx) ++ G.flatMap CEnt.ws := by
      rcases hpref with h | h
      · exact .inr (List.mem_append_left _ h)
      · exact hBw a h
    exact h1.elim .inl (hcl a)
  have htag₀ := htg m₀ _ hinv (fun hcn k hk => by
    rw [hP] at hk
    have := (R.nat.tag hk).2.1
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (haG.resolve_left (by omega))
    obtain ⟨c, -, hc⟩ := hch.cNum_of_at hv hg hk
    simp [CntOK, hcn] at hc) hrel
  rw [hP] at htag₀
  have htag : TagAt m a t := by
    rcases htag₀ with h | ⟨h2, h0, hs⟩
    · exact .inl h
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (haG.resolve_left (by omega))
      have hc := hch.obj g hg
      have hgs := hc.size
      obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := hc.obj
      refine .inr ⟨h2, h0, hv.scalarAt hs (hch.udisj.rcAvoid (hch.sub g hg) (by omega) (by omega))
        ⟨o, Array.mem_of_getElem? hoi, hl, hf, by omega, by omega, by omega⟩⟩
  refine ⟨⟨UInt64.ofNat a⟩, hrq, hnb _ _ _ hq, t, by rw [hP]; exact htag, code₀, halt,
    fun n' regs' hn' hag => ⟨⟨hnb.mono hn', hinvC.mono hnb hag⟩, rfl⟩⟩

/-- **The join-point rule under the counted heap**: `jp j xs := b; k`. The continuation `k` is
    derived with the join point added to the frame (its block behaves as `b`), the body `b` for
    every argument list with the precondition, with the owned free variables `own` and the
    parameters owned, the budget `Bj vs`. -/
theorem sim_jp_cntJ {R : RtCtx} {Pg : IProg} {M : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {O V : List FVarId} {Tx : List Nat} {B Bk : Bud} {Js : List JpC} {d : FunDecl .impure}
    {k : Code .impure} {ps : List RTy} {own : List FVarId} {Bj : List IVal → Bud}
    {Pre : List IVal → Prop}
    (hps : d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps) (hpo : ∀ t ∈ ps, t = .obj)
    (hnd : (jpParams d).Nodup) (hown : ∀ z ∈ own, z ∉ jpParams d)
    (ihk : ∀ l : String, CTripleJ ctx T call
      (JpsOK R Pg M Tx T call ((⟨d.fvarId, l, env, ρ, jpParams d, d.value, own, Bj, Pre⟩ : JpC) :: Js))
      (genCode { env with jps := env.jps.insert d.fvarId (l, ps) } k)
      (CntPreE R M { env with jps := env.jps.insert d.fvarId (l, ps) }
        ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) O V Tx (B + Bk))
      (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) k = .ok w) ∧
        CntPostE R M Tx Bk w rv m))
    (ihb : ∀ (names : List String) (vs : List IVal) (Bk' : Bud), names.length = d.params.size → Pre vs →
      CTripleJ ctx T call (JpsOK R Pg M Tx T call Js)
        (genCode { env with vars := foldVars (d.params.toList.zip (names.zip ps)) env.vars } d.value)
        (CntPreE R M { env with vars := foldVars (d.params.toList.zip (names.zip ps)) env.vars }
          (bindParams ρ (jpParams d) vs) (jpParams d ++ own) [] Tx (Bj vs + Bk'))
        (fun rv m => ∃ w, (∃ kf, evalCode Pg kf (bindParams ρ (jpParams d) vs) d.value = .ok w) ∧
          CntPostE R M Tx Bk' w rv m)) :
    CTripleJ ctx T call (JpsOK R Pg M Tx T call Js) (genCode env (.jp d k))
      (CntPreE R M env ρ O V Tx (B + Bk))
      (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ (.jp d k) = .ok w) ∧ CntPostE R M Tx Bk w rv m) := by
  intro fs ms fs' ms' h
  rw [genCode] at h
  obtain ⟨l, fs1, ms1, hl, h⟩ := GenM.bind_ok h
  rw [fresh_run] at hl; cases hl
  obtain ⟨ps0, fs1', ms1', hpsr, h⟩ := GenM.bind_ok h
  rw [mapM_rty_runT _ _ hps] at hpsr; cases hpsr
  obtain ⟨u, fs2, ms2, hk, h⟩ := GenM.bind_ok h
  obtain ⟨names, fs3, ms3, hn, h⟩ := GenM.bind_ok h
  rw [mapM_fresh_run] at hn; cases hn
  obtain ⟨u', fs4, ms4, hsb, h⟩ := GenM.bind_ok h
  rw [startBlock_run] at hsb; cases hsb
  let len := d.params.toList.length
  have hpl : ps.length = len := mapM_rtyOf_length _ _ hps
  let l := "jp" ++ toString fs.next
  let pnames := (List.range' fs2.next len).map (nm "p")
  let envB : Compiler.Env := { env with vars := foldVars (d.params.toList.zip (pnames.zip ps)) env.vars }
  obtain ⟨hnK, newK, termK, moreK, hbK, hlK, hsemK⟩ := ihk l _ _ _ _ hk
  have hpn : pnames.length = d.params.size := by simp [pnames, len]
  obtain ⟨hnB, newB, termB, moreB, hbB, hlB, -⟩ :=
    (genCode_struct (ctx := ctx) (T := T) (call := call) (fun _ _ => True) _ _) _ _ _ _ h
  let jpB : MBlock := MBlock.mk l (pnames.zip (ps.map RTy.mty)) (#[] ++ newB.toArray) termB
  have hlenp : pnames.length = len := by simp [pnames]
  refine ⟨?_, newK, termK, moreK ++ jpB :: moreB, ?_, ?_, ?_⟩
  · simp only at hnK hnB ⊢; omega
  · rw [hbB]; simp only at hbK ⊢; rw [hbK]; simp [closeBlock, jpB, l, pnames, len]
  · simp only at hnK hlK hnB hlB ⊢
    have h1 : LabelsIn fs.next (fs.next + 1) [jpB] :=
      ⟨by simp, fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact newName_fresh digitFree_jp _⟩
    have := (h1.append hlK (Nat.le_refl _) (Nat.le_succ _) hnK).append hlB (by omega) (by omega) hnB
    refine this.perm ?_
    have := (List.perm_middle (a := jpB) (l₁ := moreK) (l₂ := moreB)).symm
    simpa using this
  · intro bs hres regs m hp f
    obtain ⟨hΦ, U, hnb, hinv⟩ := hp
    have hresK : Resolves bs moreK := hres.append_left
    have hjpB : blockOf bs l = some jpB := hres jpB (by simp)
    have hresB : Resolves bs moreB := fun b hb => hres b (by simp [hb])
    have hnK' : fs.next + 1 ≤ fs2.next := hnK
    refine (hsemK bs hresK regs m ⟨?_, U, hnb.mono (Nat.le_succ _), hinv.jp rfl⟩ f).mono ?_
    · intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · have hpl' : ps.length = d.params.size := by simpa [len] using hpl
        refine ⟨jpB, hjpB, by simp [jpB, pnames, jpParams, len, hpl'], ?_⟩
        intro regs' m' vs rvs Bk' hentry regs'' hbind f'
        obtain ⟨hpre, hxl, U', La, L, rfl, hLa, hL, hmem⟩ := hentry
        obtain ⟨-, newB', termB', moreB', hbB', -, hsemB'⟩ := ihb pnames vs Bk' hpn hpre _ _ _ _ h
        obtain ⟨rfl, rfl, rfl⟩ := closeBlock_inj (hbB.symm.trans hbB')
        have hops : jpB.ops.toList = newB := by simp [jpB]
        rw [hops]
        have hargl : jpB.args.length = (La.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).length :=
          bindInto_length hbind
        have hlr : La.length = len := by
          simp only [jpB, pnames, List.length_zip, List.length_map, List.length_range', hpl] at hargl
          omega
        have hlv : vs.length = len := by
          rw [← hxl]; simp [jpParams, len]
        obtain ⟨hreg, hagB⟩ := bindInto_names regs' len fs2.next (ps.map RTy.mty) _ regs''
          (by simp [hpl]) hbind
        have hnbB : NamesBelow envB (fs2.next + len) :=
          namesBelow_foldVars (n := fs2.next + len) (d.params.toList.zip (pnames.zip ps))
            env.vars (fun e he => by
              have he2 := (List.of_mem_zip (List.of_mem_zip he).2).1
              simp only [pnames, List.mem_map, List.mem_range'_1] at he2
              obtain ⟨c, hc, hce⟩ := he2
              rw [← hce]; exact ⟨"p", c, digitFree_p, by omega, rfl⟩)
            (hnb.mono (by omega))
        have hfst := jpParams_fst (d := d) (names := pnames) (ps := ps) (by simp [hlenp, len])
          (by simp [hpl, len])
        have hnd' : ((d.params.toList.zip (pnames.zip ps)).map (·.1.fvarId)).Nodup := by
          rw [hfst]; exact hnd
        -- the parameters' registers hold the arguments' addresses
        have hparams : ListRel (VarAddr envB regs'') (jpParams d) La := by
          refine listRel_of_get _ _ (by simp [jpParams, hlr, len]) fun i h1 h2 => ?_
          have hi : i < len := by simpa [jpParams, len] using h1
          have hmem2 : (d.params.toList[i]'(by simpa [len] using hi),
              (nm "p" (fs2.next + i), ps[i]'(by omega))) ∈ d.params.toList.zip (pnames.zip ps) := by
            apply List.mem_iff_getElem.mpr
            exact ⟨i, by simp [hpl, pnames, len]; omega, by simp [pnames, len]⟩
          have hget := foldVars_get _ env.vars hnd' _ hmem2
          refine ⟨nm "p" (fs2.next + i), ?_, ?_, hLa _ (List.getElem_mem h2)⟩
          · simp only [jpParams, List.getElem_map] at hget ⊢
            change (foldVars _ env.vars)[_]? = _
            rw [hget, hpo _ (List.getElem_mem _)]
          · rw [hreg i hi]; simp [List.getElem?_map, List.getElem?_eq_getElem h2]
        have hag0 : AgreeBelow fs2.next regs' regs'' := hagB
        -- the owned free variables: the same registers
        have hown' : ListRel (VarAddr envB regs'') own L := by
          refine listRel_imp_mem hL fun z hz p hp => ?_
          obtain ⟨q, hq, hr, hlt⟩ := hp
          have hzn : z ∉ (d.params.toList.zip (pnames.zip ps)).map (·.1.fvarId) := by
            rw [hfst]; exact hown z hz
          refine ⟨q, ?_, ?_, hlt⟩
          · change (foldVars _ env.vars)[z]? = _
            rw [foldVars_get_not _ _ _ hzn]; exact hq
          · rw [hag0 q ((hnb z q .obj hq).mono (by omega))]; exact hr
        refine hsemB' bs hresB regs'' m' ⟨hΦ, U', ?_, La ++ L, [], ?_, .nil, ?_⟩ f'
        · show NamesBelow envB (fs2.next + len)
          exact hnbB
        · exact listRel_append hparams hown'
        · apply CMem.imp hmem
          intro m₀ hv
          obtain ⟨hvs0, hrv, hext⟩ := hv
          refine ⟨?_, hext⟩
          have hvs1 : VarState R m₀ { vars := env.vars } ρ regs'' :=
            hvs0.mono (n := fs2.next) (hnb.mono (by omega)) (Extends.refl _) hag0
          have := varState_paramsT (R := R) (m := m₀) (regs := regs'') d.params.toList pnames ps vs
            (La.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩))
            (by simp [pnames, len]) (by rw [hpl]) (by rw [hlv]) (by simp [hlr, len])
            (fun i hi => by
              have hi' : i < La.length := by omega
              have hiv : i < vs.length := by omega
              have hit : i < ps.length := by omega
              refine ⟨nm "p" (fs2.next + i), (La.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩))[i]'(by simpa using hi'),
                ps[i], by
                  simp only [pnames, List.getElem?_map]
                  rw [List.getElem?_range' (by simpa [len] using hi)]; simp, by simp [hi'], by simp [hit], ?_,
                vs[i], by simp [hiv], ?_⟩
              · rw [hreg i hi]; simp [hi']
              · rw [hpo _ (List.getElem_mem _)]; exact hrv i hiv (by simpa using hi'))
            env.vars ρ hvs1
          unfold bindParams jpParams
          exact this
      · exact hΦ s hs
    · rintro st ⟨w, ⟨kf, hkf⟩, hpost⟩
      exact ⟨w, ⟨kf + 1, by rw [evalCode_jp]; exact hkf⟩, hpost⟩
end PureVeir.Proof.RcRet
