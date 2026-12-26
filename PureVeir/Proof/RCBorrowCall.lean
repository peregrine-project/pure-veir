module

public import PureVeir.Proof.RCCall
public import PureVeir.Proof.RCCntDecl
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Calls with borrowed parameters under the counted heap

The owned-only call rule (`sim_call_cnt`) moves the references of all arguments to the callee
(`CallSpecC`). With borrowed parameters (`PureVeir.Compiler.RCB`) a call passes, at each
parameter with flag `false`, an address without its reference: the caller keeps the reference,
and the callee may read the object but releases nothing of it.

* `selT fl xs`, `selF fl xs`: the elements at the positions whose flag is `true` (owned) or
  `false` (borrowed).
* `CallSpecCB R Pg call f fl Bf Pre`: the callee specification with the flags `fl`: on addresses
  `as`, the owned ones (`selT fl as`) each holding one reference that the callee owns, the
  borrowed ones (`selF fl as`) boxes or among the references `Tx` that the caller keeps, the
  counting invariant for `selT fl as ++ Tx`; the call returns, if it returns, an address related
  to the λpure result holding one reference, with the counting invariant for `p :: Tx`.
  `CallSpecC.toB`: the owned-only specification is the case of all flags `true`.
* `sim_callB_cnt`: the call rule `let y := f xs` with the flags `fl`: the references of the owned
  arguments `selT fl xs` move to the callee, the borrowed arguments `selF fl xs` are owned
  variables of the caller that stay owned (their references are among the caller's references
  that the callee does not touch).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Selection by flags -/

/-- The elements at the positions whose flag is `true`. -/
def selT {α : Type} : List Bool → List α → List α
  | b :: fl, a :: as => if b then a :: selT fl as else selT fl as
  | _, _ => []

/-- The elements at the positions whose flag is `false`. -/
def selF {α : Type} : List Bool → List α → List α
  | b :: fl, a :: as => if b then selF fl as else a :: selF fl as
  | _, _ => []

theorem listRel_selT {α β : Type} {r : α → β → Prop} :
    ∀ (fl : List Bool) {xs : List α} {as : List β}, ListRel r xs as → ListRel r (selT fl xs) (selT fl as)
  | [], _, _, .nil => .nil
  | [], _, _, .cons _ _ => .nil
  | _ :: _, _, _, .nil => .nil
  | b :: fl, _, _, .cons h hs => by
    cases b
    · exact listRel_selT fl hs
    · exact .cons h (listRel_selT fl hs)

theorem listRel_selF {α β : Type} {r : α → β → Prop} :
    ∀ (fl : List Bool) {xs : List α} {as : List β}, ListRel r xs as → ListRel r (selF fl xs) (selF fl as)
  | [], _, _, .nil => .nil
  | [], _, _, .cons _ _ => .nil
  | _ :: _, _, _, .nil => .nil
  | b :: fl, _, _, .cons h hs => by
    cases b
    · exact .cons h (listRel_selF fl hs)
    · exact listRel_selF fl hs

theorem mem_selT_or_selF {α : Type} :
    ∀ (fl : List Bool) (xs : List α), xs.length ≤ fl.length → ∀ x ∈ xs, x ∈ selT fl xs ∨ x ∈ selF fl xs
  | _, [], _, x, hx => by cases hx
  | [], _ :: _, h, _, _ => by simp at h
  | b :: fl, y :: xs, h, x, hx => by
    have ih := mem_selT_or_selF fl xs (by simpa using h)
    rcases List.mem_cons.mp hx with rfl | hx
    · cases b <;> simp [selT, selF]
    · rcases ih x hx with h1 | h1 <;> cases b <;> simp [selT, selF, h1]

theorem selT_replicate {α : Type} : ∀ (xs : List α), selT (List.replicate xs.length true) xs = xs
  | [] => rfl
  | x :: xs => by simp [List.replicate_succ, selT, selT_replicate xs]

theorem selF_replicate {α : Type} : ∀ (xs : List α) (n : Nat), selF (List.replicate n true) xs = []
  | [], n => by cases n <;> rfl
  | _ :: _, 0 => rfl
  | x :: xs, n + 1 => by simp [List.replicate_succ, selF, selF_replicate xs n]

theorem selT_replicate' {α : Type} {xs : List α} {n : Nat} (h : xs.length = n) :
    selT (List.replicate n true) xs = xs := by
  subst h; exact selT_replicate xs

theorem listRel_mem_right {α β : Type} {r : α → β → Prop} {xs : List α} {as : List β}
    (h : ListRel r xs as) {a : β} (ha : a ∈ as) : ∃ x ∈ xs, r x a := by
  induction h with
  | nil => cases ha
  | cons hr _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨x, hx, h⟩ := ih ha; exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- Addresses of variables are unique. -/
theorem listRel_varAddr_unique {env : Compiler.Env} {regs : Regs} :
    ∀ {xs : List FVarId} {as as' : List Nat}, ListRel (VarAddr env regs) xs as →
      ListRel (VarAddr env regs) xs as' → as = as'
  | [], [], [], .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons h hs, .cons h' hs' => by
    rw [h.unique h', listRel_varAddr_unique hs hs']

/-- The addresses of variables that are all in `O` are among the addresses of `O`. -/
theorem addr_sub {env : Compiler.Env} {regs : Regs} {O : List FVarId} {L : List Nat}
    (hO : ListRel (VarAddr env regs) O L) {X : List FVarId} {A : List Nat}
    (hX : ListRel (VarAddr env regs) X A) (hsub : ∀ x ∈ X, x ∈ O) : ∀ a ∈ A, a ∈ L := by
  intro a ha
  obtain ⟨x, hx, hxa⟩ := listRel_mem_right hX ha
  obtain ⟨p, hp, hxp⟩ := forall₂_mem hO (hsub x hx)
  rw [hxa.unique hxp]; exact hp

/-! ## The callee specification with borrowed parameters -/

/-- **The specification of the callee `f` with the parameter flags `fl`** (`true`: owned): on the
    addresses `as` related on a view `m₀` to the λpure arguments `vs`, the owned ones
    (`selT fl as`) each holding one reference that the callee owns, the borrowed ones
    (`selF fl as`) boxes or among the caller's references `Tx` (the caller keeps them), with the
    counting invariant for `selT fl as ++ Tx`, closed, with budget `Bf vs + k`, the arguments
    satisfying `Pre vs`, the call returns, if it returns, an address `p` related to the λpure result
    `w` of `f` on a view that extends `m₀`, holding one reference, with the counting invariant for
    `p :: Tx`, closed, with budget `k`. -/
structure CallSpecCB (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (fl : List Bool)
    (Bf : List IVal → Nat) (Pre : List IVal → Prop) : Prop where
  spec : ∀ (U G : List CEnt) (as Tx : List Nat) (vs : List IVal) (k : Nat) (m m₀ : MemoryState)
      (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ → vs.length = as.length →
    as.length = fl.length →
    (∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j]) →
    (∀ a ∈ as, a < 2 ^ 64) → (∀ a ∈ selF fl as, a % 2 = 1 ∨ a ∈ Tx) →
    CHeap U m G (selT fl as ++ Tx) → CClosed G (selT fl as ++ Tx) →
    total G (selT fl as ++ Tx) + (Bf vs + k) < 2 ^ 32 → Pre vs →
    OkOrFail (call (sym (mangle (nameStr f)))
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧ RObj R m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32

/-- **The owned-only callee specification is the one with all parameters owned.** -/
theorem CallSpecC.toB {R : RtCtx} {Pg : IProg} {f : Name} {n : Nat} {Bf : List IVal → Nat}
    {Pre : List IVal → Prop} (h : CallSpecC R Pg call f n Bf Pre) :
    CallSpecCB R Pg call f (List.replicate n true) Bf Pre := by
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has _ hch hcl hbud hpre => ?_⟩
  have hn' : as.length = n := by simpa using hn
  rw [selT_replicate' hn'] at hch hcl hbud
  exact h.spec U G as Tx vs k m m₀ D hv hinv hgl hvl hn' hrel has hch hcl hbud hpre

/-- **A specification with flags is one with any flags owning more** is not claimed; the converse
    direction used by the knot: a specification with all flags `true` is the owned-only. -/
theorem CallSpecCB.toC {R : RtCtx} {Pg : IProg} {f : Name} {n : Nat} {Bf : List IVal → Nat}
    {Pre : List IVal → Prop} (h : CallSpecCB R Pg call f (List.replicate n true) Bf Pre) :
    CallSpecC R Pg call f n Bf Pre := by
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hch hcl hbud hpre => ?_⟩
  have hsel : selT (List.replicate n true) as = as := selT_replicate' hn
  refine h.spec U G as Tx vs k m m₀ D hv hinv hgl hvl (by simpa using hn) hrel has
    (by rw [selF_replicate]; intro a ha; cases ha) (by rw [hsel]; exact hch) (by rw [hsel]; exact hcl)
    (by rw [hsel]; exact hbud) hpre

/-- **`CallSpecCB` is monotone in the budget.** -/
theorem CallSpecCB.mono_budget {R : RtCtx} {Pg : IProg} {f : Name} {fl : List Bool}
    {Bf Bf' : List IVal → Nat} {Pre : List IVal → Prop} (h : CallSpecCB R Pg call f fl Bf Pre)
    (hle : ∀ vs, Bf vs ≤ Bf' vs) : CallSpecCB R Pg call f fl Bf' Pre := by
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hb hch hcl hbud hpre => ?_⟩
  have hl := hle vs
  refine (h.spec U G as Tx vs (k + (Bf' vs - Bf vs)) m m₀ D hv hinv hgl hvl hn hrel has hb hch hcl
    (by omega) hpre).mono ?_
  rintro r ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'⟩
  exact ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', by omega⟩

/-! ## The call rule with borrowed arguments -/

/-- **The call rule with borrowed parameters under the counted heap**: `let y := f xs` for a
    declaration `f` with code and object parameters, under the callee's specification
    `CallSpecCB` with flags `fl` and budget `Bf vs`: the references of the owned arguments
    `selT fl xs` move to the callee; the borrowed arguments `selF fl xs` are owned variables of the
    caller (in `O`) whose references stay with the caller; the result holds one reference, owned by
    `y`; the accessible borrowed variables after the call (`V'`) are among the remaining owned ones;
    the budget left after the call is `Bk`. -/
theorem sim_callB_cnt {R : RtCtx} {Pg : IProg} {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv}
    {O V V' : List FVarId} {Tx : List Nat} {B Bk : Nat} {Bf : List IVal → Nat} {d : LetDecl .impure}
    {k : Code .impure}
    {f : Name} {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal} {fd : Decl .impure}
    {ps : List RTy} {fl : List Bool}
    (hprog : ctx.prog = Pg) (hloop : ctx.loop = none)
    (hval : d.value = .fap f args) (hty : rtyOf d.type = .ok .obj)
    (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hsig : SigT Pg f fd ps .obj) (hps : ∀ t ∈ ps, t = .obj) (hlen : xs.length = ps.length)
    (hfl : fl.length = ps.length)
    {Pre : List IVal → Prop} (hspec : CallSpecCB R Pg call f fl Bf Pre) (hpre : Pre vs)
    (hbor : ∀ x ∈ selF fl xs, x ∈ O)
    (hV' : ∀ y ∈ V', y ∈ O) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V') (hB : Bf vs + Bk ≤ B)
    {Qw : IVal → RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r w, IVal.FirstClass w → CTriple ctx T call
      (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' Tx Bk) (Qw w)) :
    CTriple ctx T call (genCode env (.let d k)) (CntPre R M U env ρ (selT fl xs ++ O) V Tx B)
      (fun rv m => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ Qw w rv m) := by
  have hasz : args.size = ps.length := by
    rw [← Array.length_toList, hargs, List.length_map, hlen]
  obtain ⟨hxvl, hxvg⟩ := listRel_get hxv
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V', z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  rw [genCode]
  refine CTriple.bind_read ?_
  dsimp only
  split
  · rename_i f' args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hloop] at heq; exact absurd heq.2.2 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTriple.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧
        CntPre R M U env ρ (selT fl xs ++ O) V Tx B bs n r m)
      (Q := fun _ rv m => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ Qw w rv m) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m =>
      n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ NamesBelow env n₀ ∧
      ∃ (w : IVal) (p : Nat) (L' Bw : List Nat) (m₀ m₀' : MemoryState) (U' : List CEnt)
        (D' : List Nat) (G' : List CEnt),
        (∃ kn, callDecl Pg kn f vs = .ok w) ∧ IVal.FirstClass w ∧
        regs r = some (.addr (.val ⟨UInt64.ofNat p⟩)) ∧ p < 2 ^ 64 ∧
        ListRel (VarAddr env regs₀) O L' ∧ ListRel (VarAddr env regs₀) V' Bw ∧ (∀ q ∈ Bw, q ∈ L') ∧
        VS R M env ρ regs₀ m₀ ∧ Extends m₀ m₀' ∧
        CountViewD (U'.map CEnt.a) D' m₀' m ∧ HeapInv m₀' ∧ RObj R m₀' w p ∧
        CHeap U' m G' (p :: (L' ++ Tx)) ∧ CClosed G' (p :: (L' ++ Tx)) ∧
        total G' (p :: (L' ++ Tx)) + Bk < 2 ^ 32
    refine CTriple.bind (Q' := fun bs r n regs m => Mid r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      simp only [genLet]
      refine Triple.bind_det (sigOf_runT hprog hsig) ?_
      have hlen' : (ps.length != args.size) = false := by simp [hasz]
      simp only [hlen', Bool.false_eq_true, ite_false, coerce_self]
      rw [hargs]
      refine Triple.conseq (Triple.bind (Triple.frame
          (CntPre R M U env ρ (selT fl xs ++ O) V Tx B bs n₀ regs₀ m₁)
          (argsObj_spec (n₀ := n₀) (regs₀ := regs₀) (m₁ := m₁) xs ps hlen hps hxo)) fun names => ?_)
        (fun n r m ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, by subst h1 h2 h3; exact h4⟩)
        (fun _ _ _ _ h => h)
      have hadd : ∀ Q : Unit → Nat → Regs → MemoryState → Prop,
          Triple ctx T call (addRef f) (Q ()) Q := fun Q => by
        unfold addRef; exact Triple.modifyMod _ Q
      refine Triple.conseq (Triple.bind (hadd _) fun _ => Triple.bind (Triple.fresh _) fun x =>
        Triple.bind (Triple.emit _ _) fun _ => Triple.pure x Mid) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨⟨rfl, rfl, rfl, qs, rfl, hqs⟩, hnb, L, Bw, hL, hV, m₀, D, G, hv, hinv, hvs, hch,
        hcl, hbud, hBw⟩
      obtain ⟨Lxs, L', rfl, hLx, hLO⟩ := listRel_append_split hL
      -- the addresses of all arguments
      obtain ⟨As, hAs, -⟩ := forall₂_sub hL xs fun x hx => by
        rcases mem_selT_or_selF fl xs (by omega) x hx with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (hbor x h)
      obtain ⟨hlx, hgx⟩ := listRel_get hAs
      have hsT : selT fl As = Lxs := listRel_varAddr_unique (listRel_selT fl hAs) hLx
      have hsF : ∀ a ∈ selF fl As, a ∈ L' := addr_sub hLO (listRel_selF fl hAs) hbor
      obtain ⟨Bw', hV'r, hBw'⟩ := forall₂_sub hLO V' hV'
      have hm := regs_mapM_addr hqs hAs
      simp only [execOp, hm]
      have hLlt : ∀ p ∈ As, p < 2 ^ 64 := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        obtain ⟨q, -, -, hlt⟩ := hgx j (by omega) hj
        exact hlt
      have hrel : ∀ j (h1 : j < vs.length) (h2 : j < As.length), RObj R m₀ vs[j] As[j] := by
        intro j h1 h2
        have hjx : j < xs.length := by omega
        obtain ⟨hf, hfc⟩ := hxvg j hjx h1
        obtain ⟨q, hq, hrq, hlt⟩ := hgx j hjx h2
        obtain ⟨s', t', rv, hs', hr', hrel'⟩ := hvs.1 _ _ hf hfc
        rw [hq] at hs'
        simp only [Option.some.injEq, Prod.mk.injEq] at hs'
        obtain ⟨rfl, rfl⟩ := hs'
        rw [hrq] at hr'
        simp only [Option.some.injEq] at hr'
        subst hr'
        have e : (UInt64.ofNat As[j]).toNat = As[j] := UInt64.toNat_ofNat_of_lt (show As[j] < 2 ^ 64 from hlt)
        have h0 : RObj R m₀ vs[j] (UInt64.ofNat As[j]).toNat := hrel'
        rwa [e] at h0
      refine (hspec.spec U G As (L' ++ Tx) vs Bk _ m₀ D hv hinv (hvs.2.2.ext hvs.2.1) (by omega) (by omega) hrel hLlt
        (fun a ha => .inr (List.mem_append_left _ (hsF a ha)))
        (by rw [hsT]; rwa [List.append_assoc] at hch) (by rw [hsT]; rwa [List.append_assoc] at hcl)
        (by rw [hsT]; rw [List.append_assoc] at hbud; omega) hpre).bind
        fun res ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'⟩ => ?_
      obtain ⟨m', rs⟩ := res
      simp only at hr2
      subst hr2
      refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, AgreeBelow.set digitFree_v (Nat.le_refl _) _,
        hnb, w, p, L', Bw', m₀, m₀', U', D', G', hcd, hfc, Regs.set_same _ _ _, hplt, hLO, hV'r, hBw', hvs,
        hext, hv', hinv', hrw, hch', hcl', hbud'⟩
    · rw [hval]
      dsimp only
      refine CTriple.of_forall (ι := {w : IVal // IVal.FirstClass w})
        (Pi := fun X bs n regs m => CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) }
          ((d.fvarId, X.1) :: ρ) (d.fvarId :: O) V' Tx Bk bs n regs m ∧
          (∃ kn, callDecl Pg kn f vs = .ok X.1))
        (Q := fun X rv m => Qw X.1 rv m ∧ (∃ kn, callDecl Pg kn f vs = .ok X.1))
        (fun X => CTriple.frameStatic _ (ihk r X.1 X.2)) ?_
      rintro bs n regs m ⟨hle, hold, hag, hnb, w, p, L', Bw, m₀, m₀', U', D', G', hcd, hfc, hr, hplt,
        hLO, hV'r, hBw, hvs, hext, hv', hinv', hrw, hch', hcl', hbud'⟩
      have hrv : Rv R m₀' .obj w (.addr (.val ⟨UInt64.ofNat p⟩)) := by
        change RObj R m₀' w (UInt64.ofNat p).toNat
        have e : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hplt)
        rw [e]; exact hrw
      refine ⟨⟨w, hfc⟩, ⟨⟨U', namesBelow_let hnb hle hold, p :: L', Bw,
        .cons ⟨r, by simp, hr, hplt⟩ (listRel_imp_mem hLO fun z hz q h => h.let (hyO' z hz) hnb hag),
        listRel_imp_mem hV'r fun z hz q h => h.let (hyV' z hz) hnb hag, m₀', D', G', hv', hinv',
        ⟨varState_let hvs.1 hnb hext hag hr hrv, hvs.2.1.trans hext, hvs.2.2⟩, hch', hcl', hbud', ?_⟩, hcd⟩,
        fun rv m' h => ⟨w, h.2, h.1⟩⟩
      intro q hq
      exact .inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (hBw q hq))))

end PureVeir.Proof
