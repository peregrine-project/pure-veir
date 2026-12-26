module

public import PureVeir.Proof.RCBorrowPassJoin
import all Lean.Compiler.LCNF.Basic

/-!
# The borrowed pass's output with join points is in the J-Y fragment: join points, scalars, the theorem

Continuation of `PureVeir.Proof.RCBorrowPassJoin`: the rules of `SrcLJB` for `jmp` and `jp`
(`passFragJB_jmp`, `passFragJB_jp`) and for scalars (`passFragJB_slit`, `passFragJB_sproj`,
`passFragJB_uproj`, `passFragJB_scases`), and the theorems:

* `rcCodeB_fragJY`: for source code with `SrcLJB` (with the pass's context `C`, counted headers,
  projections of borrowed variables incremented, and the enclosing join points `Js`), the pass's
  output `rcCodeB C Δ c` is in `RCFragJY` with the borrowed variables `C.bor`;
* `rcDeclB_fragJY`, `rcDeclB_hFJ`: for a declaration with the signature's flags `fl`, the body of
  `rcDeclB P S d true false` is in `RCFragJY` with the borrowed parameters `selF fl` kept throughout
  and the owned parameters `selT fl` owned: the hypothesis `hF` of `callSpecCBY_knotJ`.

At a `jmp` the pass passes the arguments and the owned free variables of the join point's body,
incrementing an owned variable once per use beyond the first and a borrowed variable once per use
(`RCB.settleB`); the references after the settling are the needed ones (`settleB_perm`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {R : RtCtx} {Pg : IProg} {call : CallOracle} {Tx : List Nat} {Js : List JpC}

/-! ## `jmp` -/

/-- **The settling of a jump with borrowed variables**: with the owned references `Δ` (no
    repetitions) and every needed variable owned (in `Δ`) or borrowed (in `Y`), the references
    after the decrements and the two lists of increments of `settleB` are the needed ones. -/
theorem settleB_perm {Δ Y need : List FVarId} (hΔ : Δ.Nodup)
    (hn : ∀ x ∈ need, x ∈ Δ ∨ x ∈ Y) :
    (incsList ((need.eraseDups.filter fun x => Y.contains x && !Δ.contains x).map
        fun x => (x, RC.count need x)) ++
      (incsList (Δ.map fun x => (x, RC.count need x - 1)) ++
        Δ.filter (fun x => !(RC.count need x == 0)))).Perm need := by
  refine List.perm_iff_count.2 fun a => ?_
  have hE : (need.eraseDups.filter fun x => Y.contains x && !Δ.contains x).Nodup :=
    (nodup_eraseDups' need).filter _
  rw [List.count_append, List.count_append, count_incsList_map (fun x => RC.count need x) a hE,
    count_incsList_map (fun x => RC.count need x - 1) a hΔ, count_filter_eq]
  have hRC : RC.count need a = List.count a need := rfl
  rw [hRC]
  by_cases ha : a ∈ Δ
  · have hc : List.count a Δ = 1 := hΔ.count_of_mem ha
    have hnE : a ∉ (need.eraseDups.filter fun x => Y.contains x && !Δ.contains x) := by
      intro h
      have h2 := (List.mem_filter.1 h).2
      rw [List.contains_iff_mem.2 ha] at h2
      simp at h2
    simp only [hnE, ite_false, ha, ite_true, hc, Nat.zero_add]
    by_cases h0 : List.count a need = 0
    · simp [h0]
    · have : (List.count a need == 0) = false := by simpa using h0
      simp only [this, Bool.not_false, ite_true]
      omega
  · have hcΔ : List.count a Δ = 0 := List.count_eq_zero.2 ha
    by_cases hn' : a ∈ need
    · have haY : a ∈ Y := (hn a hn').resolve_left ha
      have hE' : a ∈ (need.eraseDups.filter fun x => Y.contains x && !Δ.contains x) := by
        refine List.mem_filter.2 ⟨List.mem_eraseDups.2 hn', ?_⟩
        rw [List.contains_iff_mem.2 haY, contains_false ha]; rfl
      simp only [hE', ha, hcΔ, ↓reduceIte]
      split <;> omega
    · have h0 : List.count a need = 0 := List.count_eq_zero.2 hn'
      have hnE : a ∉ (need.eraseDups.filter fun x => Y.contains x && !Δ.contains x) :=
        fun h => hn' (List.mem_eraseDups.1 (List.mem_filter.1 h).1)
      simp only [hnE, ha, hcΔ, h0, ↓reduceIte]
      split <;> rfl

theorem passFragJB_jmp {C : RCB.CtxB} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {s : JpC} {j : FVarId}
    {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal} {ps : List RTy}
    (hs : s ∈ Js) (hjp : env.jps[j]? = some (s.l, ps)) (hps : ∀ t ∈ ps, t = .obj)
    (hlen : xs.length = ps.length) (hargs : args.toList = xs.map Arg.fvar)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hρj : ρ.find? j = some (.jp s.ρ' s.xs s.body)) (hxl : s.xs.length = vs.length) (hpre : s.Pre vs)
    (hB : s.Bj vs + xs.length ≤ B)
    (henv : ∀ (z : FVarId) (q : String) (t : RTy), s.envD.vars[z]? = some (q, t) → env.vars[z]? = some (q, t))
    (hown : ∀ z ∈ s.own, ∃ q, s.envD.vars[z]? = some (q, .obj))
    (hρ' : ∀ x v, s.ρ'.find? x = some v → IVal.FirstClass v →
      ρ.find? x = some v ∧ ∃ e, s.envD.vars[x]? = some e)
    (hfv : C.jpFV j = s.own) (hfl : ∀ b ∈ C.jpObj j, b = true) (hnd : s.own.Nodup)
    (hob : ∀ z ∈ s.own, z ∉ C.bor) (hbe : ∀ y ∈ C.bor, ∃ q, s.envD.vars[y]? = some (q, .obj)) :
    PassFragJB R Pg call Tx C Js env ρ B (.jmp j args) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  have hxobj : ∀ x ∈ xs, C.isObj x = true := fun x hx => InEnv.objS (hxo x hx) hEO
  have hown' : ∀ z ∈ s.own, InEnv env z := fun z hz => by
    obtain ⟨q, hq⟩ := hown z hz; exact ⟨q, henv z q .obj hq⟩
  have hneed : RC.ownedArgs C.toCtx (C.jpObj j) args ++ C.jpFV j = xs ++ s.own := by
    rw [ownedArgs_fvars hfl hargs hxobj, hfv]
  have hsub : ∀ x ∈ xs ++ s.own, x ∈ Δ ∨ x ∈ C.bor := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hlive x (live_jmp_arg (by rw [argsVars_fvars hargs]; exact hx)) (hxobj x hx)
    · exact hlive x (live_jmp_fv (by rw [hfv]; exact hx)) ((hown' x hx).objS hEO)
  have hownΔ : ∀ z ∈ s.own, z ∈ Δ := fun z hz =>
    (hsub z (List.mem_append_right _ hz)).resolve_right (hob z hz)
  have hYd : ∀ y ∈ C.bor, ∀ (q : String) (t : RTy), env.vars[y]? = some (q, t) →
      s.envD.vars[y]? = some (q, t) := by
    intro y hy q t hq
    obtain ⟨q', hq'⟩ := hbe y hy
    have h1 := henv y q' .obj hq'
    rw [hq] at h1
    rw [hq', h1]
  rw [RCB.rcCodeB]
  unfold RCB.settleB
  rw [hneed]
  -- the decrements of the owned variables not needed
  refine RCFragJY.of_perm (List.filter_append_perm (fun x => RC.count (xs ++ s.own) x == 0) Δ).symm
    (fragJY_decs _ (fun z hz => hΔe z (List.mem_filter.1 hz).1)
      (W := if Δ.filter (fun x => RC.count (xs ++ s.own) x == 0) = [] then V else [])
      (fun h => by simp [h]) (fun h => by simp [h]) ?_)
  -- the increments of the owned and of the borrowed variables
  have hperm := settleB_perm hΔ hsub
  have hlen' := hperm.length_eq
  rw [List.length_append, List.length_append, List.length_append, incsList_length,
    incsList_length] at hlen'
  have hownle : s.own.length ≤ (Δ.filter fun x => !(RC.count (xs ++ s.own) x == 0)).length := by
    refine length_le_of_nodup_sub hnd (hΔ.filter _) fun z hz => List.mem_filter.2 ⟨hownΔ z hz, ?_⟩
    have : 0 < List.count z (xs ++ s.own) := List.count_pos_iff.2 (List.mem_append_right _ hz)
    have e : RC.count (xs ++ s.own) z = List.count z (xs ++ s.own) := rfl
    have hne : List.count z (xs ++ s.own) ≠ 0 := by omega
    rw [e]; simpa using hne
  refine fragJY_incs' _ (fun p hp h0 => .inl ?_) (fun p hp h0 => ?_) (by omega) ?_
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    refine List.mem_filter.2 ⟨hx, ?_⟩
    have : RC.count (xs ++ s.own) x ≠ 0 := by simp at h0; omega
    simpa using this
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact hΔe x hx
  refine fragJY_incs' _ (fun p hp _ => .inr (.inr ?_)) (fun p hp _ => ?_) (by omega) ?_
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    have h2 := (List.mem_filter.1 hx).2
    rw [Bool.and_eq_true] at h2
    exact List.contains_iff_mem.1 h2.1
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    have h2 := (List.mem_filter.1 hx).2
    rw [Bool.and_eq_true] at h2
    exact hYe x (List.contains_iff_mem.1 h2.1)
  refine RCFragJY.of_perm hperm ?_
  exact .jmp Js env ρ _ _ s j args xs vs ps hs hjp hps hlen hargs hxo hxv hρj hxl hpre
    (by omega) henv hown hρ' hYd

/-! ## `jp` -/

theorem passFragJB_jp {C : RCB.CtxB} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {d : FunDecl .impure}
    {k : Code .impure} {ps : List RTy} {Bj : List IVal → Nat} {Pre : List IVal → Prop}
    (hps : d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps) (hpo : ∀ t ∈ ps, t = .obj)
    (hnd : (jpParams d).Nodup) (hCp : ∀ p ∈ jpParams d, C.isObj p = true) (hinh : ∃ vs, Pre vs)
    (hpb : ∀ p ∈ jpParams d, p ∉ C.bor)
    (hlv : ∀ z ∈ RC.live C.toCtx d.value, z ∉ jpParams d → z ∈ RC.live C.toCtx (.jp d k))
    (ihk : ∀ (own : List FVarId) (body : Code .impure) (l : String), own.Nodup →
      (∀ z ∈ own, InEnv env z) → (∀ z ∈ own, z ∉ jpParams d) → (∀ z ∈ own, z ∉ C.bor) →
      PassFragJB R Pg call Tx
        { C with jps := (d.fvarId, d.params.toList.map (fun p => C.isObj p.fvarId), own) :: C.jps }
        ((⟨d.fvarId, l, env, ρ, jpParams d, body, own, Bj, Pre⟩ : JpC) :: Js)
        { env with jps := env.jps.insert d.fvarId (l, ps) } ((d.fvarId, .jp ρ (jpParams d) body) :: ρ) B k)
    (ihb : ∀ (names : List String) (vs : List IVal), names.length = d.params.size → Pre vs →
      PassFragJB R Pg call Tx C Js { env with vars := foldVars (d.params.toList.zip (names.zip ps)) env.vars }
        (bindParams ρ (jpParams d) vs) (Bj vs) d.value) :
    PassFragJB R Pg call Tx C Js env ρ B (.jp d k) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  have hobjP : RC.objParams C.toCtx d.params = jpParams d := by
    unfold RC.objParams jpParams
    exact objParams_all _ fun p hp => hCp _ (List.mem_map.2 ⟨p, hp, rfl⟩)
  have hpl : ps.length = d.params.size := by
    have := mapM_rtyOf_length _ _ hps; simpa using this
  rw [RCB.rcCodeB, hobjP]
  try dsimp only
  generalize hb : List.filter (fun x => !d.params.toList.any fun x_1 => x_1.fvarId == x)
    (RC.live C.toCtx d.value) = b
  generalize hown : List.filter (fun x => b.contains x) Δ = own
  have hbm : ∀ z, z ∈ b ↔ z ∈ RC.live C.toCtx d.value ∧ z ∉ jpParams d := by
    intro z; rw [← hb, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, any_fvarId_iff]
  have hom : ∀ z, z ∈ own ↔ z ∈ Δ ∧ z ∈ b := by
    intro z; rw [← hown, List.mem_filter, List.contains_iff_mem]
  have hownd : own.Nodup := by rw [← hown]; exact hΔ.filter _
  have hownE : ∀ z ∈ own, InEnv env z := fun z hz => hΔe z ((hom z).1 hz).1
  have hownP : ∀ z ∈ own, z ∉ jpParams d := fun z hz => ((hbm z).1 ((hom z).1 hz).2).2
  have hownB : ∀ z ∈ own, z ∉ C.bor := fun z hz => hΔY z ((hom z).1 hz).1
  refine RCFragJY.jp Js env ρ Δ V B _ _ ps own Bj Pre hps hpo hnd hownP hinh
    (fun y hy hyp => hpb y hyp hy) (fun l => ?_) (fun names vs hn hpre => ?_)
  · -- the continuation, with the join point in the context of the pass
    refine ihk own _ l hownd hownE hownP hownB Δ V hΔ hΔY hΔe hV hYe hEO ?_
    intro z hz hzo
    refine hlive z ?_ hzo
    unfold RC.live at hz ⊢
    rw [RC.fv]
    refine fv_mono k _ _ (fun j y hy => ?_) z hz
    unfold RC.Ctx.jpFV at hy
    simp only [List.find?_cons] at hy
    by_cases hj : d.fvarId = j
    · subst hj
      have : (d.fvarId == d.fvarId) = true := beq_self_eq_true _
      simp only [this, Option.map_some, Option.getD_some] at hy
      simp only [this, ite_true]
      have hy' := ((hom y).1 hy).2
      rw [← hb] at hy'
      exact hy'
    · have h1 : (d.fvarId == j) = false := beq_false_of_ne hj
      have h2 : (j == d.fvarId) = false := beq_false_of_ne fun e => hj e.symm
      simp only [h1] at hy
      simp only [h2, Bool.false_eq_true, ite_false]
      exact hy
  · -- the body
    have hpE := envB_param (M := env.vars) hn hpl hnd hpo
    refine fragJY_tail (ihb names vs hn hpre)
      (D := (jpParams d).filter fun x => !(RC.live C.toCtx d.value).contains x)
      (Δk := own ++ (jpParams d).filter fun x => (RC.live C.toCtx d.value).contains x) ?_ ?_ ?_ ?_ ?_
      (fun z hz => by cases hz) ?_ ?_ ?_
    · refine (List.Perm.append_right own (perm_filter_not (fun x => (RC.live C.toCtx d.value).contains x)
        (jpParams d))).trans ?_
      rw [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    · refine List.nodup_append.2 ⟨hownd, hnd.filter _, fun a ha c hc e => ?_⟩
      subst e
      exact hownP a ha (List.mem_filter.1 hc).1
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact hownB z hz
      · exact hpb z (List.mem_filter.1 hz).1
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨q, hq⟩ := hownE z hz
        refine ⟨q, ?_⟩
        show (foldVars _ env.vars)[z]? = _
        rw [foldVars_get_not _ _ _ (by rw [jpParams_fst (d := d) hn hpl]; exact hownP z hz)]; exact hq
      · exact hpE z (List.mem_filter.1 hz).1
    · intro z hz; exact hpE z (List.mem_filter.1 hz).1
    · intro z hz
      obtain ⟨q, hq⟩ := hYe z hz
      refine ⟨q, ?_⟩
      show (foldVars _ env.vars)[z]? = _
      rw [foldVars_get_not _ _ _ (by rw [jpParams_fst (d := d) hn hpl]; exact fun h => hpb z h hz)]
      exact hq
    · intro z q t hz
      rcases envB_cases hn hpl hnd hpo hz with ⟨hzp, rfl⟩ | ⟨_, hz'⟩
      · exact ⟨fun _ => hCp z hzp, fun _ => rfl⟩
      · exact hEO z q t hz'
    · intro z hz hzo
      by_cases hzp : z ∈ jpParams d
      · exact .inl (List.mem_append_right _ (List.mem_filter.2 ⟨hzp, List.contains_iff_mem.2 hz⟩))
      · rcases hlive z (hlv z hz hzp) hzo with h | h
        · exact .inl (List.mem_append_left _ ((hom z).2 ⟨h, (hbm z).2 ⟨hz, hzp⟩⟩))
        · exact .inr h

/-! ## Scalars -/

/-- The tail after a scalar `let` (of `y`): the decrements of the dead owned variables, then the
    pass's output with the live ones. -/
theorem fragJY_tailS {C : RCB.CtxB} {env env' : Compiler.Env} {ρ' : IEnv} {B : Nat}
    {k : Code .impure} {y : FVarId} {r : String} {w : Nat}
    (hv : env'.vars = env.vars.insert y (r, .u w))
    (ih : PassFragJB R Pg call Tx C Js env' ρ' B k) {Δ V : List FVarId}
    (hΔ : Δ.Nodup) (hΔY : ∀ z ∈ Δ, z ∉ C.bor) (hΔe : ∀ z ∈ Δ, InEnv env z)
    (hV : ∀ z ∈ V, InEnv env z) (hYe : ∀ z ∈ C.bor, InEnv env z) (hEO : EnvObjS C.toCtx env)
    (hyn : env.vars[y]? = none) (hyobj : C.isObj y = false)
    (hlive : ∀ z ∈ RC.live C.toCtx k, C.isObj z = true → z ≠ y → z ∈ Δ ∨ z ∈ C.bor) :
    RCFragJY R Pg call Tx C.bor Js env' ρ' Δ V B
      (RC.decs (Δ.filter fun x => !(RC.live C.toCtx k).contains x)
        (RCB.rcCodeB C (Δ.filter fun x => (RC.live C.toCtx k).contains x) k)) := by
  refine fragJY_tail ih (perm_filter_not _ Δ) (hΔ.filter _)
    (fun z hz => hΔY z (List.mem_filter.1 hz).1)
    (fun z hz => (hΔe z (List.mem_filter.1 hz).1).insertS hv ((hΔe z (List.mem_filter.1 hz).1).ne hyn))
    (fun z hz => (hΔe z (List.mem_filter.1 hz).1).insertS hv ((hΔe z (List.mem_filter.1 hz).1).ne hyn))
    (fun z hz => (hV z hz).insertS hv ((hV z hz).ne hyn))
    (fun z hz => (hYe z hz).insertS hv ((hYe z hz).ne hyn))
    (hEO.insertS hv hyobj) ?_
  intro z hz hzo
  have hzy : z ≠ y := fun e => by subst e; rw [hyobj] at hzo; cases hzo
  exact (hlive z hz hzo hzy).imp_left fun h => List.mem_filter.2 ⟨h, List.contains_iff_mem.2 hz⟩

theorem passFragJB_slit {C : RCB.CtxB} (hp : C.projB = false) {env : Compiler.Env} {ρ : IEnv} {B : Nat}
    {d : LetDecl .impure} {k : Code .impure} {l : LitValue} {n w : Nat}
    (hval : d.value = .lit l) (hl : litUInt l = some (n, w)) (hty : rtyOf d.type = .ok (.u w))
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = false)
    (ih : ∀ r, PassFragJB R Pg call Tx C Js { env with vars := env.vars.insert d.fvarId (r, .u w) }
      ((d.fvarId, .num n) :: ρ) B k) :
    PassFragJB R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  have hyΔ : d.fvarId ∉ Δ := InEnv.not_mem_of_none hΔe hyn
  have hyV : d.fvarId ∉ V := InEnv.not_mem_of_none hV hyn
  have hyY : d.fvarId ∉ C.bor := InEnv.not_mem_of_none hYe hyn
  have hhdr : RC.initHdr (.lit l) = none := by cases l <;> rfl
  rw [RCB.rcCodeB]
  simp only [hval, hp, RC.consumed, RCB.borUses, List.eraseDups_nil, List.filterMap_nil, RC.incs,
    initAfter_none hhdr, List.contains_nil, Bool.not_false, Bool.or_false, Bool.and_true, hyobj,
    Bool.false_and, Bool.false_eq_true, ite_false, List.append_nil]
  refine RCFragJY.slit Js env ρ Δ V B d _ l n w hval hl hty hyΔ hyV hyY fun r => ?_
  exact fragJY_tailS rfl (ih r) hΔ hΔY hΔe hV hYe hEO hyn hyobj
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo

/-- The pass on a scalar projection: `x` is owned or borrowed (live at the `let`), the dead owned
    variables are released after it. -/
theorem passFragJB_sproj {C : RCB.CtxB} (hp : C.projB = false) {env : Compiler.Env} {ρ : IEnv}
    {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {n off : Nat} {x : FVarId} {q : String} {w : Nat} {ci : CtorInfo}
    {objs : List IVal} {sc : List (Nat × Nat)} {v : Nat}
    (hval : d.value = .sproj n off x) (hty : rtyOf d.type = .ok (.u w))
    (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some (.ctor ci objs sc))
    (hv : (sc.find? (·.1 == n + off)).map (·.2) = some v)
    (hn : n = ctorWords ci) (hwid : scalarWidth R ci (n + off) = w / 8)
    (hss : off + w / 8 ≤ ci.ssize)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = false)
    (ih : ∀ r, PassFragJB R Pg call Tx C Js { env with vars := env.vars.insert d.fvarId (r, .u w) }
      ((d.fvarId, .num v) :: ρ) B k) :
    PassFragJB R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  have hxΔ : x ∈ Δ ∨ x ∈ C.bor := hlive x (live_letVars_mem (by rw [hval]; simp [RC.letVars]))
    (InEnv.objS (env := env) ⟨q, hq⟩ hEO)
  have hyΔ : d.fvarId ∉ Δ := InEnv.not_mem_of_none hΔe hyn
  have hyV : d.fvarId ∉ V := InEnv.not_mem_of_none hV hyn
  have hyY : d.fvarId ∉ C.bor := InEnv.not_mem_of_none hYe hyn
  have hhdr : RC.initHdr (.sproj n off x) = none := rfl
  rw [RCB.rcCodeB]
  simp only [hval, hp, RC.consumed, RCB.borUses, List.eraseDups_nil, List.filterMap_nil, RC.incs,
    initAfter_none hhdr, List.contains_nil, Bool.not_false, Bool.or_false, Bool.and_true, hyobj,
    Bool.false_and, Bool.false_eq_true, ite_false, List.append_nil]
  refine RCFragJY.sproj Js env ρ Δ V B d _ n off x q w ci objs sc v hval hty hw hq hx hv hn hwid hss
    (hxΔ.elim .inl fun h => .inr (.inr h)) hyΔ hyV hyY fun r => ?_
  exact fragJY_tailS rfl (ih r) hΔ hΔY hΔe hV hYe hEO hyn hyobj
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo

/-- The pass on a `usize` projection: as `passFragJB_sproj`. -/
theorem passFragJB_uproj {C : RCB.CtxB} (hp : C.projB = false) {env : Compiler.Env} {ρ : IEnv}
    {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {n : Nat} {x : FVarId} {q : String} {ci : CtorInfo}
    {objs : List IVal} {sc : List (Nat × Nat)} {v : Nat}
    (hval : d.value = .uproj n x) (hty : rtyOf d.type = .ok (.u 64))
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some (.ctor ci objs sc))
    (hv : (sc.find? (·.1 == n)).map (·.2) = some v) (hn : n < ctorWords ci)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = false)
    (ih : ∀ r, PassFragJB R Pg call Tx C Js { env with vars := env.vars.insert d.fvarId (r, .u 64) }
      ((d.fvarId, .num v) :: ρ) B k) :
    PassFragJB R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  have hxΔ : x ∈ Δ ∨ x ∈ C.bor := hlive x (live_letVars_mem (by rw [hval]; simp [RC.letVars]))
    (InEnv.objS (env := env) ⟨q, hq⟩ hEO)
  have hyΔ : d.fvarId ∉ Δ := InEnv.not_mem_of_none hΔe hyn
  have hyV : d.fvarId ∉ V := InEnv.not_mem_of_none hV hyn
  have hyY : d.fvarId ∉ C.bor := InEnv.not_mem_of_none hYe hyn
  have hhdr : RC.initHdr (.uproj n x) = none := rfl
  rw [RCB.rcCodeB]
  simp only [hval, hp, RC.consumed, RCB.borUses, List.eraseDups_nil, List.filterMap_nil, RC.incs,
    initAfter_none hhdr, List.contains_nil, Bool.not_false, Bool.or_false, Bool.and_true, hyobj,
    Bool.false_and, Bool.false_eq_true, ite_false, List.append_nil]
  refine RCFragJY.uproj Js env ρ Δ V B d _ n x q ci objs sc v hval hty hq hx hv hn
    (hxΔ.elim .inl fun h => .inr (.inr h)) hyΔ hyV hyY fun r => ?_
  exact fragJY_tailS rfl (ih r) hΔ hΔY hΔe hV hYe hEO hyn hyobj
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo

theorem passFragJB_scases {C : RCB.CtxB} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {cs : Cases .impure}
    {q : String} {w kv : Nat} {code₀ : Code .impure} {ρs : Nat → IEnv} {Bs : Nat → Nat}
    (hq : env.vars[cs.discr]? = some (q, .u w)) (hx : ρ.find? cs.discr = some (.num kv))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w)
    (halt : altForTag cs.alts.toList kv = some code₀)
    (ih0 : PassFragJB R Pg call Tx C Js env ρ B code₀)
    {Jss : Nat → List JpC}
    (ih : ∀ (j : Nat) (h : j < cs.alts.size), deadTail cs.alts[j].getCode = false →
      PassFragJB R Pg call Tx C (Jss j) env (ρs j) (Bs j) cs.alts[j].getCode) :
    PassFragJB R Pg call Tx C Js env ρ B (.cases cs) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  rw [rcCodeB_cases]
  have hd : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTailB C Δ a.getCode))).discr = cs.discr :=
    RCPass.updateAlts_discr _ _
  have ha : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTailB C Δ a.getCode))).alts =
      cs.alts.map fun a => RC.altWith a (altTailB C Δ a.getCode) := RCPass.updateAlts_alts _ _
  have hmem : ∀ c ∈ cs.alts.toList.map Alt.getCode, ∀ z ∈ RC.live C.toCtx c, C.isObj z = true →
      z ∈ Δ ∨ z ∈ C.bor := by
    intro c hc z hz hzo
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact hlive z (live_cases_alt (by simpa using hj) (by simpa using hz)) hzo
  refine RCFragJY.scases _ env ρ Δ V B _ q w kv (altTailB C Δ code₀) ρs (fun _ => Δ) (fun _ => V) Bs Jss
    (by rw [hd]; exact hq) (by rw [hd]; exact hx) ?_ ?_ ?_ ?_
  · intro j k hk
    rw [ha, Array.getElem?_map] at hk
    refine hw j k ?_
    cases h : cs.alts[j]? with
    | none => rw [h] at hk; cases hk
    | some a => rw [h] at hk; simpa [ctorTag?_altWith] using hk
  · rw [ha, Array.toList_map, altForTag_mapB, halt]; rfl
  · obtain ⟨a, ha', hac⟩ := altForTag_mem halt
    refine fragJY_altTail ih0 hΔ hΔY hΔe hV hYe hEO ?_
    exact hmem code₀ (List.mem_map.2 ⟨a, ha', hac⟩)
  · intro j hj hdt
    have hj' : j < cs.alts.size := by rw [ha] at hj; simpa using hj
    have e : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTailB C Δ a.getCode))).alts[j].getCode =
        altTailB C Δ cs.alts[j].getCode := by
      simp only [ha, Array.getElem_map, RCPass.altWith_getCode]
    rw [e] at hdt ⊢
    have hdt' : deadTail cs.alts[j].getCode = false := by
      cases h : deadTail cs.alts[j].getCode
      · rfl
      · rw [deadTail_altTailB h] at hdt; cases hdt
    exact fragJY_altTail (ih j hj' hdt') hΔ hΔY hΔe hV hYe hEO
      fun z hz hzo => hlive z (live_cases_alt hj' hz) hzo

/-- The borrowed pass on scalar `cases` with a derivation of the taken alternative only. -/
theorem passFragJB_scasesT {C : RCB.CtxB} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {cs : Cases .impure}
    {q : String} {w kv : Nat} {code₀ : Code .impure}
    (hq : env.vars[cs.discr]? = some (q, .u w)) (hx : ρ.find? cs.discr = some (.num kv))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w)
    (halt : altForTag cs.alts.toList kv = some code₀)
    (ih0 : PassFragJB R Pg call Tx C Js env ρ B code₀) :
    PassFragJB R Pg call Tx C Js env ρ B (.cases cs) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  rw [rcCodeB_cases]
  have hd : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTailB C Δ a.getCode))).discr = cs.discr :=
    RCPass.updateAlts_discr _ _
  have ha : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTailB C Δ a.getCode))).alts =
      cs.alts.map fun a => RC.altWith a (altTailB C Δ a.getCode) := RCPass.updateAlts_alts _ _
  have hmem : ∀ c ∈ cs.alts.toList.map Alt.getCode, ∀ z ∈ RC.live C.toCtx c, C.isObj z = true →
      z ∈ Δ ∨ z ∈ C.bor := by
    intro c hc z hz hzo
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact hlive z (live_cases_alt (by simpa using hj) (by simpa using hz)) hzo
  refine RCFragJY.scasesT _ env ρ Δ V B _ q w kv (altTailB C Δ code₀)
    (by rw [hd]; exact hq) (by rw [hd]; exact hx) ?_ ?_ ?_
  · intro j k hk
    rw [ha, Array.getElem?_map] at hk
    refine hw j k ?_
    cases h : cs.alts[j]? with
    | none => rw [h] at hk; cases hk
    | some a => rw [h] at hk; simpa [ctorTag?_altWith] using hk
  · rw [ha, Array.toList_map, altForTag_mapB, halt]; rfl
  · obtain ⟨a, ha', hac⟩ := altForTag_mem halt
    refine fragJY_altTail ih0 hΔ hΔY hΔe hV hYe hEO ?_
    exact hmem code₀ (List.mem_map.2 ⟨a, ha', hac⟩)

/-! ## The theorem -/

/-- **The borrowed pass's output with join points is in the J-Y fragment**: for source code with
    the source judgment `SrcLJB` (with the pass's context `C` and the enclosing join points `Js`),
    the output `rcCodeB C Δ c` of the pass (counted headers, `C.init`; projections of borrowed
    variables incremented, `C.projB = false`) is in `RCFragJY` with the borrowed variables `C.bor`,
    for every owned list `Δ` without repetitions and disjoint from `C.bor` such that every live
    object variable of `c` is owned or borrowed, and every accessible list `V`, where the variables
    of `Δ`, `V` and `C.bor` are objects of the environment, whose variables are objects exactly
    when the context says so. -/
theorem rcCodeB_fragJY {C : RCB.CtxB} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {c : Code .impure}
    (h : SrcLJB R Pg call C Js env ρ B c) :
    C.init = true → C.projB = false → PassFragJB R Pg call Tx C Js env ρ B c := by
  induction h with
  | ret C Js env ρ B x q w hq hx hfc hBx => intro _ _; exact passFragJB_ret hq hx hfc hBx
  | oproj C Js env ρ B d k i x q ci objs sc w hval hty hq hx htag hw hfc hyn hyobj hB _ ih =>
    intro hinit hp; exact passFragJB_oproj hp hval hty hq hx htag hw hfc hyn hyobj hB fun r => ih r hinit hp
  | cases C Js env ρ B cs q ci os sc code₀ ρs Bs Jss hq hx hw halt _ _ ih0 ih =>
    intro hinit hp
    exact passFragJB_cases hq hx hw halt (ih0 hinit hp) fun j hj hdt => ih j hj hdt hinit hp
  | casesT C Js env ρ B cs q ci os sc code₀ hq hx hw halt _ ih0 =>
    intro hinit hp
    exact passFragJB_casesT hq hx hw halt (ih0 hinit hp)
  | ctor C Js env ρ xs B d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyn hyobj
      hB _ ih =>
    intro hinit hp
    exact passFragJB_ctor hinit hp hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyn hyobj hB
      fun r => ih r hinit hp
  | call C Js env ρ xs B Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps hlen hpar hfl
      hspec hpre hyn hyobj hB _ ih =>
    intro hinit hp
    exact passFragJB_call hp hval hty hargs hxv hxo hsig hps hlen hpar hfl hspec hpre hyn hyobj hB
      fun r w hw => ih r w hw hinit hp
  | callR C Js env ρ xs B Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps hlen hpar hfl
      hspec hpre hyn hyobj hB _ ih =>
    intro hinit hp
    exact passFragJB_callR hp hval hty hargs hxv hxo hsig hps hlen hpar hfl hspec hpre hyn hyobj hB
      fun r w hw hcd => ih r w hw hcd hinit hp
  | lit C Js env ρ B d k n hval hn hty hyn hyobj hB _ ih =>
    intro hinit hp; exact passFragJB_lit hp hval hn hty hyn hyobj hB fun r => ih r hinit hp
  | erased C Js env ρ B d k hval hty hyn hyobj hB _ ih =>
    intro hinit hp; exact passFragJB_erased hp hval hty hyn hyobj hB fun r => ih r hinit hp
  | ctor0 C Js env ρ B d k ci args hval hty hsz hz htag hyn hyobj hB _ ih =>
    intro hinit hp; exact passFragJB_ctor0 hp hval hty hsz hz htag hyn hyobj hB fun r => ih r hinit hp
  | slit C Js env ρ B d k l n w hval hl hty hyn hyobj _ ih =>
    intro hinit hp; exact passFragJB_slit hp hval hl hty hyn hyobj fun r => ih r hinit hp
  | sproj C Js env ρ B d k n off x q w ci objs sc v hval hty hw hq hx hv hn hwid hss hyn hyobj _ ih =>
    intro hinit hp
    exact passFragJB_sproj hp hval hty hw hq hx hv hn hwid hss hyn hyobj fun r => ih r hinit hp
  | uproj C Js env ρ B d k n x q ci objs sc v hval hty hq hx hv hn hyn hyobj _ ih =>
    intro hinit hp
    exact passFragJB_uproj hp hval hty hq hx hv hn hyn hyobj fun r => ih r hinit hp
  | scases C Js env ρ B cs q w kv code₀ ρs Bs Jss hq hx hw halt _ _ ih0 ih =>
    intro hinit hp
    exact passFragJB_scases hq hx hw halt (ih0 hinit hp) fun j hj hdt => ih j hj hdt hinit hp
  | scasesT C Js env ρ B cs q w kv code₀ hq hx hw halt _ ih0 =>
    intro hinit hp
    exact passFragJB_scasesT hq hx hw halt (ih0 hinit hp)
  | jmp C Js env ρ B s j args xs vs ps hs hjp hps hlen hargs hxo hxv hρj hxl hpre hB henv hown hρ'
      hfv hfl hnd hob hbe =>
    intro _ _
    exact passFragJB_jmp hs hjp hps hlen hargs hxo hxv hρj hxl hpre hB henv hown hρ' hfv hfl hnd hob hbe
  | jp C Js env ρ B d k ps Bj Pre hps hpo hnd hCp hinh hpb hlv _ _ ihk ihb =>
    intro hinit hp
    exact passFragJB_jp hps hpo hnd hCp hinh hpb hlv
      (fun own body l h1 h2 h3 h4 => ihk own body l h1 h2 h3 h4 hinit hp)
      (fun names vs hn hpre => ihb names vs hn hpre hinit hp)

/-! ## Declarations -/

/-- **The body of a declaration after the borrowed pass, with join points**: for a declaration
    whose parameters are objects (distinct), whose flags in the signature `S` are `fl`, whose body's
    free variables are parameters, with `SrcLJB` for the body (under the pass's context
    `declCtxB P S d true false`, no enclosing join points), the body of `rcDeclB P S d true false`
    (`altTailB … (selT fl (declParams d)) b`, `rcDeclB_eq`) is in `RCFragJY` with the borrowed
    parameters `selF fl (declParams d)` and the owned parameters `selT fl (declParams d)`. -/
theorem rcDeclB_fragJY {P : IProg} {S : RCB.Sig} {d : Decl .impure} {b : Code .impure}
    {tys : List RTy} {fl : List Bool} {k : Nat} (htl : tys.length = d.params.size)
    (hobj : ∀ t ∈ tys, t = .obj) (hnd : (declParams d).Nodup)
    (hC : ∀ z ∈ declParams d, (RC.declCtx P d true).isObj z = true)
    (hS : S.flags d.name = some fl) (hfl : fl.length = d.params.size)
    (hfv : ∀ z ∈ RC.live (RCB.declCtxB P S d true false).toCtx b, z ∈ declParams d)
    {ρ : IEnv} {B : Nat}
    (h : SrcLJB R Pg call (RCB.declCtxB P S d true false) [] (paramEnv d tys k) ρ B b) :
    RCFragJY R Pg call Tx (selF fl (declParams d)) [] (paramEnv d tys k) ρ (selT fl (declParams d)) []
      B (altTailB (RCB.declCtxB P S d true false) (selT fl (declParams d)) b) := by
  have hbor := declCtxB_bor (init := true) (projB := false) hC hS hfl
  have hS' := rcCodeB_fragJY (Tx := Tx) h rfl rfl
  have hin := paramEnv_inEnv (k := k) htl hobj hnd
  have hlenp : (declParams d).length ≤ fl.length := by simp [declParams, hfl]
  have h := fragJY_altTail hS' (Δ := selT fl (declParams d)) (V := []) (nodup_selT hnd)
    (fun z hz => by rw [hbor]; exact not_mem_selF_of_mem_selT hnd hz)
    (fun z hz => hin z (mem_of_mem_selT hz)) (fun z hz => by cases hz)
    (fun z hz => by rw [hbor] at hz; exact hin z (mem_of_mem_selF hz))
    (paramEnv_envObj (C := (RCB.declCtxB P S d true false).toCtx) htl hobj hnd hC).toS
    (fun z hz _ => by
      rw [hbor]
      exact mem_selT_or_selF fl (declParams d) hlenp z (hfv z hz))
  rw [hbor] at h
  exact h

/-- **The knot's hypothesis for the borrowed pass's output with join points**: `rcDeclB_fragJY`
    under the callee's specification with flags, the hypothesis `hF` of `callSpecCBY_knotJ` (and of
    `compileDecl_cntJY_correct`) for the body of `rcDeclB P S d true false`. -/
theorem rcDeclB_hFJ {P : IProg} {S : RCB.Sig} {f : Name} {d : Decl .impure} {b : Code .impure}
    {tys : List RTy} {fl : List Bool} (htl : tys.length = d.params.size)
    (hobj : ∀ t ∈ tys, t = .obj) (hnd : (declParams d).Nodup)
    (hC : ∀ z ∈ declParams d, (RC.declCtx P d true).isObj z = true)
    (hS : S.flags d.name = some fl) (hfl : fl.length = d.params.size)
    (hfv : ∀ z ∈ RC.live (RCB.declCtxB P S d true false).toCtx b, z ∈ declParams d)
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hSrc : ∀ c : CallOracle, CallSpecCB R Pg c f fl Bf Pre →
      ∀ (vs : List IVal), vs.length = d.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre vs →
      ∀ k, SrcLJB R Pg c (RCB.declCtxB P S d true false) [] (paramEnv d tys k)
        (bindParams [] (declParams d) vs) (Bf vs) b) :
    ∀ c : CallOracle, CallSpecCB R Pg c f fl Bf Pre →
      ∀ (Tx : List Nat) (vs : List IVal), vs.length = d.params.size →
      (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragJY R Pg c Tx (selF fl (declParams d)) [] (paramEnv d tys k)
        (bindParams [] (declParams d) vs) (selT fl (declParams d)) [] (Bf vs)
        (altTailB (RCB.declCtxB P S d true false) (selT fl (declParams d)) b) :=
  fun c hspec Tx vs hlen hfc hpre k =>
    rcDeclB_fragJY (Tx := Tx) htl hobj hnd hC hS hfl hfv (hSrc c hspec vs hlen hfc hpre k)

end PureVeir.Proof
