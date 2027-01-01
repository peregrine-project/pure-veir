module

public import PureVeir.Proof.Gate.EmitOk
public import PureVeir.Proof.Gate.Out
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The emitter succeeds on the declared functions of reset and reuse

The worklist of the emitter compiles the declarations of the functions of reset and reuse before it puts the functions of the
runtime in their place. Their bodies return a parameter or a constructor of parameters. `LinG T c`: `c` is such code with counts,
and its variables are in `T`. The passes keep this form, and the emitter succeeds on it (`ProgOK.sk_ok`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcMain.Live.Reu (Sk skName skArity semName)
open PureVeir.Proof.RcRlink (Kd shSk shNm)

/-- Code of constructors, counts and a `return`, on object variables of `T`. -/
inductive LinG : List FVarId → Code .impure → Prop
  | ret (T : List FVarId) (x : FVarId) : x ∈ T → LinG T (.return x)
  | «let» (T : List FVarId) (d : LetDecl .impure) (k : Code .impure) (ci : CtorInfo) (xs : List FVarId) :
      d.value = .ctor ci (xs.map Arg.fvar).toArray → rtyOf d.type = .ok .obj → xs.length = ci.size → ci.usize = 0 →
      ci.ssize = 0 → (∀ x ∈ xs, x ∈ T) → LinG (d.fvarId :: T) k → LinG T (.let d k)
  | inc (T : List FVarId) (x : FVarId) (n : Nat) (cc pp : Bool) (k : Code .impure) (h : Purity.impure = .impure) :
      x ∈ T → LinG T k → LinG T (.inc x n cc pp k h)
  | dec (T : List FVarId) (x : FVarId) (n : Nat) (cc pp : Bool) (o : Option Nat) (k : Code .impure)
      (h : Purity.impure = .impure) : x ∈ T → LinG T k → LinG T (.dec x n cc pp o k h)

theorem LinG.lin {T : List FVarId} {c : Code .impure} (h : LinG T c) : Lin c := by
  induction h with
  | ret => exact .ret _
  | «let» T d k ci xs hv _ _ _ _ _ _ ih => exact .let _ _ (by rw [hv]; rfl) ih
  | inc _ _ _ _ _ _ _ _ _ ih => exact .inc _ _ _ _ _ _ ih
  | dec _ _ _ _ _ _ _ _ _ _ ih => exact .dec _ _ _ _ _ _ _ ih

theorem LinG.decs {T : List FVarId} {k : Code .impure} (hk : LinG T k) : ∀ xs : List FVarId, (∀ x ∈ xs, x ∈ T) →
    LinG T (RC.decs xs k)
  | [], _ => hk
  | x :: xs, h => .dec _ _ _ _ _ _ _ _ (h x List.mem_cons_self) (hk.decs xs fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem LinG.incs {T : List FVarId} {k : Code .impure} (hk : LinG T k) : ∀ xs : List (FVarId × Nat), (∀ q ∈ xs, q.1 ∈ T) →
    LinG T (RC.incs xs k)
  | [], _ => hk
  | (x, n) :: xs, h => by
    have ih := hk.incs xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [RC.incs]
    split
    · exact ih
    · exact .inc _ _ _ _ _ _ _ (h (x, n) List.mem_cons_self) ih

/-- **The counting pass keeps the form.** -/
theorem LinG.rcCodeB {T : List FVarId} {c : Code .impure} (h : LinG T c) : ∀ (C : RCB.CtxB) (Δ : List FVarId),
    (∀ x ∈ Δ, x ∈ T) → LinG T (RCB.rcCodeB C Δ c) := by
  induction h with
  | ret T x hx =>
    intro C Δ hΔ
    rw [RCB.rcCodeB]
    unfold RCB.settleB
    refine LinG.decs (LinG.incs (LinG.incs (.ret _ _ hx) _ fun q hq => ?_) _ fun q hq => ?_) _ fun y hy =>
      hΔ y (List.mem_filter.1 hy).1
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hq
      have h1 := List.mem_eraseDups.1 (List.mem_filter.1 hy).1
      split at h1
      · cases List.mem_singleton.1 h1; exact hx
      · cases h1
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hq; exact hΔ y hy
  | «let» T d k ci xs hv ht hl hu hs hx hk ih =>
    intro C Δ hΔ
    rw [RCB.rcCodeB]
    dsimp only
    have hc : ∀ z ∈ RC.consumed C.toCtx d.value, z ∈ T := fun z hz => by
      have := consumed_sub hz
      rw [hv] at this
      obtain ⟨a, ha, h1⟩ := List.mem_flatMap.1 (show z ∈ RC.argsVars (xs.map Arg.fvar).toArray from this)
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (show a ∈ xs.map Arg.fvar from ha)
      cases List.mem_singleton.1 h1; exact hx _ hy
    refine LinG.incs (.let _ _ _ ci xs hv ht hl hu hs hx ?_) _ fun q hq => ?_
    · have hin : ∀ {v : LetValue .impure} {k' : Code .impure}, LinG (d.fvarId :: T) k' →
          LinG (d.fvarId :: T) (RC.initAfter C.toCtx d.fvarId v k') := fun hk' => by
        unfold RC.initAfter
        split
        · split
          · exact .inc _ _ _ _ _ _ _ List.mem_cons_self hk'
          · exact hk'
        · exact hk'
      refine hin ?_
      have hsp : ∀ (c1 c2 : Bool) {k' : Code .impure}, LinG (d.fvarId :: T) k' → LinG (d.fvarId :: T)
          (if c1 = true then RC.mkDec d.fvarId k' else if c2 = true then RC.mkInc d.fvarId 1 k' else k') := by
        intro c1 c2 k' h2
        split
        · exact .dec _ _ _ _ _ _ _ _ List.mem_cons_self h2
        · split
          · exact .inc _ _ _ _ _ _ _ List.mem_cons_self h2
          · exact h2
      refine hsp _ _ ((ih _ _ fun x hx => ?_).decs _ fun x hx => List.mem_cons_of_mem _ ?_)
      · rcases List.mem_append.1 hx with hx | hx
        · exact List.mem_cons_of_mem _ (hΔ x (List.mem_filter.1 hx).1)
        · have h1 : ∀ (c : Bool), x ∈ (if c = true then [d.fvarId] else []) → x = d.fvarId := by
            intro c h; cases c
            · cases h
            · exact List.mem_singleton.1 h
          rw [h1 _ hx]; exact List.mem_cons_self
      · exact hΔ x (List.mem_filter.1 hx).1
    · obtain ⟨z, hz, h1⟩ := List.mem_filterMap.1 hq
      have hz := hc z (List.mem_eraseDups.1 hz)
      split at h1
      · cases h1; exact hz
      · split at h1
        · cases h1; exact hz
        · cases h1
  | inc T x n cc pp k h hx hk _ => intro C Δ _; rw [RCB.rcCodeB] <;> first | exact .inc _ _ _ _ _ _ _ hx hk | simp
  | dec T x n cc pp o k h hx hk _ => intro C Δ _; rw [RCB.rcCodeB] <;> first | exact .dec _ _ _ _ _ _ _ _ hx hk | simp

theorem LinG.markTail {T : List FVarId} {c : Code .impure} (self : Name) (h : LinG T c) : LinG T (RCB.markTail self c) := by
  induction h with
  | ret T x hx => rw [RCB.markTail] <;> first | exact .ret _ _ hx | simp
  | «let» T d k ci xs hv ht hl hu hs hx _ ih =>
    rw [RCB.markTail.eq_def]
    dsimp only
    split
    · rename_i h1 _; rw [hv] at h1; cases h1
    · rw [if_neg (by simp)]; exact .let _ _ _ ci xs hv ht hl hu hs hx ih
  | inc _ _ _ _ _ _ _ hx h ih => rw [RCB.markTail] <;> first | exact .inc _ _ _ _ _ _ _ hx h | simp
  | dec _ _ _ _ _ _ _ _ hx h ih => rw [RCB.markTail] <;> first | exact .dec _ _ _ _ _ _ _ _ hx h | simp

/-- **The emitter succeeds on code of this form.** -/
theorem LinG.ok {ctx : FnCtx} (hl : ctx.loop = none) (hr : ctx.selfRet = .obj) {T : List FVarId} {c : Code .impure}
    (h : LinG T c) : ∀ {Γ : TEnv} {env : Compiler.Env}, (∀ x ∈ T, Γ.find x = some .obj) → EnvG Γ env →
    GOk ctx (genCode env c) := by
  induction h with
  | ret T x hx =>
    intro Γ env hT hE
    rw [genCode]
    refine GOk.varG hE (hT x hx) fun s => ?_
    refine GOk.bind_det (a := ctx) (fun _ _ => rfl) ?_
    simp only [hr, coerce_self, pure_bind]
    exact GOk.terminate _
  | «let» T d k ci xs hv ht hsz hu hs hx _ ih =>
    intro Γ env hT hE
    refine genCode_let_ok hl ht ?_ fun r env' h1 h2 => ih (Γ := (d.fvarId, .obj) :: Γ) (fun x hx => ?_) (hE.insert h1)
    · rw [hv]
      have hsz' : (xs.map (Arg.fvar (pu := .impure))).toArray.size = ci.size := by simpa using hsz
      simp only [genLet, hsz', bne_self_eq_false, Bool.false_eq_true, ite_false, coerce_self, hu, hs, beq_self_eq_true,
        Bool.and_true]
      split
      · exact GOk.boxConst _
      · refine GOk.bind (GOk.allocObj _ _ _) fun p => GOk.bind (GOk.forRange fun k hk => ?_) fun _ => GOk.pure _
        exact GOk.bind (argsG hE (xs := xs) rfl (fun x hx' => hT x (hx x hx')) _ (by simp)) fun _ =>
          GOk.bind (GOk.storeAt _ _ _ _) fun _ => GOk.pure _
    · rw [TEnv.find_cons]
      split
      · rfl
      · rename_i hne
        exact hT x ((List.mem_cons.1 hx).resolve_left fun e => hne (by simp [e]))
  | inc T x n cc pp k h hx _ ih => intro Γ env hT hE; exact genCode_inc_ok hE (hT x hx) (ih hT hE)
  | dec T x n cc pp o k h hx _ ih => intro Γ env hT hE; exact genCode_dec_ok hE (hT x hx) (ih hT hE)

/-! ## The declarations -/

variable {Es : List MemCall} {Ds : List (Decl .impure)} {root : Name} {Bs : List Name} {K : Kd}

theorem rrDecl_ling (f : Name) (k : Nat) : LinG (declParams (RCB.rrDecl f (k + 1))) (.return ⟨.num (f ++ `p) 0⟩) := by
  refine .ret _ _ ?_
  simp [declParams, RCB.rrDecl]

theorem shD_ling {rrd : Bool} (q : Nat × Option Nat) : ∃ b, (shD rrd q).value = .code b ∧ LinG (declParams (shD rrd q)) b := by
  obtain ⟨n, _ | t⟩ := q
  · exact ⟨_, rfl, rrDecl_ling _ 0⟩
  · cases rrd
    · exact ⟨_, rfl, rrDecl_ling _ n⟩
    · refine ⟨_, rfl, .let _ _ _ (RCB.reuseCI t n) ((List.range n).map fun i =>
        (⟨.num (RCB.reuseName t n ++ `p) (i + 1)⟩ : FVarId)) rfl rfl (by simp [RCB.reuseCI]) rfl rfl (fun x hx => ?_)
        (.ret _ _ List.mem_cons_self)⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      have hi := List.mem_range.1 hi
      simp only [declParams, shD, ite_true, RCB.ctorDeclRR, List.map_map]
      exact List.mem_map.2 ⟨i + 1, List.mem_range.2 (by omega), rfl⟩

/-- The declaration of a function of reset or reuse, with the form of its body. -/
theorem ProgOK.p4_ling (h : ProgOK Es Ds root Bs K.rrd) {s : Sk} (hs : s ∈ sks Es Ds root K) {d : Decl .impure}
    (hd : (p4 Es Ds root K).decl? (skName s) = some d) : ∃ b, d.value = .code b ∧ LinG (declParams d) b := by
  rcases mem_sks.1 hs with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · obtain ⟨b, h1, h2⟩ := shD_ling (rrd := K.rrd) q
    have h3 : LinG (declParams (shD K.rrd q)) (rcB (s1 Es Ds root K.rrd) (sg Es Ds root K.rrd) (shD K.rrd q) b) := by
      have h4 : ∀ (C : RC.Ctx), ∀ x ∈ RC.objParams C (shD K.rrd q).params, x ∈ declParams (shD K.rrd q) := fun C x hx => by
        obtain ⟨p, hp, h5⟩ := List.mem_filterMap.1 hx
        split at h5
        · cases h5; exact List.mem_map.2 ⟨p, hp, rfl⟩
        · cases h5
      unfold rcB
      exact (h2.rcCodeB _ _ fun x hx => h4 _ x (List.mem_filter.1 (List.mem_filter.1 hx).1).1).decs _
        fun x hx => h4 _ x (List.mem_filter.1 (List.mem_filter.1 hx).1).1
    have h5 : (p2 Es Ds root K).decl? (shNm q) = some { shD K.rrd q with
        value := .code (rcB (s1 Es Ds root K.rrd) (sg Es Ds root K.rrd) (shD K.rrd q) b) } := by
      rw [p2_decl, h.p1_rt hq, Option.map_some, rcDeclB_code h1, ← rcB_st]
    rw [shSk_name, p4_decl, r3_some (h.reach1.2 q hq) h5] at hd
    have h6 : rmD (mkK K) { shD K.rrd q with
        value := .code (rcB (s1 Es Ds root K.rrd) (sg Es Ds root K.rrd) (shD K.rrd q) b) } = { shD K.rrd q with
        value := .code (rcB (s1 Es Ds root K.rrd) (sg Es Ds root K.rrd) (shD K.rrd q) b) } := by
      unfold rmD
      split
      · dsimp only; rw [h3.lin.rmCode_nil]
      · rfl
    rw [h6, Option.map_some, markTailD_code rfl] at hd
    cases hd
    exact ⟨_, rfl, h3.markTail _⟩
  · obtain ⟨d', b, h1, h2, h3, -⟩ := h.p4_sk hs
    rw [h1] at hd; cases hd
    have hne := h.mask_ne q hq
    have hn : (p2 Es Ds root K).decl? (RCB.resetMName q.1 q.2) = none := by
      rw [p2_decl, stP_none.1 (h.env.noM _ _)]; rfl
    rw [skName_mask hne, p4_decl, r3_none hn] at h1
    obtain ⟨d0, h4, rfl⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨q', -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h4)
    rw [markTailD_code rfl]
    exact ⟨_, rfl, (rrDecl_ling _ 0).markTail _⟩

/-- **The emitter succeeds on the declaration of a function of reset or reuse**, in every program. -/
theorem ProgOK.sk_ok (h : ProgOK Es Ds root Bs K.rrd) {s : Sk} (hs : s ∈ sks Es Ds root K) {d : Decl .impure}
    (hd : (p4 Es Ds root K).decl? (skName s) = some d) (Q : IProg) (ms : ModState) :
    ∃ fn ms', Compiler.compileDecl Q ms d = .ok (fn, ms') := by
  obtain ⟨b, h1, h2⟩ := h.p4_ling hs hd
  obtain ⟨d', b', h3, h4, h5, -, h6⟩ := h.p4_sk hs
  rw [hd] at h3; cases h3
  rw [h1] at h5; cases h5
  refine compileDecl_of_code (ts := List.replicate d.params.toList.length .obj) h1 ?_
    (fun t ht => (List.mem_replicate.1 ht).2) h4.res h6 (fun env hE => h2.ok rfl rfl (fun x hx => ?_) hE) ms
  · have : ∀ l : List (Param .impure), (∀ p ∈ l, rtyOf p.type = .ok .obj) →
        l.mapM (fun p => rtyOf p.type) = .ok (List.replicate l.length .obj) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons p l ih =>
        intro hl
        rw [List.mapM_cons, hl p List.mem_cons_self, ih fun q hq => hl q (List.mem_cons_of_mem _ hq)]
        rfl
    exact this _ h4.par
  · rw [tParams_find, ite_eq_left hx]

end PureVeir.Proof.RcMain.Gate
