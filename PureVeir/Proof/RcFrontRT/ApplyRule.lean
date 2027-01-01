module

public import PureVeir.Proof.RcFrontRT.ApplyBase
public import PureVeir.Proof.RcFrontRT.PapMain
public import PureVeir.Proof.RcFrontRT.Src
public import PureVeir.Proof.RcFrontRT.RulesT
public import PureVeir.Proof.SimClo
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The rules of a call and of an application, for callees that need the symbols of closures

The rules of `RulesB.lean` ask for `CallSpecCB`, which holds from every memory. A callee that builds a closure returns only from a memory with the
symbol of that closure, so here the specification is `CallSpecS` or `ApplySpecT` with the symbols `S`, and the start memory `M` of the code has `S`.

* `CallPost`: the state after a call with the result `w`.
* `sim_fapS_cntJ`: `let y := f xs`. **`sim_appS_cntJ`**: `let y := h x` for a variable `h`, through `pg_apply_1`.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet.Tok

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free

attribute [local instance] rankAny

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} [NumM] [LiveB] [Lm : LimB] [BorB] {Φ : List MBlock → Prop}
  {R : RtCtx} [NoKinds R] [CntR R] {Pg : IProg} {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv}
  {O V : List FVarId} {W : List (FVarId × Nat)} {Tx : List Nat} {B Bk : Bud} {w : IVal} {S : List ByteArray}

/-- The state after a call: the variables `O` are still owned, and the result `w` is at the address `p`. -/
def CallPost (R : RtCtx) (M : MemoryState) (env : Compiler.Env) (ρ : IEnv) (O : List FVarId) (W : List (FVarId × Nat)) (Tx : List Nat)
    (Bk : Bud) (w : IVal) (regs : Regs) (p : Nat) (m : MemoryState) : Prop :=
  ∃ L' m₀ U D G K, ListRel (VarAddr env regs) O L' ∧ VS R M O [] W env ρ regs K G m₀ ∧ CountViewD (U.map CEnt.a) D m₀ m ∧ HeapInv m₀ ∧
    RObj R m₀ w p ∧ CHeap K U m G (p :: (L' ++ Tx)) ∧ CClosed G (p :: (L' ++ Tx)) ∧ Fits G (p :: (L' ++ Tx)) Bk m

/-- The state after a call, from what the callee gives. -/
theorem CallPost.of_ret {O₁ : List FVarId} {K G : List CEnt} {D Tk L' : List Nat} {m m₀ : MemoryState} {regs : Regs}
    {r : MemoryState × Array RuntimeValue} (hTx : ∀ a ∈ BorB.T0, a ∈ Tx)
    (hRC : ∀ x v, x ∈ O ∨ x ∈ BorB.Y → ρ.find? x = some v → IVal.FirstClass v → SVal v)
    (hL : ListRel (VarAddr env regs) O L') (hO : ∀ x ∈ O, x ∈ O₁) (hvs : VS R M O₁ V W env ρ regs K G m₀)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hch : CHeap K U m G Tk) (hcl : CClosed G Tk) (hT : ∀ a ∈ L' ++ Tx, a ∈ Tk)
    (h : RetOK R K G (L' ++ Tx) m₀ Bk w r) :
    ∃ p, r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧ CallPost R M env ρ O W Tx Bk w regs p r.1 := by
  obtain ⟨p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hb'⟩ := h
  refine ⟨p, hr2, hplt, L', m₀', U', D', G', K, hL, ?_, hv', hinv', hrw, hch', hcl', hb'⟩
  exact hvs.keep (T := L' ++ Tx) hv hch.toCHeapX hcl (fun b hb => List.mem_append_right _ (hTx b hb)) hT hext
    (fun x hx => .inl (hO x (hx.elim id fun h => by cases h)))
    (fun x hx a hxa => by
      obtain ⟨p', hp', hxp⟩ := forall₂_mem hL (hx.elim id fun h => by cases h)
      rw [hxa.unique hxp]; exact List.mem_append_left _ hp')
    (fun x v hx => hRC x v (hx.imp (fun h => h.elim id fun h => by cases h) id))

omit [NumM] [LiveB] Lm [NoKinds R] [CntR R] in
/-- The address of a register, read back. -/
theorem robj_ofNat {m : MemoryState} {v : IVal} {a : Nat} (h : a < 2 ^ 64) : RObj R m v (UInt64.ofNat a).toNat = RObj R m v a := by
  rw [show (UInt64.ofNat a).toNat = a from UInt64.toNat_ofNat_of_lt h]

omit [CntR R] in
/-- The continuation after a call. -/
theorem CallPost.cont {y : FVarId} {k : Code .impure} (hyO : y ∉ O) (hyY : y ∉ BorB.Y) (hyW : y ∉ W.map Prod.fst)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert y (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert y (r, .obj) } ((y, w) :: ρ) (y :: O) [] W Tx Bk) Q) (r : String) :
    CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert y (r, .obj) } k)
      (fun _ n regs m => ∃ n₀ regs₀ p, n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ NamesBelow env n₀ ∧
        regs r = some (.addr (.val ⟨UInt64.ofNat p⟩)) ∧ p < 2 ^ 64 ∧ CallPost R M env ρ O W Tx Bk w regs₀ p m) Q := by
  refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
  rintro bs n regs m ⟨n₀, regs₀, p, hle, hold, hag, hnb, hr, hplt, L', m₀, U, D, G, K, hL, hvs, hv, hinv, hrw, hch, hcl, hb⟩
  have hrv : Rv R m₀ .obj w (.addr (.val ⟨UInt64.ofNat p⟩)) := (robj_ofNat hplt).mpr hrw
  exact ⟨U, namesBelow_let hnb hle hold, p :: L', [], .cons ⟨r, by simp, hr, hplt⟩
      (listRel_imp_mem hL fun z hz q h => h.let (fun e => hyO (e ▸ hz)) hnb hag), .nil, m₀, D, G, K, hv, hinv,
    hvs.let hv (fun e he => ⟨_, hch.obj e he⟩) hnb (Extends.refl _) hag hr hrv hyY hyW (fun _ h => h), hch, hcl, hb,
    fun _ h => by cases h⟩

omit [NumM] [LiveB] Lm [NoKinds R] [CntR R] in
/-- The relation of a variable of the invariant with its register. -/
theorem robj_of_vs {O₁ : List FVarId} {K G : List CEnt} {m₀ : MemoryState} {regs : Regs} (hvs : VS R M O₁ V W env ρ regs K G m₀)
    {x : FVarId} {v : IVal} {a : Nat} (hacc : Acc (O₁ ++ V) env x) (hx : ρ.find? x = some v) (hfc : IVal.FirstClass v)
    (ha : VarAddr env regs x a) : RObj R m₀ v a := by
  obtain ⟨q, hq, hr, hlt⟩ := ha
  obtain ⟨s', t', rv, hs', hr', hrel⟩ := hvs.1 _ _ hacc hx hfc
  rw [hq] at hs'; cases hs'
  rw [hr] at hr'; cases hr'
  exact (robj_ofNat hlt).mp hrel

/-- **The rule of a call** of a function with the specification `CallSpecS`, at a call that returns `w`. -/
theorem sim_fapS_cntJ {Bf : List IVal → Bud} {Pre : List IVal → Prop} {d : LetDecl .impure} {k : Code .impure} {f : Name}
    {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal} {fd : Decl .impure} {ps : List RTy} {fl : List Bool} {n : Nat}
    (hprog : ctx.prog = Pg) (hloop : ctx.loop = none) (hval : d.value = .fap f args) (hty : rtyOf d.type = .ok .obj)
    (hargs : args.toList = xs.map Arg.fvar) (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) (hsig : SigT Pg f fd ps .obj) (hps : ∀ t ∈ ps, t = .obj)
    (hlen : xs.length = ps.length) (hspec : CallSpecS S R Pg call f fl Bf Pre) (hS : SymIn S M) (hpre : Pre vs)
    (hcd : callDecl Pg n f vs = .ok w) (hfl : fl.length = ps.length) (hbor : ∀ x ∈ selF fl xs, x ∈ O ∨ x ∈ BorB.Y)
    (hRC : ∀ x v, x ∈ O ∨ x ∈ BorB.Y → ρ.find? x = some v → IVal.FirstClass v → SVal v) (hTx : ∀ a ∈ BorB.T0, a ∈ Tx)
    (hyO : d.fvarId ∉ O) (hyY : d.fvarId ∉ BorB.Y) (hyW : d.fvarId ∉ W.map Prod.fst) (hB : Bf vs + Bk ≤ B)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) (d.fvarId :: O) [] W Tx Bk) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ (selT fl xs ++ O) V W Tx B) Q := by
  refine sim_fapG (Post := CallPost R M env ρ O W Tx Bk w) hprog hloop hval hty hargs hxo hsig hps hlen (fun _ _ _ _ h => h.1)
    (fun bs n₀ regs m ⟨hnb, L, Bw, hL, hV, m₀, D, G, K, hv, hinv, hvs, hch, hcl, hb, hBw⟩ => ?_) (CallPost.cont hyO hyY hyW ihk)
  obtain ⟨LT, L', rfl, hLT, hLO⟩ := listRel_append_split hL
  have hacc : ∀ x ∈ xs, Acc ((selT fl xs ++ O) ++ V) env x := fun x hx => by
    rcases mem_selT_or_selF fl xs (by omega) x hx with h | h
    · exact .inl (List.mem_append_left _ (List.mem_append_left _ h))
    · rcases hbor x h with h | h
      · exact .inl (List.mem_append_left _ (List.mem_append_right _ h))
      · exact .inr (.inl h)
  obtain ⟨Lxs, hLx⟩ := listRel_addrs hvs.1 hacc hxv hxo
  obtain rfl : LT = selT fl Lxs := listRel_varAddr_unique hLT (listRel_selT fl hLx)
  obtain ⟨hlx, hgx⟩ := listRel_get hLx
  obtain ⟨hxvl, hxvg⟩ := listRel_get hxv
  have hheld : ∀ a ∈ selF fl Lxs, Held G (L' ++ Tx) a := fun a ha => by
    obtain ⟨x, hx, hxa⟩ := listRel_mem_right (listRel_selF fl hLx) ha
    rcases hbor x hx with h | h
    · obtain ⟨p, hp, hxp⟩ := forall₂_mem hLO h
      rw [hxa.unique hxp]
      exact .root p (List.mem_append_left _ hp)
    · exact hvs.heldY (fun b hb => List.mem_append_right _ (hTx b hb)) h hxa
  rw [List.append_assoc] at hch hcl hb
  refine ⟨Lxs, hLx, (hspec.spec K U G Lxs (L' ++ Tx) vs Bk _ m₀ D hv hinv hvs.gl (hS.congr hvs.2.1.globals) (by omega) (by omega)
    (fun j h1 h2 => ?_) (fun p hp => ?_) hheld hch hcl (hb.budget hB) hpre).mono fun r ⟨w', ⟨n', hc⟩, _, hret⟩ => ?_⟩
  · have hjx : j < xs.length := by omega
    exact robj_of_vs hvs (hacc _ (List.getElem_mem hjx)) (hxvg j hjx h1).1 (hxvg j hjx h1).2 (hgx j hjx h2)
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨q, -, -, hlt⟩ := hgx j (by omega) hj
    exact hlt
  · obtain rfl := callDecl_det hcd hc
    exact CallPost.of_ret hTx hRC hLO (fun x hx => List.mem_append_right _ hx) hvs hv hch hcl
      (fun b hb => List.mem_append_right _ hb) hret

/-- **The rule of an application** `let y := h x`, at an application that returns `w`. -/
theorem sim_appS_cntJ {Bf : IVal → IVal → Bud} {Pre : IVal → IVal → Prop} {d : LetDecl .impure} {k : Code .impure} {h x : FVarId}
    {vh vx : IVal} {n : Nat} (hN : ctx.applyN = false) (hval : d.value = .fvar h #[.fvar x]) (hty : rtyOf d.type = .ok .obj)
    (hqh : ∃ q, env.vars[h]? = some (q, .obj)) (hqx : ∃ q, env.vars[x]? = some (q, .obj))
    (hρh : ρ.find? h = some vh) (hfh : IVal.FirstClass vh) (hρx : ρ.find? x = some vx) (hfx : IVal.FirstClass vx)
    (hspec : ApplySpecT Lm R Pg call Bf Pre S) (hS : SymIn S M) (hpre : Pre vh vx) (hcd : applyVal Pg n vh [vx] = .ok w)
    (hRC : ∀ x v, x ∈ O ∨ x ∈ BorB.Y → ρ.find? x = some v → IVal.FirstClass v → SVal v) (hTx : ∀ a ∈ BorB.T0, a ∈ Tx)
    (hyO : d.fvarId ∉ O) (hyY : d.fvarId ∉ BorB.Y) (hyW : d.fvarId ∉ W.map Prod.fst) (hB : Bf vh vx + Bk ≤ B)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) (d.fvarId :: O) [] W Tx Bk) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ (h :: x :: O) V W Tx B) Q := by
  obtain ⟨qh, hqh⟩ := hqh
  obtain ⟨qx, hqx⟩ := hqx
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i heq
    simp [hval] at heq
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ (h :: x :: O) V W Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_) (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m =>
      ∃ n₀ regs₀ p, n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ NamesBelow env n₀ ∧
        regs r = some (.addr (.val ⟨UInt64.ofNat p⟩)) ∧ p < 2 ^ 64 ∧ CallPost R M env ρ O W Tx Bk w regs₀ p m
    refine CTripleJ.bind (Q' := fun bs r n regs m => Mid r n regs m) (fun bs => ?_) fun r => by
      rw [hval]; exact CallPost.cont hyO hyY hyW ihk r
    rw [hval]
    refine Triple.of_run_eq (genLet_fvar1 hN env h (.fvar x)) ?_
    refine Triple.bind_var fun ct hct => ?_
    rw [hqh] at hct; cases hct
    simp only [coerce, pure_bind]
    have hobjx : ObjArg env (.fvar x) := fun s t hs => by rw [hqx] at hs; cases hs; rfl
    refine Triple.conseq (Triple.bind (argAs_spec hobjx fun s n regs m =>
        OkOrFail (execOp T call (.call (nm "v" n) .ptr "pg_apply_1" [(qh, .ptr), (s, .ptr)]) (regs, m))
          fun st => Mid (nm "v" n) (n + 1) st.1 st.2) fun s =>
      Triple.bind (Triple.fresh (p := "v") (fun r n regs m => OkOrFail (execOp T call
          (.call r .ptr "pg_apply_1" [(qh, .ptr), (s, .ptr)]) (regs, m)) fun st => Mid r n st.1 st.2)) fun r =>
        Triple.bind (Triple.emit (.call r .ptr "pg_apply_1" [(qh, .ptr), (s, .ptr)]) (fun _ => Mid r)) fun _ =>
        Triple.pure r Mid) ?_ (fun _ _ _ _ h => h)
    rintro n₁ regs m ⟨rfl, rfl, rfl, hnb, L, Bw, hL, hV, m₀, D, G, K, hv, hinv, hvs, hch, hcl, hb, hBw⟩
    refine ⟨fun x' hx' s hs => ?_, fun hnot => absurd rfl (hnot x)⟩
    cases hx'
    rw [hqx] at hs; cases hs
    cases hL with
    | cons hah hL' =>
    rename_i ph Lr
    cases hL' with
    | cons hax hLO =>
    rename_i px L'
    have h1 := robj_of_vs hvs (.inl (by simp)) hρh hfh hah
    have h2 := robj_of_vs hvs (.inl (by simp)) hρx hfx hax
    obtain ⟨q1, hq1, hr1, hph⟩ := hah
    rw [hqh] at hq1; cases hq1
    obtain ⟨q2, hq2, hr2, hpx⟩ := hax
    rw [hqx] at hq2; cases hq2
    simp only [execOp, List.mapM_cons, List.mapM_nil, hr1, hr2]
    refine (hspec.spec K U G ph px (L' ++ Tx) vh vx Bk m m₀ D hv hinv hvs.gl (hS.congr hvs.2.1.globals) h1 h2 hph hpx hch hcl
      (hb.budget hB) hpre).bind fun r ⟨w', ⟨n', hc⟩, _, hret⟩ => ?_
    obtain rfl := RcMain.applyVal_det hcd hc
    obtain ⟨p, hr2', hplt, hpost⟩ := CallPost.of_ret hTx hRC hLO (fun x hx => by simp [hx]) hvs hv hch hcl
      (fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) hret
    obtain ⟨m', rs⟩ := r
    cases hr2'
    exact OkOrFail.ok ⟨n₁, regs, p, by omega, oldName_new digitFree_v, AgreeBelow.set digitFree_v (Nat.le_refl _) _, hnb,
      Regs.set_same _ _ _, hplt, hpost⟩

/-! ## A declaration, from a start memory with the symbols -/

omit [BorB] [CntR R] in
/-- **`CallSpecS` from a simulation of the body** at start memories with the symbols `S` (`compileDecl_cnt_of` asks for a simulation at every start
memory, which code that builds a closure does not have). -/
theorem callSpecS_of_code {ms ms' : ModState} {f : Name} {fd : Decl .impure} {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd)
    (hbody : fd.value = .code body) {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj) (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd false = .ok (fn, ms'))
    (hfn : ∀ a m r, runFuncCFG T call 0 fn a m = .ok r → call (sym (mangle (nameStr f))) a m = .ok r)
    {Bf : List IVal → Bud} {Pre : List IVal → Prop} {fl : List Bool} {Y : List FVarId} (hfl : fl.length = fd.params.size)
    (hY : ∀ y ∈ Y, y ∈ declParams fd → y ∈ selF fl (declParams fd))
    (hC : ∀ (K G : List CEnt) (Tx : List Nat) (M : MemoryState) (vs : List IVal) (Bk : Bud), SymIn S M → EntryOK G Tx →
      vs.length = fd.params.size → Pre vs → letI : BorB := ⟨Y, G, Tx, K⟩
      ∃ w n, evalCode Pg n (bindParams [] (declParams fd) vs) body = .ok w ∧ ∀ k,
        CTriple (declFnCtx Pg fd tys false) T call (genCode (paramEnv fd tys k) body)
          (CntPreE R M (paramEnv fd tys k) (bindParams [] (declParams fd) vs) (selT fl (declParams fd)) [] [] Tx (Bf vs + Bk))
          (CntPostE R K G Tx M Tx Bk w)) :
    CallSpecS S R Pg call f fl Bf Pre := by
  refine ⟨fun K U G as Tx vs Bk m m₀ D hv hinv hgl hsy hvl hn hrel has hbor hch hcl hb hpre => ?_⟩
  letI : BorB := ⟨Y, G, Tx, K⟩
  have hlenA : as.length = fd.params.size := by omega
  have hlen : vs.length = fd.params.size := by omega
  have hE : EntryOK G Tx := ⟨_, hcl, fun a ha => List.mem_append_right _ ha⟩
  obtain ⟨w, nw, hev, hC⟩ := hC K G Tx m₀ vs Bk hsy hE hlen hpre
  unfold Compiler.compileDecl at hc
  simp only [hbody, htys, hr, hself, Bool.false_eq_true, ite_false, runFn, bind, Except.bind, pure, Except.pure] at hc
  split at hc <;> cases hc
  rename_i hres
  split at hres <;> cases hres
  rename_i v0 hv0
  obtain ⟨⟨u, fs'⟩, ms''⟩ := v0
  have htl : tys.length = fd.params.size := by simpa using mapM_rtyOf_length _ _ htys
  let args : List RuntimeValue := as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)
  have hargs : args.length = fd.params.size := by simp [args, hlenA]
  have hrelv : ∀ j (h1 : j < vs.length) (h2 : j < args.length) (h3 : j < tys.length), Rv R m₀ tys[j] vs[j] args[j] := by
    intro j h1 h2 h3
    rw [hobj _ (List.getElem_mem h3)]
    have h2' : j < as.length := by simpa [args] using h2
    rw [show args[j] = .addr (.val ⟨UInt64.ofNat as[j]⟩) by simp [args]]
    exact (robj_ofNat (has _ (List.getElem_mem h2'))).mpr (hrel j h1 h2')
  obtain ⟨regs0, hb0, hvs0, hnb0, -⟩ := params_setupT (m := m₀) (tys := tys) hlen hargs htl hrelv 0
  obtain ⟨regs0', hb0', hr0⟩ := bindArgs_names fd.params.size 0 (tys.map RTy.mty) args (by simp [htl]) hargs
  rw [hb0] at hb0'
  cases hb0'
  have hO := varAddr_params (regs := regs0) htl hobj hnd hlenA has hr0
  have hCT : CTriple (declFnCtx Pg fd tys false) T call ((tys.mapM fun _ => PureVeir.Compiler.fresh "x") >>= fun names =>
      genCode { vars := foldVars (fd.params.toList.zip (names.zip tys)) ∅ } body)
      (fun _ n r m' => n = 0 ∧ r = regs0 ∧ m' = { m with depth := m.depth + 1 }) (CntPostE R K G Tx m₀ Tx Bk w) := by
    refine CTriple.bindS (S := fun names => ∃ k, names = (List.range' k fd.params.size).map (nm "x"))
      (Q' := fun _ names n r m' => names = (List.range' 0 fd.params.size).map (nm "x") ∧ n = fd.params.size ∧ r = regs0 ∧
        m' = { m with depth := m.depth + 1 })
      (fun fs ms a fs' ms' h => by
        rw [mapM_fresh_run (ctx := declFnCtx Pg fd tys false) "x" tys fs ms] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨fs.next, by rw [← h.1.1, htl]⟩)
      (fun bs => Triple.conseq (Triple.freshList tys _) ?_ (fun _ _ _ _ h => h)) fun names hS => ?_
    · rintro n r m' ⟨rfl, rfl, rfl⟩; simp [htl]
    · obtain ⟨k, rfl⟩ := hS
      refine CTriple.conseq (hC k) ?_ (fun _ _ h => h)
      rintro bs n r m' ⟨hk, rfl, rfl, rfl⟩
      have hvars : paramEnv fd tys k = paramEnv fd tys 0 := by unfold paramEnv; rw [hk]
      rw [hvars]
      refine ⟨U, by simpa using hnb0, selT fl as, [], listRel_selT fl hO, .nil, m₀, D, G, K, hv.depth _,
        hinv, ?_, hch.frame (DFrame.depth [] m _).base (by simp) (by simp), hcl,
        hb.frame (DFrame.depth [] m _) (Nat.le_succ_of_le hb.arena.depth), fun _ h => by cases h⟩
      refine ⟨⟨fun x v _ => hvs0 x v, fun y hy a hya => ?_⟩, Keep.refl _ _ _, hgl, [], .nil, by simp⟩
      have hyp : y ∈ declParams fd := by
        obtain ⟨q, hq, -⟩ := hya
        refine Classical.byContradiction fun hyp => ?_
        rw [paramEnv, foldVars_get_not _ _ _ fun hm => hyp ?_] at hq
        · simp at hq
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
          exact List.mem_map.mpr ⟨e.1, (List.of_mem_zip he).1, rfl⟩
      obtain ⟨a', ha', hya'⟩ := forall₂_mem (listRel_selF fl hO) (hY y hy hyp)
      rw [hya.unique hya']
      exact hbor a' ha'
  obtain ⟨-, new, term, more, hbk, hl, hs⟩ := hCT _ _ _ _ hv0
  let params : List MArg := (List.map (fun k => toString "x" ++ toString k) (List.range tys.length)).zip (List.map RTy.mty tys)
  have hbs : fs'.blocks.toList = closeBlock (FnState.mk 0 #[] "entry" params #[]) new term :: more := by
    rw [hbk]; simp only [Array.toList_append, Array.toList_push, List.nil_append, List.singleton_append]
    rfl
  have hparams : params = ((List.range' 0 fd.params.size).map (nm "x")).zip (tys.map RTy.mty) := by
    simp only [params, htl]
    congr 1
    simp [List.range_eq_range', nm]; intros; rfl
  have hs0 := hs fs'.blocks.toList (by rw [hbs]; exact resolves_entry entry_not_new hl) regs0 _ ⟨rfl, rfl, rfl⟩ 0
  have hb0'' : bindArgs params args = some regs0 := by rw [hparams]; exact hb0
  have main : OkOrFail (runFuncCFG T call 0 { name := mangle (nameStr fd.name), params := tys.map RTy.mty, ret := RTy.obj.mty, blocks := fs'.blocks.toList }
      args.toArray m) (RetOK R K G Tx m₀ Bk w) := by
    simp only [runFuncCFG]
    rw [hbs] at hs0 ⊢
    simp only [closeBlock, hb0'', Array.toList_append, List.nil_append] at hs0 ⊢
    exact hs0.bind fun s hs => OkOrFail.ok (retOK_post hb.arena.depth hs)
  obtain ⟨r, hrun, hret⟩ := main
  have hrw : IVal.FirstClass w := by
    obtain ⟨p, -, -, U', m₀', D', G', -, -, -, h, -⟩ := id hret
    exact h.firstClass
  refine ⟨r, hfn _ _ _ hrun, w, ⟨nw + 1, ?_⟩, hrw, hret⟩
  have hsz : (fd.params.size == vs.length) = true := by simp; omega
  simp only [callDecl, hd, hbody, hsz, ite_true]
  exact hev

end PureVeir.Proof.RcRet.Tok
