module

public import PureVeir.Proof.RcRet.Src
public import PureVeir.Proof.RcRet.PrimRun
public import PureVeir.Proof.RcFree.ProgKnot
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# The induction over the calls of a program

`callSpecC_evalP`: every declaration of a checked program, called on arguments on which it returns in λpure with a fuel
below `N`, returns in the oracle. The induction is on `N`: a call inside the body has less fuel. In `RcFree` the same
place has levels of the emitted code, and a run may fail at the lowest one.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open PureVeir.Proof.RcMain (natPrimsC natPrimsI natPrimsC_cases CValP ProgP EvalDeclP dsynB_sound sigT_unique tParams tParams_find TEnv fv_sub
  cval_evalP primRes_num callDecl_rcProg_linkP)
open PureVeir.Proof.RcBig (altNB)
open PureVeir.Proof.RcMain.Free
open PureVeir.Proof.RcLink (TOK ConfL)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF PureVeir.Proof

/-- The emitted function of a builtin has the types of the signature. -/
theorem natPrim_sig {f : Name} (hf : f ∈ natPrimsC) {ps : List RTy} {rt : RTy} (hs : builtinSig f = some (ps, rt))
    {fn : MFunc} (hl : primLit f = some fn) : fn.params = ps.map RTy.mty ∧ fn.ret = rt.mty := by
  refine natPrimsC_cases (P := fun f => builtinSig f = some (ps, rt) → primLit f = some fn →
    fn.params = ps.map RTy.mty ∧ fn.ret = rt.mty) ?_ (fun e he hs hl => by
      rw [builtinSig_call e he] at hs; cases hs
      rw [primLit_call e he] at hl; cases hl
      exact linkCode_cases (P := fun e fn => fn.params = (linkedPs e).map RTy.mty ∧ fn.ret = RTy.obj.mty)
        (fun _ _ => ⟨rfl, rfl⟩) ⟨rfl, rfl⟩ e he) (fun h hs hl => by
      obtain ⟨rfl, rfl⟩ := h.unique hs
      rw [h.lit] at hl; cases hl
      exact ⟨h.params, h.res⟩) hf hs hl
  simp only [natPrimsI, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;>
    (intro hs hl
     simp only [builtinSig, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
     simp only [primLit, Option.some.injEq] at hl; subst hl; exact ⟨rfl, rfl⟩)

theorem confL_ptrs {T : MTy → TypeAttr} (hT : TOK T) : ∀ (as : List Nat) (ts : List MTy), as.length = ts.length →
    (∀ t ∈ ts, t = .ptr) → ConfL T ts (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩))
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: as, t :: ts, h, ht => by
    obtain rfl := ht t List.mem_cons_self
    exact ⟨tokP hT _, confL_ptrs hT as ts (by simpa using h) fun u hu => ht u (List.mem_cons_of_mem _ hu)⟩

variable {T : MTy → TypeAttr} {call : CallOracle} [NumM] [LiveB] [LimB]

/-- **`CallSpecC` from the declaration theorem**: a declaration compiled by `compileDecl` to `fn`, called through an
    oracle that returns what `fn` returns. -/
theorem callSpecC_of_declJ (hT : TOK T) [NoArr] (ho : NumM.old = false)
    (hinc : RunsAt T call "pg_inc" incFnLit) (hdec : RunsAt T call "pg_dec" decM) (hfree : FreeOK call)
    (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {Pg : IProg} {ms ms' : ModState} {f : Name} {fd : Decl .impure}
    {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd) (hbody : fd.value = .code body)
    {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd false = .ok (fn, ms'))
    (hfn : Passes T fn.params fn.ret (runFuncCFG T call 0 fn) (call (sym (mangle (nameStr f)))))
    {Bf : List IVal → Bud} {Pre : List IVal → Prop}
    (hF : ∀ (Tx : List Nat) (vs : List IVal), vs.length = fd.params.size →
      (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragJ R Pg call Tx [] { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (declParams fd) [] (Bf vs) body) :
    CallSpecC R Pg call f fd.params.size Bf Pre := by
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  obtain ⟨_, hT64⟩ := hT.int 64
  obtain ⟨_, hTp⟩ := id hT.ptr
  have hps : fn.params = tys.map RTy.mty := compileDecl_params htys hc
  have hrt : fn.ret = .ptr := compileDecl_ret hr hc
  have htl : tys.length = fd.params.size := by simpa using mapM_rtyOf_length _ _ htys
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hch hcl hbud hpre => ?_⟩
  refine hfn _ m _ (by
      rw [hps, List.toList_toArray]
      exact confL_ptrs hT as _ (by simp [htl, hn]) fun t ht => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
        rw [hobj u hu]; rfl)
    (fun r h => by
      obtain ⟨-, -, -, p, h2, -⟩ := h
      rw [hrt]; exact ⟨_, h2, tokP hT _⟩)
    ((compileDecl_cntJ_correct hT8 hT32 hT16 hT64 hTp ho hinc hdec hfree hal hbody htys hobj hr hself hnd hc
      rfl (hF Tx vs (by omega) (firstClass_of_rel hvl hrel) hpre) (by omega) hn has hv hinv hgl hrel hch hcl hbud
      0).mono ?_)
  rintro r ⟨w, ⟨kf, hev⟩, rv, hr2, U', p, hp, hplt, m₀', D', G', hv', hinv', ⟨hrw, hext⟩, hch', hcl', hb', -⟩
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

variable {Cs Bs : List Name} {ar : Name → Nat}

/-- **Every declaration of a checked program returns, on arguments on which it returns in λpure.** `P` is the program
    before the pass, `gs` its declarations, each with the facts `EvalDeclP`; `Bs` its builtins, among `natPrimsC`. Closures
    may occur in code that the run does not reach. -/
theorem callSpecC_evalP (hT : TOK T) [NoArr] (ho : NumM.old = false)
    (hinc : RunsAt T call "pg_inc" incFnLit) (hdec : RunsAt T call "pg_dec" decM) (hfree : FreeOK call)
    (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] (hR : R.nat = cntRep) (hC : RtCnt cntRep call) {P : IProg}
    (hP : RCPass.PrimErase P) (hno : RCPass.NoRC P)
    (hnb : ∀ g d b, P.decl? g = some d → d.value = .code b → altNB b = true)
    (fns : List (ByteArray × Nat × MFunc)) (gs : List Name)
    (hgs : ∀ f fd ps, SigT (RC.rcProg P true) f fd ps .obj → f ∈ gs)
    (hK : ∀ g ∈ gs, EvalDeclP P Cs Bs false fns ar g)
    (hpass : ∀ g ∈ gs, ∀ F fn, fns.find? (fun q => q.1 == sym (mangle (nameStr g))) =
      some (sym (mangle (nameStr g)), F, fn) →
      Passes T fn.params fn.ret (runFuncCFG T call 0 fn) (call (sym (mangle (nameStr g)))))
    (hCs : ∀ g ∈ Cs, g ∈ gs)
    (hBs : ∀ f ∈ Bs, f ∈ natPrimsC ∧ P.prim? f = impurePrims false f ∧ ∀ fn, primLit f = some fn →
      Passes T fn.params fn.ret (runFuncCFG T call 0 fn) (call (sym (mangle (nameStr f))))) :
    ∀ N, ∀ g ∈ gs, CallSpecC R (RC.rcProg P true) call g (ar g) (budF P g) (PreE P Cs ar N g) := by
  have hprog : ProgP P (RC.rcProg P true) (RC.paramFlags P) Cs Bs ar := by
    refine ⟨?_, ?_, ?_⟩
    · intro f fd ps hs
      obtain ⟨d, b, tys, -, -, -, -, hd, hb, -, -, -, -, -, -, hds, -⟩ := hK f (hgs f fd ps hs)
      exact ⟨d, b, _, hd, hb, dsynB_sound _ _ hds⟩
    · intro g hg
      have hKg := hK g (hCs g hg)
      obtain ⟨fd, ps, hs, hps, hl⟩ := hKg.sig
      refine ⟨⟨fd, ps, hs⟩, ?_, fun fd' ps' hs' => ?_⟩
      · obtain ⟨d, b, tys, -, -, -, -, hd, -, -, -, -, -, -, -, -, -, -, -, -, -, -, har⟩ := hKg
        simp [IProg.arity?, hd, har]
      · obtain rfl := sigT_unique hs hs'; exact ⟨hps, hl.symm⟩
    · intro f hf ps rt hs n vs w h
      obtain ⟨hfn, hpp, -⟩ := hBs f hf
      have hd0 : P.decl? f = none := by
        have : (P.decl? f).map _ = none := hs.1
        simpa using this
      have hpr := callDecl_prim hd0 hpp h
      refine ⟨⟨n, ?_⟩, primRes_num hfn hpr⟩
      cases n with
      | zero => simp [callDecl] at h
      | succ n =>
        have hp' : (RC.rcProg P true).prim? f = P.prim? f := rfl
        simp only [callDecl, hd0, hs.1, hp'] at h ⊢
        exact h
  have hval := cval_evalP hprog
  intro N
  induction N with
  | zero =>
    intro g _
    exact ⟨fun U G as Tx vs k m m₀ D _ _ _ _ _ _ _ _ _ _ hpre => by
      obtain ⟨⟨n, w, hn, -⟩, -⟩ := hpre; omega⟩
  | succ N ih =>
    intro g hg
    obtain ⟨d, b, tys, fn, ms, ms', fuel, hdP, hb, htys, hobj, hr, hnd, hCo, hself, hds, hc, hf, -, -, -, -, har⟩ :=
      hK g hg
    have hdr : (RC.rcProg P true).decl? g = some (RC.rcDecl P d true) := by
      show (P.decl? g).map _ = _
      rw [hdP]; rfl
    have hdsyn := dsynB_sound _ _ hds
    have hfv : ∀ z ∈ RC.live (RC.declCtx P d true) b, z ∈ declParams d := by
      intro z hz
      have := fv_sub hdsyn (RC.declCtx P d true).jpFV
        (fun j u hu => by simp [RC.Ctx.jpFV, RC.declCtx] at hu) z hz
      rw [tParams_find] at this
      by_cases hzp : z ∈ declParams d
      · exact hzp
      · simp [hzp, TEnv.find] at this
    have htl : tys.length = d.params.size := by simpa using mapM_rtyOf_length _ _ htys
    have e := rcDecl_eq (P := P) hb hCo
    rw [e] at hdr hc
    rw [← har]
    refine callSpecC_of_declJ (fd := { d with value := .code (altTail (RC.declCtx P d true) (declParams d) b) })
      hT ho hinc hdec hfree hal hdr rfl htys hobj hr hself hnd hc (hpass g hg _ _ hf) ?_
    intro Tx vs hlen hfc hpre k
    refine rcDecl_fragJ (Tx := Tx) htl hobj hnd hCo hfv ?_
    obtain ⟨⟨n, w, hnN, hcall⟩, hvs, hbl⟩ := hpre
    cases n with
    | zero => simp [callDecl] at hcall
    | succ n =>
      have hlen' : vs.length = d.params.size := hlen
      have hcall' := hcall
      simp only [callDecl, hdP, hb, hlen', beq_self_eq_true, ite_true] at hcall'
      have hcost : budF P g vs = budC P n (bindParams [] (declParams d) vs) b := by
        unfold budF budC
        rw [← costCall_eq_costF P (n := n + 1) (by rw [hcall]; simp),
          ← needCall_eq_needN P (n := n + 1) (by rw [hcall]; simp)]
        simp only [costCall, needCall, hdP, hb, hlen', beq_self_eq_true, ite_true]
      have hS : SpecP R P (RC.rcProg P true) call Cs Bs ar N := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro n f fd ps vs w hs hv h
          exact ⟨n, callDecl_rcProg_linkP hP hno hv (fun n w h => (hval n).2.1 f fd ps vs w hs hv h) h⟩
        · intro f fd ps hs
          obtain ⟨fd', ps', hs', -, hl⟩ := (hK f (hgs f fd ps hs)).sig
          obtain rfl := sigT_unique hs hs'
          rw [hl]; exact ih f (hgs f fd ps hs)
        · intro f hf ps rt hs
          obtain ⟨hfn, hpp, hpa⟩ := hBs f hf
          exact primSpecC_of (Pg := RC.rcProg P true) hR hT hC hfn hpp (fun fn hl => by
            obtain ⟨h1, h2⟩ := natPrim_sig hfn hs.2.2 hl
            rw [← h1, ← h2]; exact hpa fn hl) hs
        · intro f hf ps rt hs
          have : (P.decl? f).map _ = none := hs.1
          simpa using this
      have hbl' : (budC P n (bindParams [] (declParams d) vs) b).b < 2 ^ 64 := by rw [← hcost]; exact hbl
      exact srcLJ_of_evalP hprog hS hdsyn (fun _ => hnb g d b hdP hb) n w _ _ _ _ _ _ (by omega) rfl rfl
        (invP_decl rfl htl hobj hnd hlen' hvs) hcall' hbl' (by rw [hcost]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩)

end PureVeir.Proof.RcRet
