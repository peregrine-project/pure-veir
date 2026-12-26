module

public import PureVeir.Proof.RcMain.SrcP
public import PureVeir.Proof.RcFree.RulesA
public import PureVeir.Proof.RcFree.Prim
public import PureVeir.Proof.RcFree.Knot
public import PureVeir.Proof.RcBig.TagCheck
import all Lean.Compiler.LCNF.Basic

/-!
# The source judgment from the evaluation

`srcLJ_of_evalP`: code of the fragment `DSynP` (`DerivP.lean`) that evaluates in the program `Pe`
has the source judgment `SrcLJ` over `Pg`, with any budget from `costCode` up. The environment of
the derivation differs from that of the evaluation in the bodies of the join points (the derivation
has the pass's output there), which `InvP` relates.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open PureVeir.Proof.RcBig.RcMain (numTag tagAt_numG)
open PureVeir.Proof.RcBig (altNB altNB_let altNB_jp altNB_cases altForTag_numTag)
open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

variable [NumM] [LiveB]

variable {Cs Bs : List Name} {ar : Name → Nat} {Pe Pg : IProg} {io : FVarId → Bool}
  {pf : Name → Option (List Bool)}

section
variable {C : RC.Ctx} {Js : List JpC} {Γ : TEnv} {env : Compiler.Env} {ρe ρd : IEnv}

end

/-- What the derivation needs of the runtime context, the oracle and the two programs: the
    specifications of the callees, of `pg_apply_1` and of the builtins, and that calls and
    applications in `Pg` return what they return in `Pe`. -/
structure SpecP (R : RtCtx) (Pe Pg : IProg) (call : Veir.CallOracle) (Cs Bs : List Name)
    (ar : Name → Nat) : Prop where
  link : ∀ n f fd ps vs w, SigT Pg f fd ps .obj → (∀ v ∈ vs, CValP Cs ar v) →
    callDecl Pg n f vs = .ok w → ∃ n', callDecl Pe n' f vs = .ok w
  linkA : ∀ n v x w, CValP Cs ar v → CValP Cs ar x → applyVal Pg n v [x] = .ok w →
    ∃ n', applyVal Pe n' v [x] = .ok w
  calls : ∀ f fd ps, SigT Pg f fd ps .obj → CallSpecC R Pg call f ps.length (costF Pe f) (PreE Pe Cs ar f)
  app : ApplySpecC R Pg call (PapBudget ar (costF Pe)) (PapPre Cs ar (PreE Pe Cs ar))
  prims : ∀ f ∈ Bs, ∀ ps rt, PrimSig Pg f ps rt → PrimSpecC R Pg call f ps rt
  clo : ∀ g ∈ Cs, R.cloSym g = sym (mangle (nameStr g) ++ "._clo") ∧ R.arity g = ar g ∧ ar g < 2 ^ 16

omit [LiveB] in
/-- The emitted selection by the tag of a number is the selection by the number. -/
theorem altForTag_tagM {l : List (Alt .impure)} (h : NumM.cnt ≠ .none → l.all PureVeir.Proof.RcBig.tagNB = true)
    (n : Nat) : altForTag l (tagM n) = altForTag l n := by
  unfold tagM
  split
  · rename_i hc; exact altForTag_numTag (h (by simp [hc])) n
  · rename_i hc; exact altForTag_numTag (h (by simp [hc])) n
  · rfl

/-- **The source judgment from the evaluation**, for programs with number literals, builtin calls,
    scalars, join points and closures. -/
theorem srcLJ_of_evalP {R : RtCtx} {call : Veir.CallOracle} (hP : ProgP Pe Pg pf Cs Bs ar)
    (hS : SpecP R Pe Pg call Cs Bs ar) {Γ : TEnv} {c : Code .impure}
    (hd : DSynP Pg io pf Cs Bs Γ c) : (NumM.cnt ≠ .none → altNB c = true) →
    ∀ (n : Nat) (w : IVal) (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρe ρd : IEnv) (B : Nat),
      C.isObj = io → C.params = pf → InvP Pe Cs ar C Js Γ env ρe ρd → evalCode Pe n ρe c = .ok w →
      costCode Pe n ρe c ≤ B → SrcLJ R Pg call C Js env ρd B c := by
  induction hd with
  | ret Γ x hx =>
    intro _ n w C Js env ρe ρd B _ _ hinv he _
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      cases hr : ρe.find? x with
      | none => rw [hr] at he; cases he
      | some v =>
        obtain ⟨-, hd, hfc⟩ := hinv.look hr hx
        obtain ⟨q, hq⟩ := hinv.some hx
        exact .ret C Js env ρd B x q v hq hd hfc
  | «let» Γ d k t hv hty hy hio _ ih =>
    intro hnb
    replace ih := ih fun h => altNB_let (hnb h)
    intro n w C Js env ρe ρd B hC hpf hinv he hB
    obtain ⟨n, v, hl, hk, hcost, -⟩ := let_inv he
    have hval := cval_evalP hP n
    have hvt : VTy Cs ar t v := letOK_val hP hval.2.1 hval.2.2
      (fun hr ho => (hinv.argsO hr ho).2) hv hl
    rw [hcost] at hB
    have hyn := hinv.none hy
    have hCo : C.isObj d.fvarId = (t == .obj) := by rw [hC]; exact hio
    have next : ∀ (r : String) (env' : Compiler.Env) (B' : Nat),
        env'.vars = env.vars.insert d.fvarId (r, t) → env'.jps = env.jps →
        costCode Pe (n + 1) ((d.fvarId, v) :: ρe) k ≤ B' →
        SrcLJ R Pg call C Js env' ((d.fvarId, v) :: ρd) B' k := fun r env' B' h1 h2 hB' =>
      ih _ w C Js env' _ _ B' hC hpf (hinv.insert hy hvt h1 h2) hk hB'
    generalize hdv : d.value = dv at hv hl
    cases hv with
    | oproj i x hx =>
      have hc1 : costLet Pe (n + 1) ρe d = 1 := by simp only [costLet, hdv]
      simp only [evalLet] at hl
      split at hl
      · rename_i ci objs sc hr
        obtain ⟨hcv, hdx, -⟩ := hinv.look hr hx
        obtain ⟨q, hq⟩ := hinv.some hx
        cases hcv with
        | ctor _ _ _ hlt hobjs =>
          have hw : objs[i]? = some v := by
            cases h : objs[i]? with
            | none => rw [h] at hl; cases hl
            | some u => rw [h] at hl; cases hl; rfl
          exact .oproj C Js env ρd B d k i x q ci objs sc v hdv hty hq hdx hlt hw hvt.firstClass hyn hCo
            (by omega) fun r => next r _ _ rfl rfl (by omega)
      · cases hl
    | ctor ci args xs ha hx hsz hlt h256 hpos hus hss =>
      have hc1 : costLet Pe (n + 1) ρe d = args.size + 1 := by simp only [costLet, hdv]
      have hsz' := args_size_eq ha
      simp only [evalLet, argVals, ha] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      split at hl
      · cases hl
        obtain ⟨hr, -⟩ := hinv.argsO (argVals_fvars_inv hvs) hx
        exact .ctor C Js env ρd xs B d k ci args vs hdv hty ha hr (fun x h => hinv.some (hx x h)) hsz hlt
          h256 hpos hus hss hyn hCo (by omega) fun r => next r _ _ rfl rfl (by omega)
      · cases hl
    | ctor0 ci args ha hsz hus hss hlt =>
      have hsz0 : args.size = 0 := by rw [← Array.length_toList, ha]; rfl
      have hc1 : costLet Pe (n + 1) ρe d = 1 := by simp only [costLet, hdv, hsz0]
      simp only [evalLet, argVals, ha, List.mapM_nil] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      cases hvs
      split at hl
      · cases hl
        exact .ctor0 C Js env ρd B d k ci args hdv hty (by rw [hsz0, hsz]) (by simp [hsz, hus, hss])
          (by omega) hyn hCo (by omega) fun r => next r _ _ rfl rfl (by omega)
      · cases hl
    | erased =>
      have hc1 : costLet Pe (n + 1) ρe d = 1 := by simp only [costLet, hdv]
      simp only [evalLet] at hl; cases hl
      exact .erased C Js env ρd B d k hdv hty hyn hCo (by omega) fun r => next r _ _ rfl rfl (by omega)
    | lit m hm =>
      have hc1 : costLet Pe (n + 1) ρe d = 1 := by simp only [costLet, hdv, hty]
      simp only [evalLet, litVal] at hl; cases hl
      exact .lit C Js env ρd B d k m hdv hm hty hyn hCo (by omega) fun r => next r _ _ rfl rfl (by omega)
    | slit l m wd hlit =>
      simp only [evalLet] at hl
      rw [(litUInt_spec hlit).2] at hl; cases hl
      exact .slit C Js env ρd B d k l m wd hdv hlit hty hyn hCo fun r => next r _ _ rfl rfl (by omega)
    | call f args xs fd ps fl ha hx hs hps hlen hfl hflt =>
      have hsz' := args_size_eq ha
      have hl0 := hl
      simp only [evalLet, argVals, ha] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      obtain ⟨hr, hvc⟩ := hinv.argsO (argVals_fvars_inv hvs) hx
      have hc1 : costLet Pe (n + 1) ρe d = args.size + costF Pe f vs := by
        simp only [costLet, hdv, argVals, ha, hvs]
        rw [costCall_eq_costF Pe (by rw [hl]; simp)]
      refine .callR C Js env ρd xs B (costF Pe f) (PreE Pe Cs ar f)
        (costCode Pe (n + 1) ((d.fvarId, v) :: ρe) k) d k f args vs fd ps fl hdv hty ha hr
        (fun x h => hinv.some (hx x h)) hs hps hlen (by rw [hpf]; exact hfl) hflt (hS.calls f fd ps hs)
        ⟨⟨n, v, hl⟩, hvc⟩ hyn hCo (by omega) ?_
      rintro r w' - ⟨m, hc⟩
      obtain ⟨m', hc'⟩ := hS.link m f fd ps vs w' hs hvc hc
      obtain rfl := callDecl_det hl hc'
      exact next r _ _ rfl rfl (Nat.le_refl _)
    | prim f args xs ps rt ha hpos hx hf hs hpn =>
      have hl0 := hl
      simp only [evalLet, argVals, ha] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      obtain ⟨hr, hq⟩ := hinv.args (argVals_fvars_inv hvs) hx
      have hc1 : args.size ≤ costLet Pe (n + 1) ρe d := by
        simp only [costLet, hdv, argVals, ha, hvs]; omega
      have hcd := (hP.prim f hf ps t hs n vs v hl).1
      cases t with
      | obj =>
        exact .primO C Js env ρd B d k f args xs vs ps v hdv hty ha hq hr hs (hS.prims f hf ps _ hs) hcd
          (by rw [hpf]; exact hpn) hyn hCo (by omega) fun r => next r _ _ rfl rfl (by omega)
      | u wd =>
        exact .primS C Js env ρd B d k f args xs vs ps wd v hdv hty ha hq hr hs (hS.prims f hf ps _ hs) hcd
          (by rw [hpf]; exact hpn) hyn hCo fun r => next r _ _ rfl rfl (by omega)
    | pap g args xs fd ps ha hx hg hs hlt =>
      have hc1 : costLet Pe (n + 1) ρe d = args.size + 1 := by simp only [costLet, hdv]
      have hsz' := args_size_eq ha
      simp only [evalLet, argVals, ha] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      obtain ⟨hr, -⟩ := hinv.argsO (argVals_fvars_inv hvs) hx
      obtain ⟨-, har, hsg⟩ := hP.clos g hg
      obtain ⟨h1, h2, h3⟩ := hS.clo g hg
      have hap := (hsg fd ps hs).2
      rw [har] at hl
      simp only at hl
      split at hl
      · cases hl
        exact .pap C Js env ρd xs B d k g fd ps .obj args vs hdv hty hs h1 (by rw [h2, hap]) (by omega) ha
          hr (fun x h => hinv.some (hx x h)) hlt hyn hCo (by omega) fun r => next r _ _ rfl rfl (by omega)
      · cases hl
    | app h x hh hx =>
      have hl0 := hl
      simp only [evalLet, argVals] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      have hr := argVals_fvars_inv (xs := [x]) (by simpa using hvs)
      cases hr with
      | cons hr1 hr2 =>
        rename_i vx vs'
        cases hr2
        split at hl
        · rename_i vh hvh
          obtain ⟨hcx, hdx, hfx⟩ := hinv.look hr1 hx
          obtain ⟨hch, hdh, hfh⟩ := hinv.look hvh hh
          have hc1 : costLet Pe (n + 1) ρe d = 2 + costApply1 Pe n vh vx := by
            simp only [costLet, hdv, argVals, hvs, hvh]
          have hbp : costApply1 Pe n vh vx = PapBudget ar (costF Pe) vh vx ∧
              PapPre Cs ar (PreE Pe Cs ar) vh vx := by
            cases n with
            | zero => simp [applyVal] at hl
            | succ n =>
              cases hch with
              | pap g us hg hlt hus =>
                obtain ⟨-, har, -⟩ := hP.clos g hg
                have hall : ∀ u ∈ us ++ [vx], CValP Cs ar u := by
                  intro u hu
                  rcases List.mem_append.1 hu with hu | hu
                  · exact hus u hu
                  · simp only [List.mem_singleton] at hu; subst hu; exact hcx
                rcases applyVal_pap1 har hlt hl with ⟨hlt', -⟩ | ⟨heq, hc⟩
                · refine ⟨by simp [costApply1, PapBudget, har, hlt'], g, hg, us, rfl, hlt, ?_⟩
                  intro h; omega
                · refine ⟨?_, g, hg, us, rfl, hlt, fun _ => ⟨⟨n, v, hc⟩, hall⟩⟩
                  have hn : ¬ us.length + 1 < ar g := by omega
                  simp only [costApply1, PapBudget, har, hn, ite_false]
                  rw [List.take_of_length_le (by simp [heq]),
                    costCall_eq_costF Pe (by rw [hc]; simp)]
                  omega
              | ctor => simp [applyVal] at hl
              | num => simp [applyVal] at hl
              | erased => simp [applyVal] at hl
          refine .appR C Js env ρd B _ _ (costCode Pe (n + 1) ((d.fvarId, v) :: ρe) k) d k h x vh vx hdv hty
            (hinv.some hh) (hinv.some hx) hdh hfh hdx hfx hS.app hbp.2 hyn hCo (by omega) ?_
          rintro r w' - ⟨m, hc⟩
          obtain ⟨m', hc'⟩ := hS.linkA m vh vx w' hch hcx hc
          obtain rfl := applyVal_det hl hc'
          exact next r _ _ rfl rfl (Nat.le_refl _)
        · cases hl
  | casesO Γ cs hx htags _ ih =>
    intro hnb
    have hnt := fun h => (altNB_cases (hnb h)).1
    replace ih := fun a ha => ih a ha fun h => (altNB_cases (hnb h)).2 a ha
    intro n w C Js env ρe ρd B hC hpf hinv he hB
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      split at he
      · rename_i tg ht
        split at he
        · rename_i code hc
          cases hr : ρe.find? cs.discr with
          | none => rw [hr] at ht; cases ht
          | some v =>
            obtain ⟨hcv, hdx, -⟩ := hinv.look hr hx
            obtain ⟨q, hq⟩ := hinv.some hx
            obtain ⟨a, ha, hac⟩ := altForTag_mem hc
            simp only [costCode, ht, hc] at hB
            have hk := ih a ha n w C Js env ρe ρd B hC hpf hinv (by rw [hac]; exact he) (by rw [hac]; exact hB)
            rw [hac] at hk
            rw [hr] at ht
            cases hcv with
            | ctor ci os sc hlt _ =>
              simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
              subst ht
              exact .casesT C Js env ρd B cs q ci os sc code hq hdx htags hc hk
            | num m =>
              simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
              subst ht
              exact .casesN C Js env ρd B cs q m code hq hdx htags hc
                (by rw [altForTag_tagM hnt]; exact hc) hk
            | pap g us => simp [tagOf] at ht
            | erased => simp [tagOf] at ht
        · cases he
      · cases he
  | casesS Γ cs wd hx htags _ ih =>
    intro hnb
    replace ih := fun a ha => ih a ha fun h => (altNB_cases (hnb h)).2 a ha
    intro n w C Js env ρe ρd B hC hpf hinv he hB
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      split at he
      · rename_i tg ht
        split at he
        · rename_i code hc
          cases hr : ρe.find? cs.discr with
          | none => rw [hr] at ht; cases ht
          | some v =>
            obtain ⟨⟨m, rfl⟩, hdx, -⟩ := hinv.look hr hx
            obtain ⟨q, hq⟩ := hinv.some hx
            obtain ⟨a, ha, hac⟩ := altForTag_mem hc
            simp only [costCode, ht, hc] at hB
            have hk := ih a ha n w C Js env ρe ρd B hC hpf hinv (by rw [hac]; exact he) (by rw [hac]; exact hB)
            rw [hac] at hk
            rw [hr] at ht
            simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
            subst ht
            exact .scasesT C Js env ρd B cs q wd m code hq hdx htags hc hk
        · cases he
      · cases he
  | jp Γ d k ps hps hpo hnd hio hpn hj hu hdb hdk ihb ihk =>
    intro hnb
    replace ihb := ihb fun h => (altNB_jp (hnb h)).1
    replace ihk := ihk fun h => (altNB_jp (hnb h)).2
    intro n w C Js env ρe ρd B hC hpf hinv he hB
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      simp only [costCode] at hB
      have hpl : ps.length = d.params.size := by
        have := mapM_rtyOf_length _ _ hps; simpa using this
      refine .jp C Js env ρd B d k ps (fun vs => costB Pe (bindParams ρe (jpParams d) vs) d.value)
        (PreJ Pe Cs ar ρe (jpParams d) d.value) hps hpo hnd (fun p hp => by rw [hC]; exact hio p hp)
        ?_ ?_ ?_
      · intro z hz hzp
        have hzΓ := fv_sub hdb C.jpFV (fun j u hu => by
          rw [tParams_find]; split
          · simp
          · exact hinv.free j u hu) z hz
        rw [tParams_find] at hzΓ
        simp only [hzp, ite_false] at hzΓ
        show z ∈ RC.fv C.jpFV (.jp d k)
        rw [RC.fv]
        refine fv_usesJ hdk _ d.fvarId z hu ?_ hzΓ
        simp only [beq_self_eq_true, ite_true]
        refine List.mem_filter.2 ⟨hz, ?_⟩
        rw [← any_fvarId_iff] at hzp; simpa using hzp
      · intro own body l hown hin _
        exact ihk n w _ _ _ _ _ B hC hpf
          (hinv.jp hj hpo (by rw [hpl]; simp [jpParams]) (by
            intro b hb
            obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
            rw [hC]; exact hio _ (List.mem_map.2 ⟨p, hp, rfl⟩)) hown hin
            fun vs hvs => ⟨hvs, Nat.le_refl _⟩) he hB
      · intro names vs hn hpre
        obtain ⟨hcv, hlen, m, u, hm⟩ := hpre
        have hl' : vs.length = d.params.toList.length := by rw [← hlen]; simp [jpParams]
        exact ihb m u C Js _ _ _ _ hC hpf
          (InvP.params d.params.toList names ps vs hinv (by simpa using hn) (by simpa using hpl) hl' hnd
            hpn hpo hcv) hm
          (Nat.le_of_eq (costCode_eq_costB Pe (ρ := bindParams ρe (jpParams d) vs) (by rw [hm]; simp)))
  | jmp Γ j args xs ha hx =>
    intro _ n w C Js env ρe ρd B _ _ hinv he hB
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode, argVals, ha] at he
      obtain ⟨vs, hvs, he⟩ := bind_ok_inv he
      obtain ⟨hr, hvc⟩ := hinv.argsO (argVals_fvars_inv hvs) hx
      split at he
      · rename_i ρ₁ ps b hj
        split at he
        · rename_i hl
          obtain ⟨-, s, hs, hok⟩ := hinv.jps j ρ₁ ps b hj
          have hl' : ps.length = vs.length := by simpa using hl
          simp only [costCode, argVals, ha, hvs, hj, hl, ite_true] at hB
          rw [costCode_eq_costB Pe (by rw [he]; simp)] at hB
          obtain ⟨hpre, hbj⟩ := hok.pre vs ⟨hvc, hl', n, w, he⟩
          obtain ⟨ts, hts, hto, htl⟩ := hok.label
          have hxl : xs.length = vs.length := listRel_length hr
          have hsz' := args_size_eq ha
          exact .jmp C Js env ρd B s j args xs vs ts hs hts hto (by omega) ha
            (fun x h => hinv.some (hx x h)) hr hok.find (by rw [hok.hxs]; exact hl') hpre (by omega)
            hok.henv hok.own hok.sub hok.jpFV hok.jpObj hok.nodup
        · cases he
      · cases he

end PureVeir.Proof.RcMain.Free
