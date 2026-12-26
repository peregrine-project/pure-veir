module

public import PureVeir.Proof.RcMain.PrimRule
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The join-point rule without an inhabited precondition

`sim_jp_cntJ` of the owned-only development (`RCJoinRules.lean`) asks for some argument list with the precondition of
the join point (`∃ vs, Pre vs`), to know the shape of the body's blocks. A derivation along one
evaluation takes as precondition "the body returns on these arguments", which has no instance when
the evaluation does not jump. The shape needs no instance: every generated code has it
(`genCode_struct`). The proof below is that of `sim_jp_cntJ` with this one change.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- **The join-point rule under the counted heap**: `jp j xs := b; k`. The continuation `k` is
    derived with the join point added to the frame (its block behaves as `b`), the body `b` for
    every argument list with the precondition, with the owned free variables `own` and the
    parameters owned, the budget `Bj vs`. -/
theorem sim_jp_cntJ {R : RtCtx} {Pg : IProg} {M : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {O V : List FVarId} {Tx : List Nat} {B Bk : Nat} {Js : List JpC} {d : FunDecl .impure}
    {k : Code .impure} {ps : List RTy} {own : List FVarId} {Bj : List IVal → Nat}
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
    (ihb : ∀ (names : List String) (vs : List IVal) (Bk' : Nat), names.length = d.params.size → Pre vs →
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

end PureVeir.Proof.RcMain
