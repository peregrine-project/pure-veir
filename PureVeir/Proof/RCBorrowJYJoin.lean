module

public import PureVeir.Proof.RCBorrowY
public import PureVeir.Proof.RCBorrowJoin
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# Join points with borrowed variables kept throughout

The owned-only join-point rules (`PureVeir.Proof.RCJoin`: `JpEntry`, `JpBlockOK`, `JpsOK`, `sim_jmp_cntJ`,
`sim_jp_cntJ`) for the invariant `CntPreY` with borrowed variables `Yv` (fixed for the body of a
declaration). A borrowed variable may be free in a join point's body: its address is a box or among
the callers' references `Tx` (`YOK`) at the jump, and the registers of `Yv` are those of the
definition's environment (`hYd`) and are not rebound by the block's parameters (`hYp`).

* `JpEntryY`, `JpBlockOKY`, `JpsOKY`: `JpEntry` with `YOK` in the definition's environment, and the
  block's behaviour from such entries;
* `sim_jmp_cntYJ`, `sim_jp_cntYJ`: the `jmp` and `jp` rules with `CntPreY`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- `YOK` reads only the variables of the environment. -/
theorem YOK.ofVars {env env' : Compiler.Env} {regs : Regs} {Yv : List FVarId} {Tx : List Nat}
    (hv : env'.vars = env.vars) (h : YOK env regs Yv Tx) : YOK env' regs Yv Tx := fun y hy => by
  obtain ⟨a, ⟨q, hq, hr, hlt⟩, hin⟩ := h y hy
  exact ⟨a, ⟨q, by rw [hv]; exact hq, hr, hlt⟩, hin⟩

/-- The state at a jump to `s` with borrowed variables `Yv`: `JpEntry`, and `Yv` at addresses that
    are boxes or among `Tx`, in the definition's environment. -/
def JpEntryY (R : RtCtx) (M : MemoryState) (Tx : List Nat) (Yv : List FVarId) (s : JpC) (regs : Regs)
    (m : MemoryState) (vs : List IVal) (rvs : List RuntimeValue) (Bk : Nat) : Prop :=
  JpEntry R M Tx s regs m vs rvs Bk ∧ YOK s.envD regs Yv Tx

/-- **The block of a join point behaves as its body**, entered from a state with `JpEntryY`. -/
def JpBlockOKY (R : RtCtx) (Pg : IProg) (M : MemoryState) (Tx : List Nat) (Yv : List FVarId)
    (T : MTy → TypeAttr) (call : CallOracle) (bs : List MBlock) (s : JpC) : Prop :=
  ∃ b, blockOf bs s.l = some b ∧ b.args.length = s.xs.length ∧
    ∀ regs m vs rvs Bk, JpEntryY R M Tx Yv s regs m vs rvs Bk → ∀ regs'',
      bindInto regs b.args rvs = some regs'' → ∀ f,
        OkOrFail (runFrom T call bs f b.ops.toList b.term regs'' m) fun st =>
          ∃ w, (∃ kf, evalCode Pg kf (bindParams s.ρ' s.xs vs) s.body = .ok w) ∧
            CntPostE R M Tx Bk w st.1 st.2

/-- Every join point of `Js` behaves as its body in `bs`. -/
def JpsOKY (R : RtCtx) (Pg : IProg) (M : MemoryState) (Tx : List Nat) (Yv : List FVarId)
    (T : MTy → TypeAttr) (call : CallOracle) (Js : List JpC) (bs : List MBlock) : Prop :=
  ∀ s ∈ Js, JpBlockOKY R Pg M Tx Yv T call bs s

/-- **The `jmp` rule with borrowed variables**: `jmp j xs` to a join point `s` of the frame, with
    the owned references exactly those of the arguments `xs` and of the owned free variables of
    the body: the arguments' references move to the block's parameters; the definition's variables
    stay related (the definition's environment and λpure environment are contained in those of the
    jump); the budget of the body is `Bj vs`. -/
theorem sim_jmp_cntYJ {R : RtCtx} {Pg : IProg} {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {V Yv : List FVarId} {Tx : List Nat} {B Bk : Nat} {Js : List JpC} {s : JpC}
    {j : FVarId} {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal} {ps : List RTy}
    (hs : s ∈ Js) (hjp : env.jps[j]? = some (s.l, ps)) (hps : ∀ t ∈ ps, t = .obj)
    (hlen : xs.length = ps.length) (hargs : args.toList = xs.map Arg.fvar)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hρj : ρ.find? j = some (.jp s.ρ' s.xs s.body)) (hxl : s.xs.length = vs.length)
    (hpre : s.Pre vs) (hB : s.Bj vs ≤ B)
    (henv : ∀ (z : FVarId) (q : String) (t : RTy), s.envD.vars[z]? = some (q, t) →
      env.vars[z]? = some (q, t))
    (hown : ∀ z ∈ s.own, ∃ q, s.envD.vars[z]? = some (q, .obj))
    (hρ' : ∀ x v, s.ρ'.find? x = some v → IVal.FirstClass v →
      ρ.find? x = some v ∧ ∃ e, s.envD.vars[x]? = some e)
    (hYd : ∀ y ∈ Yv, ∀ (q : String) (t : RTy), env.vars[y]? = some (q, t) → s.envD.vars[y]? = some (q, t)) :
    CTripleJ ctx T call (JpsOKY R Pg M Tx Yv T call Js) (genCode env (.jmp j args))
      (CntPreY R M U env ρ (xs ++ s.own) V Yv Tx (B + Bk))
      (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ (.jmp j args) = .ok w) ∧ CntPostE R M Tx Bk w rv m) := by
  have hsz : ps.length = args.size := by
    rw [← hlen, ← Array.length_toList, hargs, List.length_map]
  rw [genCode]
  simp only [hjp, hsz, bne_self_eq_false, Bool.false_eq_true, ite_false]
  rw [hargs]
  refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
    (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPreY R M U env ρ (xs ++ s.own) V Yv Tx (B + Bk) bs n r m)
    (Q := fun _ rv m => ∃ w, (∃ kf, evalCode Pg kf ρ (.jmp j args) = .ok w) ∧ CntPostE R M Tx Bk w rv m)
    (fun i => ?_) (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
  obtain ⟨n₀, regs₀, m₁⟩ := i
  refine CTripleJ.bind (Q' := fun bs names n r m => (n = n₀ ∧ r = regs₀ ∧ m = m₁ ∧ ∃ qs : List String,
      names = qs.map (·, MTy.ptr) ∧ ListRel (fun x q => env.vars[x]? = some (q, .obj)) xs qs) ∧
      CntPreY R M U env ρ (xs ++ s.own) V Yv Tx (B + Bk) bs n₀ regs₀ m₁) (fun bs => ?_) (fun names => ?_)
  · refine Triple.conseq (Triple.frame (CntPreY R M U env ρ (xs ++ s.own) V Yv Tx (B + Bk) bs n₀ regs₀ m₁)
      (argsObj_spec (n₀ := n₀) (regs₀ := regs₀) (m₁ := m₁) xs ps hlen hps hxo)) ?_ (fun _ _ _ _ h => h)
    rintro n r m ⟨rfl, rfl, rfl, h⟩
    exact ⟨⟨rfl, rfl, rfl⟩, h⟩
  · refine CTriple.br _ _ fun bs n r m hp f => ?_
    obtain ⟨hΦ, ⟨rfl, rfl, rfl, qs, rfl, hqs⟩, ⟨hnb, L, Bw, hO, hV, hmem⟩, hY⟩ := hp
    obtain ⟨La, Lo, rfl, hLa, hLo⟩ := listRel_append_split hO
    have hregs := regs_mapM_addr hqs hLa
    obtain ⟨b, hb, hbl, hrun⟩ := hΦ s hs
    have hlenLa : La.length = vs.length := by
      rw [← listRel_length hLa, listRel_length hxv]
    obtain ⟨regs'', hr''⟩ := bindInto_some r b.args
      (La.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)) (by simp [hbl, hxl, hlenLa])
    rw [runFrom_br (ops := []) (by rfl) hregs ⟨hb, hr''⟩]
    have hLaB : ∀ a ∈ La, a < 2 ^ 64 := listRel_varAddr_lt hLa
    have hYs : YOK s.envD r Yv Tx := fun y hy => by
      obtain ⟨a, ⟨q, hq, hrq, hlt⟩, hin⟩ := hY y hy
      exact ⟨a, ⟨q, hYd y hy q .obj hq, hrq, hlt⟩, hin⟩
    refine (hrun r m vs _ Bk ⟨⟨hpre, hxl, U, La, Lo, rfl, hLaB, ?_, ?_⟩, hYs⟩ regs'' hr'' f).mono ?_
    · refine listRel_imp_mem hLo fun z hz p hp => ?_
      obtain ⟨q, hq, hr, hlt⟩ := hp
      obtain ⟨q', hq'⟩ := hown z hz
      have := henv z q' .obj hq'
      rw [hq] at this; cases this
      exact ⟨q, hq', hr, hlt⟩
    · have h1 := (hmem.setBw [] (by simp)).budget (B' := s.Bj vs + Bk) (by omega)
      apply CMem.imp h1
      intro m₀ hv
      refine ⟨?_, listRel_rv hv.1 hxv hLa, hv.2⟩
      intro x v hx hfc
      obtain ⟨hx', ⟨q1, t1⟩, he⟩ := hρ' x v hx hfc
      obtain ⟨s', t, rv, hs', hr, hrel⟩ := hv.1 x v hx' hfc
      have := henv x q1 t1 he
      rw [hs'] at this; cases this
      exact ⟨_, _, rv, he, hr, hrel⟩
    · rintro st ⟨w, ⟨kf, hkf⟩, hpost⟩
      refine ⟨w, ⟨kf + 1, ?_⟩, hpost⟩
      rw [evalCode_jmp]
      simp only [argVals, hargs, argVals_fvars hxv, Res.bind_ok, hρj, hxl, beq_self_eq_true, ite_true]
      exact hkf

/-- **The join-point rule with borrowed variables**: `jp j xs := b; k`. The continuation `k` is
    derived with the join point added to the frame (its block behaves as `b`), the body `b` for
    every argument list with the precondition, with the owned free variables `own` and the
    parameters owned, the budget `Bj vs`. -/
theorem sim_jp_cntYJ {R : RtCtx} {Pg : IProg} {M : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {O V Yv : List FVarId} {Tx : List Nat} {B Bk : Nat} {Js : List JpC} {d : FunDecl .impure}
    {k : Code .impure} {ps : List RTy} {own : List FVarId} {Bj : List IVal → Nat}
    {Pre : List IVal → Prop}
    (hps : d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps) (hpo : ∀ t ∈ ps, t = .obj)
    (hnd : (jpParams d).Nodup) (hown : ∀ z ∈ own, z ∉ jpParams d) (hinh : ∃ vs, Pre vs)
    (hYp : ∀ y ∈ Yv, y ∉ jpParams d)
    (ihk : ∀ l : String, CTripleJ ctx T call
      (JpsOKY R Pg M Tx Yv T call ((⟨d.fvarId, l, env, ρ, jpParams d, d.value, own, Bj, Pre⟩ : JpC) :: Js))
      (genCode { env with jps := env.jps.insert d.fvarId (l, ps) } k)
      (CntPreYE R M { env with jps := env.jps.insert d.fvarId (l, ps) }
        ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) O V Yv Tx (B + Bk))
      (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) k = .ok w) ∧
        CntPostE R M Tx Bk w rv m))
    (ihb : ∀ (names : List String) (vs : List IVal) (Bk' : Nat), names.length = d.params.size → Pre vs →
      CTripleJ ctx T call (JpsOKY R Pg M Tx Yv T call Js)
        (genCode { env with vars := foldVars (d.params.toList.zip (names.zip ps)) env.vars } d.value)
        (CntPreYE R M { env with vars := foldVars (d.params.toList.zip (names.zip ps)) env.vars }
          (bindParams ρ (jpParams d) vs) (jpParams d ++ own) [] Yv Tx (Bj vs + Bk'))
        (fun rv m => ∃ w, (∃ kf, evalCode Pg kf (bindParams ρ (jpParams d) vs) d.value = .ok w) ∧
          CntPostE R M Tx Bk' w rv m)) :
    CTripleJ ctx T call (JpsOKY R Pg M Tx Yv T call Js) (genCode env (.jp d k))
      (CntPreYE R M env ρ O V Yv Tx (B + Bk))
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
  obtain ⟨vs₀, hvs₀⟩ := hinh
  obtain ⟨hnK, newK, termK, moreK, hbK, hlK, hsemK⟩ := ihk l _ _ _ _ hk
  have hpn : pnames.length = d.params.size := by simp [pnames, len]
  obtain ⟨hnB, newB, termB, moreB, hbB, hlB, -⟩ := ihb pnames vs₀ 0 hpn hvs₀ _ _ _ _ h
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
    obtain ⟨hΦ, U, ⟨hnb, hinv⟩, hY⟩ := hp
    have hresK : Resolves bs moreK := hres.append_left
    have hjpB : blockOf bs l = some jpB := hres jpB (by simp)
    have hresB : Resolves bs moreB := fun b hb => hres b (by simp [hb])
    have hnK' : fs.next + 1 ≤ fs2.next := hnK
    refine (hsemK bs hresK regs m ⟨?_, U, ⟨hnb.mono (Nat.le_succ _), hinv.jp rfl⟩,
      YOK.ofVars rfl hY⟩ f).mono ?_
    · intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · have hpl' : ps.length = d.params.size := by simpa [len] using hpl
        refine ⟨jpB, hjpB, by simp [jpB, pnames, jpParams, len, hpl'], ?_⟩
        intro regs' m' vs rvs Bk' hentry regs'' hbind f'
        obtain ⟨⟨hpre, hxl, U', La, L, rfl, hLa, hL, hmem⟩, hYe⟩ := hentry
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
        -- the borrowed variables: the same registers
        have hYB : YOK envB regs'' Yv Tx := by
          intro y hy
          obtain ⟨a, ⟨q, hq, hr, hlt⟩, hin⟩ := hYe y hy
          have hyn : y ∉ (d.params.toList.zip (pnames.zip ps)).map (·.1.fvarId) := by
            rw [hfst]; exact hYp y hy
          refine ⟨a, ⟨q, ?_, ?_, hlt⟩, hin⟩
          · change (foldVars _ env.vars)[y]? = _
            rw [foldVars_get_not _ _ _ hyn]; exact hq
          · rw [hag0 q ((hnb y q .obj hq).mono (by omega))]; exact hr
        refine hsemB' bs hresB regs'' m' ⟨hΦ, U', ⟨?_, ?_⟩, hYB⟩ f'
        · show NamesBelow envB (fs2.next + len)
          exact hnbB
        refine CntInv.ofY (Bw' := []) (listRel_append hparams hown') .nil (fun _ h => by cases h) hYB ?_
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

end PureVeir.Proof
