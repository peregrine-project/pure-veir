module

public import PureVeir.Proof.InlineDec.Knot
public import PureVeir.Proof.RouteRR.AllocFn
public import PureVeir.Proof.InlineDec.DecFast
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic

/-!
# The inline path of `pg_dec` with the `pg_dec` that frees numbers

The inline path (`Compiler/InlineDec`) decides the cases of a box and of a count other than 1, and calls `pg_dec` at the
count 1. So its proof needs of `pg_dec` only the outcomes on those cases (`DecFast`), not the function `decFnLit`.
`inlineDec_refinesN`, `inlineAllocDec_refinesN`: the statements of `InlineDec/Sim.lean` and `RouteRR/AllocFn.lean` for any `pg_dec` with `DecFast`; the proofs are those of `InlineDec/Site.lean`
and `InlineDec/Sim.lean`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- The call `r = pg_dec(p)` on a register holding `v`. -/
theorem execOp_decN {ro : Regs} {r p : String} {v : RuntimeValue} (hv : ro p = some v) (m : MemoryState) :
    execOp T call (.call r .ptr "pg_dec" [(p, .ptr)]) (ro, m) =
      (call (sym "pg_dec") #[v] m >>= fun q =>
        match q.2.toList with
        | [rv] => Interp.ok (ro.set r rv, q.1)
        | _ => Interp.fail none) := by
  simp [execOp, hv]
  rfl

/-- **One inline path of `pg_dec` refines the call it replaces.** -/
theorem decSiteN {X : String → Prop} {bs : List MBlock} {n r p : String} {D : MBlock}
    (hb : DecBlocks bs n r p D) (hx : FreshCtx X n p) (hrX : X r)
    (hdec : DecFast T (call (sym "pg_dec")))
    (hc : OracleNLA call) {ri ro : Regs} (hag : RegsAg X ri ro) {m : MemoryState} (hm : NLA m)
    (F : Nat) (K : Regs → MemoryState → Interp (RuntimeValue × MemoryState))
    (hK : ∀ G ≤ F, ∀ ri' ro' m', RegsAg X ri' ro' → NLA m' →
      RefR Eq (runFrom T call bs G D.ops.toList D.term ri' m') (K ro' m')) :
    RefR Eq (runFrom T call bs (F + 1) (decTest n p)
        (.condBr (n ++ "s") (n ++ "done") [] (n ++ "obj") []) ri m)
      (execOp T call (.call r .ptr "pg_dec" [(p, .ptr)]) (ro, m) >>= fun s => K s.1 s.2) := by
  have hpe : ri p = ro p := hag p hx.arg
  have hagr : ∀ (R : Regs) (v : RuntimeValue), RegsAg X R ri → RegsAg X R (ro.set r v) :=
    fun R v h => h.trans (hag.set_right hrX v)
  cases hv : ro p with
  | none =>
    have : runFrom T call bs (F + 1) (decTest n p)
        (.condBr (n ++ "s") (n ++ "done") [] (n ++ "obj") []) ri m = .fail none := by
      rw [runFrom_succ]; simp [decTest, execOps, execOp, hpe, hv]
    rw [this]; trivial
  | some v =>
    rw [execOp_decN hv]
    cases v with
    | addr q =>
      cases q with
      | poison =>
        have : runFrom T call bs (F + 1) (decTest n p)
            (.condBr (n ++ "s") (n ++ "done") [] (n ++ "obj") []) ri m = .ub none := by
          rw [runFrom_succ]
          simp [decTest, execOps, execOp, hpe, hv, regs_set_apply, castSem, binopSem, Regs.int,
            LLVM.IntPred.fromNat, LLVM.Int.and, LLVM.Int.icmp, Id.run, termExit, LLVM.Ptr.toInt_poison]
        rw [this, hdec.ptr]
        exact rfl
      | val a =>
        have hp : ri p = some (.addr (.val a)) := hpe.trans hv
        rw [inl_test hb hx hp m F]
        by_cases hodd : a.address.toNat % 2 = 1
        · rw [if_pos hodd, hdec.box a m hodd]
          simp only [Interp.bind_ok]
          rw [callMem_nla hm]
          exact hK F (Nat.le_refl F) _ _ m (hagr _ _ (testRegs_ag hx a true)) hm
        · have heven : a.address.toNat % 2 = 0 := by omega
          rw [if_neg hodd]
          have hR4p : testRegs ri n a false p = some (.addr (.val a)) := by
            simp only [testRegs, regs_set_apply]
            simp [hx.ne, hp]
          have hR4ag : RegsAg X (testRegs ri n a false) ri := testRegs_ag hx a false
          generalize testRegs ri n a false = R4 at hR4p hR4ag ⊢
          cases F with
          | zero => rw [runFrom_zero]; trivial
          | succ F' =>
            cases hL : m.llvmLoad a (T (.i 32)) with
            | fail o =>
              exact RefR.of_fail_right (by
                have := inl_obj_bad (call := call) (bs := bs) (n := n) hR4p m F' hL
                  (fun v h => by cases h)
                simpa using this) _
            | ub o =>
              have h1 := inl_obj_bad (call := call) (bs := bs) (n := n) hR4p m F' hL (fun v h => by cases h)
              refine RefR.of_eq_ub (o := o) (by simpa using h1) ?_
              rw [hdec.ub a m _ heven hL]
              rfl
            | ok v =>
              cases v with
              | int w x =>
                by_cases hw : w = 32
                · subst hw
                  cases x with
                  | poison =>
                    rw [inl_obj_poison hR4p m F' hL, hdec.poison a m heven hL]
                    exact rfl
                  | val bv =>
                    rw [inl_obj_val hb hR4p m F' hL]
                    rcases bv32_cases bv with ⟨hu, h0, h1⟩ | ⟨hu, h01⟩
                    · -- the decrement
                      rw [if_pos hu, hdec.decr a m bv heven h0 h1 hL]
                      cases F' with
                      | zero => rw [runFrom_zero]; trivial
                      | succ G =>
                        have hR5p : objRegs R4 n (.int 32 (.val bv)) (.val (BitVec.ofBool true)) p =
                            some (.addr (.val a)) := by
                          simp only [objRegs, regs_set_apply]; simp [hx.ne, hR4p]
                        have hR5rc : objRegs R4 n (.int 32 (.val bv)) (.val (BitVec.ofBool true))
                            (n ++ "rc") = some (.int 32 (.val bv)) := by
                          simp [objRegs, regs_set_apply]
                        have hR5o : objRegs R4 n (.int 32 (.val bv)) (.val (BitVec.ofBool true))
                            (n ++ "o32") = some (.int 32 (.val 1#32)) := by
                          simp [objRegs, regs_set_apply]
                        rw [inl_decr hb hR5p hR5rc hR5o (hx.ne _) m G]
                        cases hS : m.llvmStore a (.int 32 (.val (bv - 1#32))) with
                        | ok m' =>
                          obtain ⟨ho, -, -, hd⟩ := MemoryState.llvmStore_objects hS
                          have hm' : NLA m' := hm.of_objects ho hd
                          have hpop : ({ m' with depth := m.depth + 1 } : MemoryState).popFrame m.depth = m' := by
                            rw [← hd]; exact popFrame_depth_nla hm'
                          simp only [Interp.bind_ok, Interp.map, hpop]
                          refine hK G (by omega) _ _ m' (hagr _ _ ?_) hm'
                          exact ((RegsAg.refl X _).set_left (hx.fresh _) _).trans
                            ((objRegs_ag hx _ _).trans hR4ag)
                        | ub o => exact rfl
                        | fail o => trivial
                    · rw [if_neg (by simp [hu])]
                      cases F' with
                      | zero => rw [runFrom_zero]; trivial
                      | succ G =>
                        have hR6rc : objRegs R4 n (.int 32 (.val bv)) (.val (BitVec.ofBool false))
                            (n ++ "rc") = some (.int 32 (.val bv)) := by
                          simp [objRegs, regs_set_apply]
                        have hR6o : objRegs R4 n (.int 32 (.val bv)) (.val (BitVec.ofBool false))
                            (n ++ "o32") = some (.int 32 (.val 1#32)) := by
                          simp [objRegs, regs_set_apply]
                        rw [inl_low hb hR6rc hR6o m G]
                        rcases h01 with h0 | h1
                        · -- count 0: nothing to do
                          subst h0
                          rw [if_neg (by decide), hdec.zero a m heven hL]
                          simp only [Interp.bind_ok]
                          rw [callMem_nla hm]
                          refine hK G (by omega) _ _ m (hagr _ _ ?_) hm
                          exact ((RegsAg.refl X _).set_left (hx.fresh _) _).trans
                            ((objRegs_ag hx _ _).trans hR4ag)
                        · -- count 1: the call, on both sides
                          subst h1
                          rw [if_pos rfl]
                          cases G with
                          | zero => rw [runFrom_zero]; trivial
                          | succ H =>
                            rw [inl_slow hb _ m H, ← execOp_decN hv m]
                            have hR7 : RegsAg X ((objRegs R4 n (.int 32 (.val 1#32))
                                (.val (BitVec.ofBool false))).set (n ++ "one")
                                (.int 1 (.val (BitVec.ofBool true)))) ro :=
                              (((RegsAg.refl X _).set_left (hx.fresh _) _).trans
                                ((objRegs_ag hx _ _).trans hR4ag)).trans hag
                            have hop := execOp_ag (T := T) (call := call) hR7 m
                              (.call r .ptr "pg_dec" [(p, .ptr)]) (by simp [opReads, hx.arg])
                            refine RefR.bind (hop.and_ok (P := fun b => NLA b.2) fun b hb' => ?_)
                              fun a b ⟨⟨hab, hme⟩, hnb⟩ => ?_
                            · obtain ⟨b1, b2⟩ := b
                              exact (execOp_nla hc _ hb' hm).1
                            · rw [hme]
                              exact hK H (by omega) _ _ _ hab hnb
                · rw [inl_obj_other hR4p m F' hL (fun x' h => by cases h; exact hw rfl)]
                  trivial
              | _ =>
                rw [inl_obj_other hR4p m F' hL (fun x' h => by cases h)]
                trivial
    | _ =>
      have : runFrom T call bs (F + 1) (decTest n p)
          (.condBr (n ++ "s") (n ++ "done") [] (n ++ "obj") []) ri m = .fail none := by
        rw [runFrom_succ]; simp [decTest, execOps, execOp, hpe, hv, castSem]
      rw [this]; trivial

/-- **Segments.** For every fuel, a segment of a block of `f` and the head of its split agree. -/
theorem segN {f : MFunc} (hf : InlFacts f) (hdec : DecFast T (call (sym "pg_dec")))
    (hc : OracleNLA call) :
    ∀ N F, F ≤ N → ∀ (k : Nat) (lbl : String) (args : List MArg) (ops : List MOp) (term : MTerm)
      (q : MBlock) (rest : List MBlock),
      (splitDec term k lbl args [] ops).2 = q :: rest →
      (∀ q' ∈ q :: rest, q' ∈ (inlineDec f).blocks) → SegOK (XN f) ops term →
      ∀ (ri ro : Regs) (m : MemoryState), RegsAg (XN f) ri ro → NLA m →
      RefR Eq (runFrom T call (inlineDec f).blocks F q.ops.toList q.term ri m)
        (runFrom T call f.blocks F ops term ro m) := by
  intro N
  induction N with
  | zero =>
    intro F hF k lbl args ops term q rest _ _ _ ri ro m _ _
    rw [Nat.le_zero.mp hF, runFrom_zero]; trivial
  | succ N ih =>
    intro F hF k lbl args ops term q rest hsplit hmem hseg ri ro m hag hm
    cases F with
    | zero => rw [runFrom_zero]; trivial
    | succ F =>
    -- the jump at the end of a segment, to an original label
    have jump : ∀ (ri1 ro1 : Regs) (m1 : MemoryState), RegsAg (XN f) ri1 ro1 → NLA m1 →
        ∀ G ≤ F, ∀ e, termExit ro1 term = .ok e →
        RefR Eq (match e with
          | .inl rv => Interp.ok (rv, m1)
          | .inr (l, args) =>
            match blockOf (inlineDec f).blocks l, args.mapM (fun a => ri1 a.1) with
            | some b, some vs =>
              match bindInto ri1 b.args vs with
              | some regs' => runFrom T call (inlineDec f).blocks G b.ops.toList b.term regs' m1
              | none => .fail none
            | _, _ => .fail none)
          (match e with
          | .inl rv => Interp.ok (rv, m1)
          | .inr (l, args) =>
            match blockOf f.blocks l, args.mapM (fun a => ro1 a.1) with
            | some b, some vs =>
              match bindInto ro1 b.args vs with
              | some regs' => runFrom T call f.blocks G b.ops.toList b.term regs' m1
              | none => .fail none
            | _, _ => .fail none) := by
      intro ri1 ro1 m1 hag1 hm1 G hG e he
      cases e with
      | inl rv => exact rfl
      | inr la =>
        obtain ⟨l, as⟩ := la
        obtain ⟨hlt, has⟩ := termExit_inr he
        have hl : ¬ FreshS l := hseg.targets l hlt
        have hvs : as.mapM (fun a => ri1 a.1) = as.mapM (fun a => ro1 a.1) :=
          mapM_regs_congr as fun a ha => hag1 a.1 (hseg.treads a.1 (has a ha))
        obtain ⟨hsome, hnone⟩ := inl_lookup hf hl
        simp only [hvs]
        cases hbo : blockOf f.blocks l with
        | none => rw [hnone hbo]; trivial
        | some b =>
          obtain ⟨kb, hkb, qb, restb, hqb, hbq, hqa⟩ := hsome b hbo
          cases hmo : as.mapM (fun a => ro1 a.1) with
          | none => simp only [hbq]; trivial
          | some vs =>
            simp only [hbq, hqa]
            have hbi := bindInto_ag hag1 b.args vs
            revert hbi
            cases bindInto ri1 b.args vs <;> cases bindInto ro1 b.args vs <;> intro hbi
            · trivial
            · exact hbi.elim
            · exact hbi.elim
            · rename_i ri2 ro2
              have hbm : b ∈ f.blocks := (blockOf_mem hbo).1
              exact ih G (by omega) kb b.label b.args b.ops.toList b.term qb restb hqb
                (fun q' hq' => hkb q' (by rw [hqb]; exact hq')) (hf.seg b hbm) ri2 ro2 m1 hbi hm1
    rcases ops_split ops with hnd | ⟨pre, r, p, post, rfl, hpre⟩
    · -- no split call: the same operations and terminator
      rw [splitDec_nodec term k lbl args ops [] hnd] at hsplit
      simp only [List.cons.injEq, List.reverse_nil, List.nil_append] at hsplit
      obtain ⟨rfl, -⟩ := hsplit
      simp only [mkBlock, List.toList_toArray]
      rw [runFrom_succ, runFrom_succ]
      refine RefR.bind ((execOps_ag ops m hag hseg.reads).and_ok (P := fun b => NLA b.2)
        fun b hb => ?_) fun a b ⟨⟨hab, hme⟩, hnb⟩ => ?_
      · obtain ⟨b1, b2⟩ := b
        exact (execOps_nla hc ops hb hm).1
      · rw [termExit_ag hab term hseg.treads, hme]
        cases hte : termExit b.1 term with
        | ok e =>
          simp only [Interp.bind_ok]
          exact jump a.1 b.1 b.2 hab hnb F (Nat.le_refl F) e hte
        | ub o => exact rfl
        | fail o => trivial
    · -- the first split call
      rw [splitDec_dec term k lbl args r p post pre [] hpre] at hsplit
      simp only [List.cons.injEq, List.reverse_nil, List.nil_append] at hsplit
      obtain ⟨rfl, rfl⟩ := hsplit
      obtain ⟨qd, restd, hqd, hqdl, hqda⟩ :=
        splitDec_head term (k + 1) (decPre k ++ "done") [] [] post
      have hin : ∀ q' ∈ (splitDec term (k + 1) (decPre k ++ "done") [] [] post).2,
          q' ∈ (inlineDec f).blocks := fun q' hq' => hmem q' (by simp [hq'])
      have hlook : ∀ q' ∈ (inlineDec f).blocks, blockOf (inlineDec f).blocks q'.label = some q' :=
        fun q' hq' => blockOf_nodup hf.nodup hq'
      have hdb : DecBlocks (inlineDec f).blocks (decPre k) r p qd :=
        ⟨hlook (decObjB (decPre k) p) (hmem _ (by simp)),
          hlook (decDecrB (decPre k) p) (hmem _ (by simp)),
          hlook (decLowB (decPre k)) (hmem _ (by simp)),
          hlook (decSlowB (decPre k) r p) (hmem _ (by simp)),
          by rw [← hqdl]; exact hlook qd (hin qd (by rw [hqd]; simp)), hqda⟩
      have hcall : MOp.call r .ptr "pg_dec" [(p, .ptr)] ∈ pre ++ MOp.call r .ptr "pg_dec" [(p, .ptr)] :: post := by
        simp
      have hx : FreshCtx (XN f) (decPre k) p :=
        ⟨fun t => .inl (freshS_pre k t), hseg.reads _ hcall p (by simp [opReads])⟩
      have hrX : XN f r := hseg.res r p hcall
      simp only [mkBlock, List.toList_toArray]
      rw [runFrom_append_ops, runFrom_append_ops]
      have hpre_ok : ∀ o ∈ pre, ∀ s ∈ opReads o, ¬ XN f s := fun o ho => hseg.reads o (by simp [ho])
      refine RefR.bind ((execOps_ag pre m hag hpre_ok).and_ok (P := fun b => NLA b.2)
        fun b hb => ?_) fun a b ⟨⟨hab, hme⟩, hnb⟩ => ?_
      · obtain ⟨b1, b2⟩ := b
        exact (execOps_nla hc pre hb hm).1
      · rw [runFrom_cons_ops, hme]
        refine decSiteN hdb hx hrX hdec hc hab hnb F _ ?_
        intro G hG ri' ro' m' hag' hm'
        have h1 := ih G (by omega) (k + 1) (decPre k ++ "done") [] post term qd restd hqd
          (fun q' hq' => hin q' (by rw [hqd]; exact hq')) hseg.of_mid ri' ro' m' hag' hm'
        exact RefR.of_fuel h1 (by
          have := runFrom_fuel T call f.blocks G (F + 1 - G) post term ro' m'
          rwa [show G + (F + 1 - G) = F + 1 by omega] at this)

/-- **`inlineDec` refines the function it transforms**, for every `pg_dec` with `DecFast`. -/
theorem inlineDec_refinesN {f : MFunc} (hok : inlOK f = true) (hdec : DecFast T (call (sym "pg_dec")))
    (hc : OracleNLA call) (F : Nat) (args : Array RuntimeValue) {m : MemoryState} (hm : NLA m) :
    RefR Eq (runFuncCFG T call F (inlineDec f) args m) (runFuncCFG T call F f args m) := by
  have hf := inlFacts_of hok
  cases hb : f.blocks with
  | nil =>
    have : (inlineDec f).blocks = [] := by rw [inlineDec_blocks_eq f hf.name, hb]; rfl
    simp only [runFuncCFG, this]; trivial
  | cons b bs0 =>
    obtain ⟨rest, hrest⟩ := inlineDec_head f hf.name hb
    obtain ⟨q, restq, hq, hql, hqa⟩ := splitDec_head b.term 0 b.label b.args [] b.ops.toList
    rw [hq, List.cons_append] at hrest
    have hbm : b ∈ f.blocks := by rw [hb]; simp
    have hs := segN hf hdec hc F F (Nat.le_refl F) 0 b.label b.args b.ops.toList b.term q restq hq
      (fun q' hq' => by
        rw [hrest]
        rcases List.mem_cons.mp hq' with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)) (hf.seg b hbm)
    simp only [runFuncCFG, hrest, hqa, hb]
    rw [hrest, hb] at hs
    cases bindArgs b.args args.toList with
    | none => trivial
    | some regs =>
      simp only
      exact RefR.bind (hs regs regs _ (RegsAg.refl _ _) hm.depth_succ) fun a b hab => by
        subst hab; exact RefR.refl _

/-- **Both inline paths**, for every `pg_dec` with `DecFast`. -/
theorem inlineAllocDec_refinesN {f : MFunc} (hokD : inlOK f = true)
    (hokA : allocInlOK (inlineDec f) = true) (hdec : DecFast T (call (sym "pg_dec")))
    (hc : OracleNLA call) {slow : AllocFn} (halloc : AllocRA T call slow) (F : Nat)
    (args : Array RuntimeValue) {m : MemoryState} (hm : NLA m) :
    RefR Eq (runFuncCFG T call F (inlineAlloc (inlineDec f)) args m) (runFuncCFG T call F f args m) :=
  RefR.trans_eq (inlineAlloc_refines hokA halloc F args m) (inlineDec_refinesN hokD hdec hc F args hm)

end PureVeir.Proof
