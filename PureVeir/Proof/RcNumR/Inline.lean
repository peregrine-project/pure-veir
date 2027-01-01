module

public import PureVeir.Proof.InlineDec.SimN
public import PureVeir.Proof.RcTag.Knot
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all PureVeir.Compiler.Mlir

/-!
# The inline path of `pg_dec` and the tagged words keep the runs that return

`InlineDec/SimN.lean` and `RcTag/Fn.lean` say that the transformed function fails or does what the function does. Here is
the converse at more fuel: what the function returns, the transformed function returns.

* `inlineDec_ret`: for `inlineDec`, for every `pg_dec` with the outcomes `DecFast` and `DecBad`. The proof is that of
  `inlineDec_refinesN`, read from the other side.
* `tagFn_ret`: for the functions on the tagged words, with five blocks more.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free (decFnNLit)

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- What a run that returns has done in its first block: it returned there, or it jumped and returned. -/
theorem Loop.Conv.run_ok {c : CallOracle} {bs : List MBlock} {g : Nat} {ops : List MOp} {term : MTerm} {r : Regs}
    {m : MemoryState} {x : RuntimeValue × MemoryState} (h : runFrom T c bs (g + 1) ops term r m = .ok x) :
    ∃ s, execOps T c ops (r, m) = .ok s ∧
      ((∃ v, termExit s.1 term = .ok (.inl v) ∧ x = (v, s.2)) ∨
        ∃ l args b vs r', termExit s.1 term = .ok (.inr (l, args)) ∧ blockOf bs l = some b ∧
          args.mapM (fun a => s.1 a.1) = some vs ∧ bindInto s.1 b.args vs = some r' ∧
          runFrom T c bs g b.ops.toList b.term r' s.2 = .ok x) := by
  rw [PureVeir.Proof.runFrom_succ] at h
  obtain ⟨s, h1, h2⟩ := Interp.bind_eq_ok h
  obtain ⟨e, h3, h4⟩ := Interp.bind_eq_ok h2
  refine ⟨s, h1, ?_⟩
  cases e with
  | inl v => simp only [Interp.ok.injEq] at h4; exact .inl ⟨v, h3, h4.symm⟩
  | inr la =>
    obtain ⟨l, args⟩ := la
    dsimp only at h4
    split at h4
    · rename_i b vs hb hvs
      split at h4
      · rename_i r' hr'
        exact .inr ⟨l, args, b, vs, r', h3, hb, hvs, hr', h4⟩
      · cases h4
    · cases h4

/-! ## The other outcomes of `pg_dec` -/

/-- `pg_dec` returns at no other value: not at a value that is no pointer, and not at an object without a count. -/
structure DecBad (T : MTy → TypeAttr) (G : AllocFn) : Prop where
  nonptr : ∀ (v : RuntimeValue) m r, (∀ x, v ≠ .addr x) → G #[v] m ≠ .ok r
  load : ∀ (a : Pointer) (m : MemoryState) r, a.address.toNat % 2 = 0 →
    (∀ x, m.llvmLoad a (T (.i 32)) ≠ .ok (.int 32 x)) → G #[.addr (.val a)] m ≠ .ok r

theorem step_obj_bad {g : MFunc} {regs : Regs} {a : Pointer} (h : DRegs regs a) {m : MemoryState}
    (hL : ∀ x, m.llvmLoad a (T (.i 32)) ≠ .ok (.int 32 x)) (f : Nat) (r : RuntimeValue × MemoryState) :
    runFrom T call g.blocks (f + 1) dObj.ops.toList dObj.term regs m ≠ .ok r := by
  rw [runFrom_succ]
  cases hv : m.llvmLoad a (T (.i 32)) with
  | ok v =>
    cases v with
    | int w x =>
      by_cases hw : w = 32
      · subst hw; exact absurd hv (hL x)
      · simp [dObj, execOps, execOp, regs_set_apply, Regs.int, h.o1, hv, hw]
    | _ => simp [dObj, execOps, execOp, regs_set_apply, Regs.int, h.o1, hv]
  | ub o => simp [dObj, execOps, execOp, h.o1, hv]
  | fail o => simp [dObj, execOps, execOp, h.o1, hv]

/-- **A function that starts with the blocks of the fast path returns at no other value.** -/
theorem decBad_head {g : MFunc} (hg : DecHead g) (fd : Nat) : DecBad T (runFuncCFG T call (fd + 6) g) := by
  refine ⟨fun v m r hv => ?_, fun a m r h hL => ?_⟩
  · have e : runFuncCFG T call (fd + 6) g #[v] m = .fail none := by
      rw [show fd + 6 = (fd + 5) + 1 by omega, hg.entry, show fd + 5 = (fd + 4) + 1 by omega, runFrom_succ]
      simp [dTop, execOps, execOp, regs_set_apply, RcTag.ptrtoint_none hv]
    rw [e]; intro h; cases h
  · rw [show fd + 6 = (fd + 5) + 1 by omega, hg.entry]
    obtain ⟨r1, d1, e1⟩ := step_top (T := T) (call := call) hg (dregs_entry a) h { m with depth := m.depth + 1 } (fd + 4)
    rw [show fd + 5 = (fd + 4) + 1 by omega, e1, show fd + 4 = (fd + 3) + 1 by omega]
    intro he
    obtain ⟨b, h1, -⟩ := Interp.bind_eq_ok he
    exact step_obj_bad d1 (fun x => by rw [llvmLoad_depth]; exact hL x) _ _ h1

theorem decBad_N (fd : Nat) : DecBad T (runFuncCFG T call (fd + 6) decFnNLit) := decBad_head decHead_N fd

/-! ## One inline path -/

/-- **An inline path of `pg_dec` returns when the call and what follows return.** -/
theorem decSite_ret {X : String → Prop} {bs : List MBlock} {n r p : String} {D : MBlock}
    (hb : DecBlocks bs n r p D) (hx : FreshCtx X n p) (hrX : X r)
    (hdec : DecFast T (call (sym "pg_dec"))) (hbad : DecBad T (call (sym "pg_dec")))
    (hc : OracleNLA call) {ri ro : Regs} (hag : RegsAg X ri ro) {m : MemoryState} (hm : NLA m)
    {K : Regs → MemoryState → Interp (RuntimeValue × MemoryState)} {z : RuntimeValue × MemoryState}
    (hK : ∀ ri' ro' m', RegsAg X ri' ro' → NLA m' → K ro' m' = .ok z →
      ∃ G, runFrom T call bs G D.ops.toList D.term ri' m' = .ok z)
    (hr : (execOp T call (.call r .ptr "pg_dec" [(p, .ptr)]) (ro, m) >>= fun s => K s.1 s.2) = .ok z) :
    ∃ G, runFrom T call bs (G + 1) (decTest n p) (.condBr (n ++ "s") (n ++ "done") [] (n ++ "obj") []) ri m = .ok z := by
  have hpe : ri p = ro p := hag p hx.arg
  have hagr : ∀ (R : Regs) (v : RuntimeValue), RegsAg X R ri → RegsAg X R (ro.set r v) :=
    fun R v h => h.trans (hag.set_right hrX v)
  cases hv : ro p with
  | none => rw [show execOp T call (.call r .ptr "pg_dec" [(p, .ptr)]) (ro, m) = .fail none by simp [execOp, hv]] at hr; cases hr
  | some v =>
    rw [execOp_decN hv] at hr
    have hcallok : ∃ q, call (sym "pg_dec") #[v] m = .ok q := by
      obtain ⟨s, h1, -⟩ := Interp.bind_eq_ok hr
      obtain ⟨q, h2, -⟩ := Interp.bind_eq_ok h1
      exact ⟨q, h2⟩
    obtain ⟨q₀, hq₀⟩ := hcallok
    by_cases hva : ∃ x, v = .addr x
    case neg => exact absurd hq₀ (hbad.nonptr v m q₀ fun x hx => hva ⟨x, hx⟩)
    obtain ⟨q, rfl⟩ := hva
    cases q with
    | poison => rw [hdec.ptr] at hq₀; cases hq₀
    | val a =>
      have hp : ri p = some (.addr (.val a)) := hpe.trans hv
      by_cases hodd : a.address.toNat % 2 = 1
      · rw [hdec.box a m hodd] at hr
        simp only [Interp.bind_ok] at hr
        rw [callMem_nla hm] at hr
        obtain ⟨G, hG⟩ := hK _ _ m (hagr _ _ (testRegs_ag hx a true)) hm hr
        exact ⟨G, by rw [inl_test hb hx hp m G, ite_eq_left hodd]; exact hG⟩
      · have heven : a.address.toNat % 2 = 0 := by omega
        have hR4p : testRegs ri n a false p = some (.addr (.val a)) := by
          simp only [testRegs, regs_set_apply]
          simp [hx.ne, hp]
        have hR4ag : RegsAg X (testRegs ri n a false) ri := testRegs_ag hx a false
        have htest : ∀ F, runFrom T call bs (F + 1) (decTest n p)
            (.condBr (n ++ "s") (n ++ "done") [] (n ++ "obj") []) ri m =
              runFrom T call bs F (decObjB n p).ops.toList (decObjB n p).term (testRegs ri n a false) m := fun F => by
          rw [inl_test hb hx hp m F, ite_eq_right hodd]
        generalize testRegs ri n a false = R4 at hR4p hR4ag htest
        by_cases hL : ∃ x, m.llvmLoad a (T (.i 32)) = .ok (.int 32 x)
        case neg => exact absurd hq₀ (hbad.load a m q₀ heven fun x hx => hL ⟨x, hx⟩)
        obtain ⟨x, hL⟩ := hL
        cases x with
        | poison => rw [hdec.poison a m heven hL] at hq₀; cases hq₀
        | val bv =>
          rcases bv32_cases bv with ⟨hu, h0, h1⟩ | ⟨hu, h01⟩
          · -- the decrement
            rw [hdec.decr a m bv heven h0 h1 hL] at hr
            have hR5p : objRegs R4 n (.int 32 (.val bv)) (.val (BitVec.ofBool true)) p =
                some (.addr (.val a)) := by
              simp only [objRegs, regs_set_apply]; simp [hx.ne, hR4p]
            have hR5rc : objRegs R4 n (.int 32 (.val bv)) (.val (BitVec.ofBool true))
                (n ++ "rc") = some (.int 32 (.val bv)) := by
              simp [objRegs, regs_set_apply]
            have hR5o : objRegs R4 n (.int 32 (.val bv)) (.val (BitVec.ofBool true))
                (n ++ "o32") = some (.int 32 (.val 1#32)) := by
              simp [objRegs, regs_set_apply]
            cases hS : m.llvmStore a (.int 32 (.val (bv - 1#32))) with
            | ok m' =>
              obtain ⟨ho, -, -, hd⟩ := MemoryState.llvmStore_objects hS
              have hm' : NLA m' := hm.of_objects ho hd
              have hpop : ({ m' with depth := m.depth + 1 } : MemoryState).popFrame m.depth = m' := by
                rw [← hd]; exact popFrame_depth_nla hm'
              rw [hS] at hr
              simp only [Interp.bind_ok, Interp.map, hpop] at hr
              obtain ⟨G, hG⟩ := hK ((objRegs R4 n (.int 32 (.val bv)) (.val (BitVec.ofBool true))).set (n ++ "rc1")
                (.int 32 (.val (bv - 1#32)))) _ m' (hagr _ _ (((RegsAg.refl X _).set_left (hx.fresh _) _).trans
                ((objRegs_ag hx _ _).trans hR4ag))) hm' hr
              refine ⟨G + 2, ?_⟩
              rw [htest, inl_obj_val hb hR4p m (G + 1) hL, ite_eq_left hu, inl_decr hb hR5p hR5rc hR5o (hx.ne _) m G, hS]
              exact hG
            | ub o => rw [hS] at hr; cases hr
            | fail o => rw [hS] at hr; cases hr
          · have hR6rc : objRegs R4 n (.int 32 (.val bv)) (.val (BitVec.ofBool false))
                (n ++ "rc") = some (.int 32 (.val bv)) := by
              simp [objRegs, regs_set_apply]
            have hR6o : objRegs R4 n (.int 32 (.val bv)) (.val (BitVec.ofBool false))
                (n ++ "o32") = some (.int 32 (.val 1#32)) := by
              simp [objRegs, regs_set_apply]
            rcases h01 with h0 | h1
            · -- count 0: nothing to do
              subst h0
              rw [hdec.zero a m heven hL] at hr
              simp only [Interp.bind_ok] at hr
              rw [callMem_nla hm] at hr
              obtain ⟨G, hG⟩ := hK ((objRegs R4 n (.int 32 (.val 0#32)) (.val (BitVec.ofBool false))).set (n ++ "one")
                (.int 1 (.val (BitVec.ofBool false)))) _ m (hagr _ _ (((RegsAg.refl X _).set_left (hx.fresh _) _).trans
                ((objRegs_ag hx _ _).trans hR4ag))) hm hr
              refine ⟨G + 2, ?_⟩
              rw [htest, inl_obj_val hb hR4p m (G + 1) hL, ite_eq_right (by simp), inl_low hb hR6rc hR6o m G,
                ite_eq_right (by decide)]
              exact hG
            · -- count 1: the call, on both sides
              subst h1
              rw [← execOp_decN hv m] at hr
              have hR7 : RegsAg X ((objRegs R4 n (.int 32 (.val 1#32))
                  (.val (BitVec.ofBool false))).set (n ++ "one")
                  (.int 1 (.val (BitVec.ofBool true)))) ro :=
                (((RegsAg.refl X _).set_left (hx.fresh _) _).trans
                  ((objRegs_ag hx _ _).trans hR4ag)).trans hag
              obtain ⟨⟨b1, b2⟩, h2, h3⟩ := Interp.bind_eq_ok hr
              have hop := execOp_ag (T := T) (call := call) (fun s hs => (hR7 s hs).symm) m
                (.call r .ptr "pg_dec" [(p, .ptr)]) (by simp [opReads, hx.arg])
              rw [h2] at hop
              cases h4 : execOp T call (.call r .ptr "pg_dec" [(p, .ptr)])
                  ((objRegs R4 n (.int 32 (.val 1#32)) (.val (BitVec.ofBool false))).set (n ++ "one")
                    (.int 1 (.val (BitVec.ofBool true))), m) with
              | fail o => rw [h4] at hop; exact hop.elim
              | ub o => rw [h4] at hop; exact hop.elim
              | ok s =>
                rw [h4] at hop
                obtain ⟨h5, h6⟩ := hop
                simp only at h5 h6 h3
                obtain ⟨G, hG⟩ := hK s.1 b1 b2 (fun t ht => (h5 t ht).symm) (execOp_nla hc _ h2 hm).1 h3
                refine ⟨G + 3, ?_⟩
                rw [htest, inl_obj_val hb hR4p m (G + 2) hL, ite_eq_right (by simp), inl_low hb hR6rc hR6o m (G + 1),
                  ite_eq_left rfl, inl_slow hb _ m G, h4, Interp.bind_ok, ← h6]
                exact hG

/-- **Segments.** What a segment of a block of `f` returns, the head of its split returns at some fuel. -/
theorem seg_ret {f : MFunc} (hf : InlFacts f) (hdec : DecFast T (call (sym "pg_dec")))
    (hbad : DecBad T (call (sym "pg_dec"))) (hc : OracleNLA call) :
    ∀ F, ∀ (k : Nat) (lbl : String) (args : List MArg) (ops : List MOp) (term : MTerm)
      (q : MBlock) (rest : List MBlock),
      (splitDec term k lbl args [] ops).2 = q :: rest →
      (∀ q' ∈ q :: rest, q' ∈ (inlineDec f).blocks) → SegOK (XN f) ops term →
      ∀ (ri ro : Regs) (m : MemoryState) (z : RuntimeValue × MemoryState), RegsAg (XN f) ri ro → NLA m →
      runFrom T call f.blocks F ops term ro m = .ok z →
      ∃ G, runFrom T call (inlineDec f).blocks G q.ops.toList q.term ri m = .ok z := by
  intro F
  induction F with
  | zero => intro k lbl args ops term q rest _ _ _ ri ro m z _ _ hz; rw [runFrom_zero] at hz; cases hz
  | succ F ih =>
  intro k lbl args ops
  induction hlen : ops.length using Nat.strongRecOn generalizing k lbl args ops with
  | ind L ihL =>
  intro term q rest hsplit hmem hseg ri ro m z hag hm hz
  rcases ops_split ops with hnd | ⟨pre, r, p, post, rfl, hpre⟩
  · -- no split call: the same operations and terminator
    rw [splitDec_nodec term k lbl args ops [] hnd] at hsplit
    simp only [List.cons.injEq, List.reverse_nil, List.nil_append] at hsplit
    obtain ⟨rfl, -⟩ := hsplit
    simp only [mkBlock, List.toList_toArray]
    obtain ⟨⟨ro1, m1⟩, h1, h2⟩ := Loop.Conv.run_ok hz
    simp only at h2
    have hop := execOps_ag (T := T) (call := call) ops m (fun s hs => (hag s hs).symm) hseg.reads
    rw [h1] at hop
    cases h3 : execOps T call ops (ri, m) with
    | fail o => rw [h3] at hop; exact hop.elim
    | ub o => rw [h3] at hop; exact hop.elim
    | ok s =>
    obtain ⟨ri1, m1'⟩ := s
    rw [h3] at hop
    obtain ⟨h4, h5⟩ := hop
    simp only at h4 h5
    subst h5
    have hag1 : RegsAg (XN f) ri1 ro1 := fun s hs => (h4 s hs).symm
    have hm1 : NLA m1 := (execOps_nla hc ops h1 hm).1
    have hte := termExit_ag hag1 term hseg.treads
    rcases h2 with ⟨v, h6, rfl⟩ | ⟨l, as, b, vs, ro2, h6, h7, h8, h9, h10⟩
    · refine ⟨1, ?_⟩
      rw [runFrom_succ, h3, Interp.bind_ok]; dsimp only; rw [hte, h6]; rfl
    · obtain ⟨hlt, has⟩ := termExit_inr h6
      have hl : ¬ FreshS l := hseg.targets l hlt
      have hvs : as.mapM (fun a => ri1 a.1) = as.mapM (fun a => ro1 a.1) :=
        mapM_regs_congr as fun a ha => hag1 a.1 (hseg.treads a.1 (has a ha))
      obtain ⟨kb, hkb, qb, restb, hqb, hbq, hqa⟩ := (inl_lookup hf hl).1 b h7
      have hbi := bindInto_ag hag1 b.args vs
      rw [h9] at hbi
      cases h11 : bindInto ri1 b.args vs with
      | none => rw [h11] at hbi; exact hbi.elim
      | some ri2 =>
        rw [h11] at hbi
        obtain ⟨G, hG⟩ := ih kb b.label b.args b.ops.toList b.term qb restb hqb
          (fun q' hq' => hkb q' (by rw [hqb]; exact hq')) (hf.seg b (blockOf_mem h7).1) ri2 ro2 m1 z hbi hm1 h10
        refine ⟨G + 1, ?_⟩
        rw [runFrom_succ, h3, Interp.bind_ok]
        dsimp only
        rw [hte, h6, Interp.bind_ok]
        simp only [hbq, hvs, h8, hqa, h11, hG]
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
    have hpre_ok : ∀ o ∈ pre, ∀ s ∈ opReads o, ¬ XN f s := fun o ho => hseg.reads o (by simp [ho])
    rw [runFrom_append_ops] at hz
    obtain ⟨⟨ro1, m1⟩, h1, h2⟩ := Interp.bind_eq_ok hz
    simp only at h2
    have hop := execOps_ag (T := T) (call := call) pre m (fun s hs => (hag s hs).symm) hpre_ok
    rw [h1] at hop
    cases h3 : execOps T call pre (ri, m) with
    | fail o => rw [h3] at hop; exact hop.elim
    | ub o => rw [h3] at hop; exact hop.elim
    | ok s =>
    obtain ⟨ri1, m1'⟩ := s
    rw [h3] at hop
    obtain ⟨h4, h5⟩ := hop
    simp only at h4 h5
    subst h5
    rw [runFrom_cons_ops] at h2
    obtain ⟨G, hG⟩ := decSite_ret hdb hx hrX hdec hbad hc (fun s hs => (h4 s hs).symm)
      (execOps_nla hc pre h1 hm).1 (K := fun ro' m' => runFrom T call f.blocks (F + 1) post term ro' m')
      (fun ri' ro' m' hag' hm' hk => ihL post.length (by rw [← hlen]; simp; omega) (k + 1) (decPre k ++ "done") []
        post rfl term qd restd hqd (fun q' hq' => hin q' (by rw [hqd]; exact hq')) hseg.of_mid ri' ro' m' z hag' hm' hk)
      h2
    refine ⟨G + 1, ?_⟩
    simp only [mkBlock, List.toList_toArray]
    rw [runFrom_append_ops, h3]
    exact hG

/-- **What a function returns, its form with the inline path of `pg_dec` returns.** -/
theorem inlineDec_ret {f : MFunc} (hok : inlOK f = true) (hdec : DecFast T (call (sym "pg_dec")))
    (hbad : DecBad T (call (sym "pg_dec"))) (hc : OracleNLA call) {F : Nat} {args : Array RuntimeValue}
    {m : MemoryState} (hm : NLA m) {r : MemoryState × Array RuntimeValue} (hr : runFuncCFG T call F f args m = .ok r) :
    ∃ G, runFuncCFG T call G (inlineDec f) args m = .ok r := by
  have hf := inlFacts_of hok
  cases hb : f.blocks with
  | nil => simp only [runFuncCFG, hb] at hr; cases hr
  | cons b bs0 =>
    obtain ⟨rest, hrest⟩ := inlineDec_head f hf.name hb
    obtain ⟨q, restq, hq, hql, hqa⟩ := splitDec_head b.term 0 b.label b.args [] b.ops.toList
    rw [hq, List.cons_append] at hrest
    have hbm : b ∈ f.blocks := by rw [hb]; simp
    have hs := seg_ret hf hdec hbad hc F 0 b.label b.args b.ops.toList b.term q restq hq
      (fun q' hq' => by
        rw [hrest]
        rcases List.mem_cons.mp hq' with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)) (hf.seg b hbm)
    simp only [runFuncCFG, hb] at hr
    cases hr2 : bindArgs b.args args.toList with
    | none => rw [hr2] at hr; cases hr
    | some regs =>
      rw [hr2] at hr
      simp only at hr
      obtain ⟨z, h1, h2⟩ := Interp.bind_eq_ok hr
      rw [← hb] at h1
      obtain ⟨G, hG⟩ := hs regs regs _ z (RegsAg.refl _ _) hm.depth_succ h1
      refine ⟨G, ?_⟩
      rw [hrest] at hG
      simp only [runFuncCFG, hrest, hqa, hr2, hG, Interp.bind_ok]
      exact h2

/-! ## The functions on the tagged words -/

namespace RcTag

theorem fuel_ok {k j : Nat} (h : k ≤ j) {fn : MFunc} {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (hr : runFuncCFG T call k fn a m = .ok r) : runFuncCFG T call j fn a m = .ok r := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  rcases runFuncCFG_fuel_fle T call k i fn a m with h1 | h1
  · rw [hr] at h1; cases h1
  · rw [← h1, hr]

/-- A binary builtin and its form on the words: at two boxes it is enough that the form does not fail. -/
theorem ret_of_boxes {fT fn : MFunc} {rty : MTy} {g : String} {bT bn : List MBlock}
    (hT : fT.blocks = natEntry :: natBig rty g :: bT) (hn : fn.blocks = natEntry :: natBig rty g :: bn)
    {k : Nat} {m : MemoryState} {args : Array RuntimeValue} {r : MemoryState × Array RuntimeValue}
    (hR : RefR Eq (runFuncCFG T call (k + 5) fT args m) (runFuncCFG T call (k + 5) fn args m))
    (h : ∀ (p q : Pointer) (a b : Nat), p.address.toNat = 2 * a + 1 → q.address.toNat = 2 * b + 1 →
      a < 2 ^ 63 → b < 2 ^ 63 → ∀ r, runFuncCFG T call (k + 5) fn #[.addr (.val p), .addr (.val q)] m = .ok r →
      ∃ r, runFuncCFG T call (k + 5) fT #[.addr (.val p), .addr (.val q)] m = .ok r)
    (hr : runFuncCFG T call k fn args m = .ok r) : runFuncCFG T call (k + 5) fT args m = .ok r := by
  have hr := fuel_ok (Nat.le_add_right k 5) hr
  have fin : (∃ r', runFuncCFG T call (k + 5) fT args m = .ok r') → runFuncCFG T call (k + 5) fT args m = .ok r := by
    rintro ⟨r', h1⟩
    have h2 := hR.eq_of_ok h1
    rw [hr] at h2; cases h2; exact h1
  obtain ⟨l⟩ := args
  match l with
  | [] => simp [runFuncCFG, hn, natEntry, bindArgs] at hr
  | [_] => simp [runFuncCFG, hn, natEntry, bindArgs] at hr
  | _ :: _ :: _ :: _ => simp [runFuncCFG, hn, natEntry, bindArgs] at hr
  | [v, w] =>
  by_cases hv : ∃ x, v = .addr x
  case neg =>
    rw [show (⟨[v, w]⟩ : Array RuntimeValue) = #[v, w] from rfl,
      entry_bad1 T call hn (fun x hx => hv ⟨x, hx⟩) w (k + 4) m] at hr
    cases hr
  obtain ⟨x, rfl⟩ := hv
  by_cases hw : ∃ y, w = .addr y
  case neg =>
    rw [show (⟨[.addr x, w]⟩ : Array RuntimeValue) = #[.addr x, w] from rfl,
      entry_bad2 T call hn (fun x hx => hw ⟨x, hx⟩) x (k + 4) m] at hr
    cases hr
  obtain ⟨y, rfl⟩ := hw
  match x, y with
  | .poison, y =>
    have h1 := entry_poison1 T call hn y (k + 4) m
    exact absurd (hr.symm.trans h1) (by simp)
  | .val p, .poison =>
    have h1 := entry_poison2 T call hn p (k + 4) m
    exact absurd (hr.symm.trans h1) (by simp)
  | .val p, .val q =>
    by_cases hod : p.address.toNat % 2 = 1 ∧ q.address.toNat % 2 = 1
    · obtain ⟨a, ha, ha'⟩ := box_of_odd hod.1
      obtain ⟨b, hb, hb'⟩ := box_of_odd hod.2
      exact fin (h p q a b ha hb ha' hb' r hr)
    · have h1 := run_big2 T call fT rty g bT hT (k + 3) m p q hod
      have h2 := run_big2 T call fn rty g bn hn (k + 3) m p q hod
      exact h1.trans (h2.symm.trans hr)

theorem retBox_ok {m : MemoryState} {n : Nat} {x : Interp (MemoryState × Array RuntimeValue)} (h : RetBox m n x) :
    ∃ r, x = .ok r := by obtain ⟨p, h, -⟩ := h; exact ⟨_, h⟩

theorem cmpT_ret {name g : String} {pred : Nat} {pr : LLVM.IntPred} (hpr : LLVM.IntPred.fromNat pred = some pr)
    (hpr' : pr = .eq ∨ pr = .ult ∨ pr = .ule) {k : Nat} {args : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (hr : runFuncCFG T call k (cmpFn name pred g) args m = .ok r) :
    runFuncCFG T call (k + 5) (cmpFnT name pred g) args m = .ok r :=
  ret_of_boxes (rty := .i 8) (g := g) rfl rfl (cmpT_ref T call name g hpr hpr' _ _ _)
    (fun p q a b ha hb ha' hb' r hr => ⟨r, by
      rw [run_cmpT T call m (k + 5) name hpr hpr' g ha hb ha' hb' (by omega)]; exact hr⟩) hr

/-- **What a builtin returns, its form on the tagged words returns**, with five blocks more. -/
theorem natTagLit_ret {g : Name} {fT fn : MFunc} (hT : natTagLit g = some fT) (hn : primLit g = some fn) {k : Nat}
    {args : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (hr : runFuncCFG T call k fn args m = .ok r) : runFuncCFG T call (k + 5) fT args m = .ok r := by
  unfold natTagLit at hT
  split at hT <;> cases hT
  · cases hn; exact cmpT_ret (pr := .eq) rfl (.inl rfl) hr
  · cases hn; exact cmpT_ret (pr := .eq) rfl (.inl rfl) hr
  · cases hn; exact cmpT_ret (pr := .ult) rfl (.inr (.inl rfl)) hr
  · cases hn; exact cmpT_ret (pr := .ult) rfl (.inr (.inl rfl)) hr
  · cases hn; exact cmpT_ret (pr := .ule) rfl (.inr (.inr rfl)) hr
  · cases hn; exact cmpT_ret (pr := .ule) rfl (.inr (.inr rfl)) hr
  · cases hn
    refine ret_of_boxes (rty := .ptr) (g := "lean_nat_big_add") rfl rfl (addT_ref T call _ _ _ _)
      (fun p q a b ha hb ha' hb' r hr => ?_) hr
    by_cases hab : a + b < 2 ^ 63
    · exact retBox_ok (run_addT T call m (k + 1) _ ha hb hab)
    · exact ⟨r, by rw [run_addT_ovf T call m (k + 2) _ ha hb ha' hb' (by omega)]; exact hr⟩
  · cases hn
    exact ret_of_boxes (rty := .ptr) (g := "lean_nat_big_sub") rfl rfl (subT_ref T call _ _ _ _)
      (fun p q a b ha hb ha' hb' r _ => retBox_ok (run_subT T call m k _ ha hb)) hr
  · exact absurd hn (by simp [primLit, primLitU, natCall?])

/-- **What a function of the table returns, it returns with the flag.** -/
theorem tagFn_ret {on : Bool} {fn : MFunc} (h : on = true → tagOK fn = true) {k : Nat} {a : Array RuntimeValue}
    {m : MemoryState} {r : MemoryState × Array RuntimeValue} (hr : runFuncCFG T call k fn a m = .ok r) :
    runFuncCFG T call (k + 5) (tagFn on fn) a m = .ok r := by
  cases on with
  | false => exact fuel_ok (Nat.le_add_right k 5) hr
  | true =>
    show runFuncCFG T call (k + 5) (natTagFn fn) a m = .ok r
    unfold natTagFn
    cases hf : natTagFns.find? (·.name == fn.name) with
    | none => exact fuel_ok (Nat.le_add_right k 5) hr
    | some fT =>
      have hn : fT.name = fn.name := by simpa using List.find?_some hf
      obtain ⟨g, hg, hT⟩ := List.mem_filterMap.1 (List.mem_of_find?_eq_some hf)
      have h1 := List.all_eq_true.1 (h rfl) g hg
      rw [← natTagLit_name hT, hn] at h1
      simp only [bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at h1
      exact natTagLit_ret hT h1 hr

end RcTag

end PureVeir.Proof
