module

public import PureVeir.Proof.Gate.Follow
import all PureVeir.Proof.RcRlink.FwdB
import all PureVeir.Proof.RcReuse.LinkB
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The computed check of the simulation is complete

`Fw.cfB`: `cfB` accepts code that follows its source, for every fuel above the depth of the code (`dep`).
`ProgOK.fwd`: `fwdB` accepts the counted program of every program of the class.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Reu
open PureVeir.Proof.RcRlink (Kd Szs szsA szsL crA altKS cfB fwdB lfB rstB reuB cntOf Crd noC upC zpC upC_self upC_ne)

/-! ## The depth of code -/

/-- **The depth of code**: the length of its longest way, with the bodies of join points. -/
def dep : Code .impure → Nat
  | .let _ k | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ => dep k + 1
  | .jp d k => max (dep d.value) (dep k) + 1
  | .cases cs => (cs.alts.attach.toList.map fun ⟨a, _⟩ => dep a.getCode).foldr max 0 + 1
  | _ => 1
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

theorem le_foldr_max : ∀ {l : List Nat} {n : Nat}, n ∈ l → n ≤ l.foldr max 0
  | m :: l, n, h => by
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_foldr_max h) (Nat.le_max_right _ _)

theorem dep_alt {cs : Cases .impure} {a : Alt .impure} (ha : a ∈ cs.alts.toList) :
    dep a.getCode < dep (.cases cs) := by
  rw [dep]
  exact Nat.lt_succ_of_le (le_foldr_max (List.mem_map.2 ⟨⟨a, Array.mem_toList_iff.1 ha⟩,
    Array.mem_toList_iff.2 (Array.mem_attach _ _), rfl⟩))

theorem dep_pos (c : Code .impure) : 0 < dep c := by
  cases c <;> first | (rw [dep] <;> first | exact Nat.succ_pos _ | simp) | (rename_i h; cases h)

/-! ## The checks of names, arguments and values -/

theorem argEq_self : ∀ {a : Arg .impure}, argNT a = true → argEq a a = true
  | .fvar x, _ => by simp [argEq]
  | .erased, _ => rfl
  | .type _ h, _ => by cases h

theorem argsEq_self : ∀ {l : List (Arg .impure)}, l.all argNT = true → argsEq l l = true
  | [], _ => rfl
  | a :: l, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    simp only [argsEq, Bool.and_eq_true]
    exact ⟨argEq_self h.1, argsEq_self h.2⟩

theorem ciEq_self (i : CtorInfo) : ciEq i i = true := by simp [ciEq]

variable {ds dr : List (Decl .impure)} {ss : List Sk} {rrd : Bool} {V : FVarId → Bool} {J : Crd} {Γ : Szs} {T : List FVarId} {cr : Nat}
  {c c' : Code .impure}

/-- What the check demands of the names that the counted code calls. -/
structure NmOK (ds dr : List (Decl .impure)) (ss : List Sk) (rrd : Bool) (fs ps : List Name) : Prop where
  src : ∀ f ∈ fs, ¬ RtName f → nameOKB ds dr ss f = true
  rt : ∀ s, skName s ∈ fs → okK rrd s → s ∈ ss ∧ semOK dr ss s = true
  pap : ∀ f ∈ ps, f ∈ ds.map (·.name)

theorem NmOK.sub {fs fs' ps ps' : List Name} (h : NmOK ds dr ss rrd fs ps) (h1 : ∀ f ∈ fs', f ∈ fs)
    (h2 : ∀ f ∈ ps', f ∈ ps) : NmOK ds dr ss rrd fs' ps' :=
  ⟨fun f hf => h.src f (h1 f hf), fun s hs => h.rt s (h1 _ hs), fun f hf => h.pap f (h2 f hf)⟩

/-- The names of the code. -/
abbrev NmC (ds dr : List (Decl .impure)) (ss : List Sk) (rrd : Bool) (c : Code .impure) : Prop :=
  NmOK ds dr ss rrd (RCB.callees c) (RCB.papNames c)

theorem NmC.let {d : LetDecl .impure} {k : Code .impure} (h : NmC ds dr ss rrd (.let d k)) :
    NmC ds dr ss rrd k := by
  refine NmOK.sub h (fun f hf => ?_) fun f hf => ?_
  · rw [RCB.callees]; exact List.mem_append_right _ hf
  · rw [RCB.papNames]; exact List.mem_append_right _ hf

theorem NmC.fap {d : LetDecl .impure} {k : Code .impure} {f : Name} {args : Array (Arg .impure)}
    (hv : d.value = .fap f args) : f ∈ RCB.callees (.let d k) := by
  rw [RCB.callees, hv]; exact List.mem_append_left _ (List.mem_singleton.2 rfl)

theorem NmC.papN {d : LetDecl .impure} {k : Code .impure} {f : Name} {args : Array (Arg .impure)}
    (hv : d.value = .pap f args) : f ∈ RCB.papNames (.let d k) := by
  rw [RCB.papNames, hv]; exact List.mem_append_left _ (List.mem_singleton.2 rfl)

theorem LW.lfB {d' : LetDecl .impure} {k' : Code .impure} {v : LetValue .impure} (h : LW rrd Γ T v d'.value)
    (hn : NmC ds dr ss rrd (.let d' k')) : RcRlink.lfB ds dr ss Γ T v d'.value = true := by
  generalize hv' : d'.value = v' at h
  cases h with
  | same _ hs =>
    cases v with
    | oproj i x _ => simp only [RcRlink.lfB]; simp [show isTok x = false from hs]
    | erased => rfl
    | lit l => exact litEq_self l
    | ctor ci as _ =>
      have hs : as.toList.all argNT = true := hs
      simp only [RcRlink.lfB, Bool.and_eq_true]
      exact ⟨⟨ciEq_self ci, argsEq_self hs⟩, hs⟩
    | fap f as _ =>
      have hs : as.toList.all argNT = true ∧ ¬ RtName f := hs
      simp only [RcRlink.lfB, Bool.and_eq_true]
      exact ⟨⟨⟨by simp, argsEq_self hs.1⟩, hs.1⟩,hn.src f (NmC.fap hv') hs.2⟩
    | pap f as _ =>
      have hs : as.toList.all argNT = true := hs
      simp only [RcRlink.lfB, Bool.and_eq_true]
      exact ⟨⟨⟨by simp, argsEq_self hs⟩, hs⟩,decide_eq_true (hn.pap f (NmC.papN hv'))⟩
    | fvar x as =>
      have hs : isTok x = false ∧ as.toList.all argNT = true := hs
      simp only [RcRlink.lfB, Bool.and_eq_true]
      exact ⟨⟨⟨beq_self_eq_true _, by rw [hs.1]; rfl⟩, argsEq_self hs.2⟩, hs.2⟩
    | _ => exact absurd hs id
  | reuse ci args args' w h1 h2 h3 =>
    simp only [RcRlink.lfB, Bool.and_eq_true]
    refine ⟨h1, ?_⟩
    rw [h2]
    simp only [Bool.and_eq_true]
    refine ⟨argsEq_self h1, ?_⟩
    unfold WIn at h3
    unfold reuB
    cases rrd with
    | true =>
      rw [if_pos rfl] at h3
      have := (hn.rt (.reuseD ci.cidx ci.size) (NmC.fap hv') rfl).2
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact .inr ⟨⟨rfl, h3⟩, this⟩
    | false =>
      rw [if_neg Bool.false_ne_true] at h3
      have := (hn.rt (.reuse ci.cidx ci.size) (NmC.fap hv') rfl).2
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact .inl ⟨⟨rfl, h3⟩, this⟩

theorem foldr_max_le : ∀ {l : List Nat} {n : Nat}, (∀ q ∈ l, q ≤ n) → l.foldr max 0 ≤ n
  | [], _, _ => Nat.zero_le _
  | _ :: _, _, h => by
    rw [List.foldr_cons]
    exact Nat.max_le.2 ⟨h _ List.mem_cons_self, foldr_max_le fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

/-- **The resets that the code needs are allowed.** -/
theorem Fw.crN_le (h : Fw rrd V J Γ T cr c c') : ∀ {J' : Crd}, (∀ j, J' j ≤ J j) → ∀ n, RcRlink.crN n J' c' ≤ cr := by
  induction h with
  | ret => intro J' _ n; cases n <;> simp [RcRlink.crN]
  | jmp Γ T cr j as _ _ _ h3 =>
    intro J' hJ n
    cases n with
    | zero => simp [RcRlink.crN]
    | succ n => rw [RcRlink.crN]; exact Nat.le_trans (hJ j) h3
  | inc Γ T cr c k' x m cc pp hh _ ih =>
    intro J' hJ n
    cases n with
    | zero => simp [RcRlink.crN]
    | succ n => rw [RcRlink.crN]; exact ih hJ n
  | dec Γ T cr c k' x m cc pp o hh _ ih =>
    intro J' hJ n
    cases n with
    | zero => simp [RcRlink.crN]
    | succ n => rw [RcRlink.crN]; exact ih hJ n
  | tok Γ T cr c d' k' m M args x h1 _ _ _ _ _ ih =>
    intro J' hJ n
    cases n with
    | zero => simp [RcRlink.crN]
    | succ n => rw [RcRlink.crN, if_pos h1]; exact Nat.succ_le_succ (ih hJ n)
  | «let» Γ T cr d d' k k' h1 h2 _ _ _ _ ih =>
    intro J' hJ n
    cases n with
    | zero => simp [RcRlink.crN]
    | succ n =>
      rw [RcRlink.crN, if_neg (by rw [h1]; exact Bool.false_ne_true), h2]
      exact ih (upC_le (e := 0) hJ _ (Nat.le_refl _)) n
  | jp Γ T cr m d d' k k' h1 h2 _ _ _ ihb ihk =>
    intro J' hJ n
    cases n with
    | zero => simp [RcRlink.crN]
    | succ n =>
      rw [RcRlink.crN, h1, h2]
      exact ihk (upC_le (e := 0) hJ _ (ihb (zpC_le (e := 0) hJ _) n)) n
  | cases Γ T cr cs cs' h1 h2 _ h3 _ ih =>
    intro J' hJ n
    cases n with
    | zero => simp [RcRlink.crN]
    | succ n =>
      rw [RcRlink.crN]
      refine foldr_max_le fun q hq => ?_
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hq
      obtain ⟨i, hi⟩ := List.getElem?_of_mem ha'
      have hk : (cs.alts.toList.map altKS)[i]? = some (altKS a') := by rw [← h3, List.getElem?_map, hi]; rfl
      rw [List.getElem?_map] at hk
      obtain ⟨a, ha, hk⟩ := Option.map_eq_some_iff.1 hk
      have := ih i a a' ha hi hJ n
      rw [RcRlink.altSz_kind hk.symm]
      unfold crA at this
      split at this <;> rename_i h0
      · rw [if_pos h0]; omega
      · rw [if_neg h0]; omega

/-- **The check accepts code that follows its source**, for every fuel above the depth, with the resets that the check
    computes (`crN`). For the code of a function they are at most those of `Fw` (`Fw.crN_le`). -/
theorem Fw.cfB (h : Fw rrd V J Γ T cr c c') : ∀ {n : Nat} {J' : Crd} {cr' : Nat}, NmC ds dr ss rrd c' → dep c' ≤ n →
    RcRlink.crN n J' c' ≤ cr' → (∀ x, V x = true → J' x = 0) → RcRlink.cfB ds dr ss n J' Γ T cr' c c' = true := by
  have pos : ∀ {c' : Code .impure} {n : Nat}, dep c' ≤ n → ∃ m, n = m + 1 := fun {c' n} h =>
    ⟨n - 1, by have := dep_pos c'; omega⟩
  induction h with
  | ret Γ T cr x h hx =>
    intro n J' cr' _ hd _ hV
    obtain ⟨n, rfl⟩ := pos hd
    simp [RcRlink.cfB, h, hV x hx]
  | jmp Γ T cr j as h1 h2 hx h3 =>
    intro n J' cr' _ hd hJ hV
    obtain ⟨n, rfl⟩ := pos hd
    rw [RcRlink.crN] at hJ
    simp only [RcRlink.cfB, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨beq_self_eq_true _, by rw [h1]; rfl⟩, argsEq_self h2⟩, h2⟩,
      List.all_eq_true.2 fun x h => beq_iff_eq.2 (hV x (hx x h))⟩, decide_eq_true hJ⟩
  | inc Γ T cr c k' x m cc pp hh _ ih =>
    intro n J' cr' hn hd hJ hV
    obtain ⟨n, rfl⟩ := pos hd
    rw [dep] at hd
    rw [RcRlink.crN] at hJ
    rw [RcRlink.cfB]
    refine ih (NmOK.sub hn (fun f hf => ?_) fun f hf => ?_) (by omega) hJ hV
    · rw [RCB.callees]; exact hf
    · rw [RCB.papNames]; exact hf
  | dec Γ T cr c k' x m cc pp o hh _ ih =>
    intro n J' cr' hn hd hJ hV
    obtain ⟨n, rfl⟩ := pos hd
    rw [dep] at hd
    rw [RcRlink.crN] at hJ
    rw [RcRlink.cfB]
    refine ih (NmOK.sub hn (fun f hf => ?_) fun f hf => ?_) (by omega) hJ hV
    · rw [RCB.callees]; exact hf
    · rw [RCB.papNames]; exact hf
  | tok Γ T cr c d' k' m M args x h1 h2 h3 h4 h5 _ ih =>
    intro n J' cr' hn hd hJ hV
    obtain ⟨n, rfl⟩ := pos hd
    rw [dep] at hd
    rw [RcRlink.crN, if_pos h1] at hJ
    obtain ⟨cr', rfl⟩ : ∃ m, cr' = m + 1 := ⟨cr' - 1, by omega⟩
    unfold RcRlink.cfB
    dsimp only
    rw [if_pos h1]
    simp only [Bool.and_eq_true]
    refine ⟨?_, ih hn.let (by omega) (by omega) hV⟩
    obtain ⟨hs, hsem⟩ := hn.rt (.reset m M) (NmC.fap h2) trivial
    rw [h2]
    simp only [RcRlink.rstB, h3]
    refine List.any_eq_true.2 ⟨_, hs, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨by simp, h4, fun i hi => ?_⟩, hsem⟩
    cases hb : M.testBit i with
    | false => exact .inl rfl
    | true => exact .inr (h5 i hi hb)
  | «let» Γ T cr d d' k k' h1 h2 h3 h4 hx _ ih =>
    intro n J' cr' hn hd hJ hV
    obtain ⟨n, rfl⟩ := pos hd
    rw [dep] at hd
    rw [RcRlink.crN, if_neg (by rw [h1]; exact Bool.false_ne_true), h2] at hJ
    unfold RcRlink.cfB
    dsimp only
    rw [if_neg (by rw [h1]; exact Bool.false_ne_true)]
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨by rw [h2]; exact beq_self_eq_true _, h3.lfB hn⟩,
      List.all_eq_true.2 fun x h => beq_iff_eq.2 (hV x (hx x h))⟩, ih hn.let (by omega) hJ fun x h => ?_⟩
    by_cases e : x = d.fvarId
    · rw [e, upC_self]
    · rw [upC_ne _ _ e]; refine hV x ?_; simpa [upV, e] using h
  | jp Γ T cr m d d' k k' h1 h2 hj hb _ ihb ihk =>
    intro n J' cr' hn hd hJ hV
    obtain ⟨n, rfl⟩ := pos hd
    rw [dep] at hd
    rw [RcRlink.crN, h1, h2] at hJ
    rw [RcRlink.cfB]
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨by rw [h1]; exact beq_self_eq_true _, by rw [h2]; exact beq_self_eq_true _⟩,
      ihb (NmOK.sub hn (fun f hf => ?_) fun f hf => ?_) (by omega) (Nat.le_refl _) fun x h => ?_⟩,
      ihk (NmOK.sub hn (fun f hf => ?_) fun f hf => ?_) (by omega) hJ fun x h => ?_⟩
    · rw [RCB.callees]; exact List.mem_append_left _ hf
    · rw [RCB.papNames]; exact List.mem_append_left _ hf
    · unfold zpC
      split
      · rfl
      · rename_i e; refine hV x ?_; unfold upVs at h; exact (Bool.or_eq_true_iff.1 h).resolve_left e
    · rw [RCB.callees]; exact List.mem_append_right _ hf
    · rw [RCB.papNames]; exact List.mem_append_right _ hf
    · have e : x ≠ d.fvarId := by rintro rfl; rw [hj] at h; cases h
      rw [upC_ne _ _ e]; exact hV x h
  | cases Γ T cr cs cs' h1 h2 hx h3 _ ih =>
    intro n J' cr' hn hd hJ hV
    obtain ⟨n, rfl⟩ := pos hd
    rw [RcRlink.crN] at hJ
    rw [RcRlink.cfB]
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨⟨⟨by rw [h1]; exact beq_self_eq_true _, by rw [h2]; rfl⟩, beq_iff_eq.2 (hV _ hx)⟩, decide_eq_true h3⟩,
      fun q hq => ?_⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
    obtain ⟨ha, ha'⟩ := List.getElem?_zip_eq_some.1 hi
    have hm := List.mem_of_getElem? ha'
    have hq1 := Nat.le_trans (le_foldr_max (List.mem_map.2 ⟨q.2, hm, rfl⟩)) hJ
    have hk : altKS q.2 = altKS q.1 := by
      have := congrArg (·[i]?) h3
      simpa [List.getElem?_map, ha, ha'] using this
    refine ih i q.1 q.2 ha ha' (NmOK.sub hn (fun f hf => ?_) fun f hf => ?_) (by have := dep_alt hm; omega) ?_ hV
    rotate_right
    · rw [RcRlink.altSz_kind hk] at hq1
      unfold crA
      split <;> rename_i h0
      · rw [if_pos h0] at hq1; exact hq1
      · rw [if_neg h0] at hq1; omega
    · rw [RCB.callees]; exact mem_flatMap_alts.2 ⟨_, hm, hf⟩
    · rw [RCB.papNames]; exact mem_flatMap_alts.2 ⟨_, hm, hf⟩

/-! ## The program -/

variable {Es : List MemCall} {Ds : List (Decl .impure)} {root : Name} {Bs : List Name} {K : Kd}

/-- **The depth of a program.** -/
def depP (Ds : List (Decl .impure)) : Nat := (Ds.map fun d => dep (bodyD d)).foldr max 0

/-- No jump goes to a variable with the name of a token. -/
def JmpOK (Ds : List (Decl .impure)) : Prop := ∀ d ∈ Ds, ∀ j ∈ jumps (bodyD d), isTok j = false

/-- The output of the passes follows the source. -/
theorem ProgOK.follows (h : ProgOK Es Ds root Bs K.rrd) (hj : JmpOK Ds) {d : Decl .impure} (hd : d ∈ Ds) :
    Fw K.rrd (valV (tParams [] (declParams d))) noC [] [] 0 (bodyD d) (oB Es Ds root K d) := by
  have hD := h.decl d hd
  have h1 : Fw K.rrd (valV (tParams [] (declParams d))) noC [] [] 0 (bodyD d) (rrB (pS Es Ds) K.rrd d (bodyD d)) := by
    refine Fw.rrCode hD.syn _ (fun x hx => ?_) (fun x hx => by rw [isTok_eq]; exact hD.tkv x hx) (hj d hd) fun f hf hr => ?_
    · rw [isTok_eq]
      refine hD.tkp x ?_
      rw [tParams_find] at hx
      split at hx
      · assumption
      · simp [TEnv.find] at hx
    · rcases h.srcCalled hd f hf with ⟨d', h2, rfl⟩ | ⟨-, h2⟩ | ⟨e, he, h2⟩
      · exact h.src_ne h2 hr rfl
      · exact h.bsRt h2 hr
      · exact h.exRt hr e he h2.symm
  refine Fw.rm (rm_outB (ownB_decl h.env hD (h.rtIn hd) (h.s1_src hd) (h.rets hd)).1) (Fw.of_erase _ ?_)
  rw [rcB_erase, eraseRC_dsynR (hD.rr (rrd := K.rrd) h.env)]
  exact h1

/-- The names of the output satisfy the check. -/
theorem ProgOK.names (h : ProgOK [] Ds root Bs K.rrd) (hp : K.projB = true) {d : Decl .impure} (hd : d ∈ Ds) :
    NmC Ds (cntX [] Ds root K).dr (cntX [] Ds root K).ss K.rrd (oB [] Ds root K d) := by
  refine ⟨fun f hf hr => ?_, fun s hs hk => ?_, fun f hf => ?_⟩
  · rcases h.outCalled hd f hf with ⟨h1, -⟩ | ⟨s, -, rfl, -⟩
    · unfold nameOKB
      rcases h.srcCalled hd f h1 with ⟨d', h2, rfl⟩ | ⟨h2, h3⟩ | ⟨e, he, -⟩
      · rw [decide_eq_true (List.mem_map.2 ⟨d', h2, rfl⟩), Bool.true_or]
      · rw [decide_eq_true (h.prim f h3), (pX_none_inv h2).1, h.progR_none hp h2 hr]
        simp
      · cases he
    · exact absurd (rtName_sk s) hr
  · have hs' : s ∈ ssN [] Ds root K := by
      rcases h.outCalled hd _ hs with ⟨-, h1⟩ | ⟨s', h1, h2, -⟩
      · exact absurd (rtName_sk s) h1
      · obtain rfl := sk_inj hk (sks_ok s' h1) (by rw [h2])
        exact mem_ssN.2 ⟨h1, h.used_iff.2 ⟨d, hd, hs⟩⟩
    exact ⟨by rw [h.ss_eq hp]; exact hs', h.semOK hp hs'⟩
  · obtain ⟨d', h1, rfl, -⟩ := h.papSrc hd f
      (DeclOK.outPap h.env (h.decl d hd) (h.rtIn hd) (h.s1_src hd) (h.rets hd) f hf)
    exact List.mem_map.2 ⟨d', h1, rfl⟩

/-- **The check of the simulation accepts the output of the passes** on every program of the class, for every fuel
    above the depth of the output. -/
theorem ProgOK.fwd (h : ProgOK [] Ds root Bs K.rrd) (hp : K.projB = true) (hj : JmpOK Ds) {fc : Nat}
    (hf : depP (cntX [] Ds root K).dr ≤ fc) : fwdB fc Ds (cntX [] Ds root K).dr (cntX [] Ds root K).ss = true := by
  unfold RcRlink.fwdB
  refine List.all_eq_true.2 fun d hd => ?_
  rw [progC_mem h.nd hd, h.progR_src hp hd]
  dsimp only
  rw [h.val hd]
  simp only [oD, Bool.and_eq_true]
  have hF := h.follows hj hd
  refine ⟨⟨beq_self_eq_true _, by simp⟩, hF.cfB (h.names hp hd) (Nat.le_trans ?_ hf)
    (hF.crN_le (fun _ => Nat.le_refl _) _) fun _ _ => rfl⟩
  unfold depP
  rw [h.dr_eq hp]
  exact le_foldr_max (List.mem_map.2 ⟨oD [] Ds root K d, List.mem_map.2 ⟨d, hd, rfl⟩, rfl⟩)

end PureVeir.Proof.RcMain.Gate
