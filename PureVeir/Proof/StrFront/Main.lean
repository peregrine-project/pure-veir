module

public import PureVeir.Proof.StrFront.Tab
import all PureVeir.Compiler.StrSrc
import all PureVeir.Compiler.ArrUSize
import all PureVeir.Semantics.Builtins
import all Lean.Compiler.LCNF.Basic
import all Init.Prelude

/-!
# Programs with strings

**`callDecl_str`**: a run of the source `progStr ds` with a number as result is a run of `progSrc (strDs ds)`, the program with
byte arrays. **`lib_rcFrontS_src_start`**: the theorem on the emitted program, from the run of the source with strings.
-/

@[expose] public section

namespace PureVeir.Proof.StrFront

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain

/-! ## The literals of a code -/

theorem strLV_lits {L : List String} (box : Bool) (v : LetValue .impure)
    (h : ∀ s ∈ (match v with | .lit (.str s) => [s] | _ => [] : List String), s ∈ L) : strLV litCall box v = strLV (litIn L) box v := by
  cases v with
  | lit l =>
    cases l with
    | str s => simp only [strLV, litIn]; rw [ite_eq_left (h s (by simp))]
    | _ => simp only [strLV]
  | _ => simp only [strLV]

/-- The pass reads only the literals of the code. -/
theorem strK_lits {L : List String} : ∀ c : Code .impure, (∀ s ∈ litsOf c, s ∈ L) → strK litCall c = strK (litIn L) c
  | .let d k, h => by
    rw [litsOf] at h
    simp only [strK, strL]
    rw [strK_lits k fun s hs => h s (List.mem_append.2 (.inr hs)), strLV_lits _ d.value fun s hs => h s (List.mem_append.2 (.inl hs))]
  | .jp d k, h => by
    rw [litsOf] at h
    simp only [strK]
    rw [strK_lits k fun s hs => h s (List.mem_append.2 (.inr hs)), strK_lits d.value fun s hs => h s (List.mem_append.2 (.inl hs))]
  | .cases cs, h => by
    rw [litsOf] at h
    simp only [strK]
    congr 2
    apply Array.map_congr_left
    rintro ⟨a, ha⟩ hm
    simp only
    rw [strK_lits a.getCode fun s hs => h s (List.mem_flatMap.2 ⟨⟨a, ha⟩, Array.mem_toList_iff.2 hm, hs⟩)]
  | .uset x i y k g, h => by rw [litsOf] at h; simp only [strK]; rw [strK_lits k h]
  | .sset x i off y ty k g, h => by rw [litsOf] at h; simp only [strK]; rw [strK_lits k h]
  | .inc x n c p k g, h => by rw [litsOf] at h; simp only [strK]; rw [strK_lits k h]
  | .dec x n c p o k g, h => by rw [litsOf] at h; simp only [strK]; rw [strK_lits k h]
  | .return _, _ => by rw [strK, strK] <;> simp
  | .jmp _ _, _ => by rw [strK, strK] <;> simp
  | .unreach _, _ => by rw [strK, strK] <;> simp
  | .oset .., _ => by rw [strK, strK] <;> simp
  | .setTag .., _ => by rw [strK, strK] <;> simp
  | .del .., _ => by rw [strK, strK] <;> simp
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem ha; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-! ## The names of the added functions -/

/-- The part of a name before its last component. -/
def preS : Name → Name
  | .str p _ => p
  | _ => .anonymous

/-- The added functions have different names. -/
theorem fns_nodup : (strFns.map (·.1)).Nodup := by decide

/-- No added function has the name of a literal. -/
theorem fns_lit : ∀ e ∈ strFns, ∀ s, litN s ≠ e.1 := by
  have h : ∀ n ∈ strFns.map (·.1), preS n ≠ .anonymous := by decide
  have h' : ∀ bs, preS (numsN bs) = .anonymous := fun bs => by cases bs <;> rfl
  exact fun e he s hs => h _ (List.mem_map_of_mem he) ((congrArg preS hs).symm.trans (h' _))

theorem numsN_inj : ∀ {bs cs : List Nat}, numsN bs = numsN cs → bs = cs
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | b :: bs, c :: cs, h => by
    simp only [numsN, Name.num.injEq] at h
    rw [h.2, numsN_inj h.1]
/-- Different literals have different names. -/
theorem litN_inj {s t : String} (h : litN s = litN t) : s = t := bytesS_inj (numsN_inj h)

theorem find_nodup {α : Type} {l : List (Name × α)} (h : (l.map (·.1)).Nodup) {e : Name × α} (he : e ∈ l) :
    l.find? (·.1 == e.1) = some e := by
  induction l with
  | nil => cases he
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 he with rfl | he
    · simp only [List.find?_cons, beq_self_eq_true]
    · have hc : (a.1 == e.1) = false := beq_eq_false_iff_ne.2 fun hc => h.1 (by rw [hc]; exact List.mem_map_of_mem he)
      simp only [List.find?_cons, hc]
      exact ih h.2 he

/-! ## The two programs -/

section
variable {ds : List (Decl .impure)}

theorem srcS_none {f : Name} (h : srcPrimsS f = none) : strPrims f = none ∧ srcPrims f = none := by
  unfold srcPrimsS at h
  cases h' : strPrims f with
  | none => rw [h'] at h; exact ⟨rfl, h⟩
  | some p => rw [h'] at h; cases h

/-- The declaration of a name without a builtin. -/
theorem decl_str {f : Name} (hf : srcPrims f = none) : (progSrc (strDs ds)).decl? f =
    (((strKeep ds).find? (·.name == f)).map (strD litCall)).or
      (((strFns.find? (·.1 == f)).map fun e => bdDecl e.1 e.2.1 e.2.2).or (((litsD (strKeep ds)).find? (litN · == f)).map litD)) := by
  simp only [progSrc, hf, Option.isSome_none, Bool.false_eq_true, ite_false, strDs]
  rw [List.find?_append, List.find?_append, List.find?_map, List.find?_map, List.find?_map, Option.or_assoc]
  rfl

theorem keep_find {f : Name} (hf : srcPrimsS f = none) : (strKeep ds).find? (·.name == f) = ds.find? (·.name == f) := by
  rw [strKeep, List.find?_filter]
  congr 1
  funext d
  cases h : d.name == f with
  | false => simp
  | true => rw [beq_iff_eq.1 h, hf]; rfl

theorem keep_mem {d : Decl .impure} (h : d ∈ strKeep ds) : d ∈ ds := (List.mem_filter.1 h).1

variable (hok : strOK ds = true)
include hok

theorem ok_name {f : Name} (h : f ∈ strFns.map (·.1) ++ (litsD (strKeep ds)).map litN) :
    srcPrimsS f = none ∧ (strKeep ds).find? (·.name == f) = none := by
  have := List.all_eq_true.1 hok f h
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, Option.isNone_iff_eq_none] at this
  exact ⟨this.1, List.find?_eq_none.2 fun d hd h' => this.2 d (keep_mem hd) (beq_iff_eq.1 h')⟩

omit hok in
theorem base_src {f : Name} (hf : f ∈ baseNs) : f ≠ ``Array.usize ∧ (impurePrims false f).isSome := by
  revert f
  simp only [baseNs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> first | rfl | simp

/-! ### Any program with the new declarations

`Q`: the new declarations with any table of builtins that has the operations of `baseNs` on the byte arrays of `BRep`. -/

section
variable [BRep] [BKeep] {Q : IProg}

theorem fns_strG (he : Q.decl? = (progSrc (strDs ds)).decl?) (hb : ∀ f ∈ baseNs, Q.prim? f = baseP f) : FnsS Q where
  base f hf := by
    obtain ⟨h1, h2⟩ := base_src hf
    refine ⟨?_, hb f hf⟩
    have e : srcPrims f = impurePrims false f := by rw [srcPrims, ite_eq_right h1]
    rw [he]
    simp only [progSrc, e, h2, ite_true]
  fns e hm := by
    obtain ⟨h1, h2⟩ := ok_name hok (List.mem_append.2 (.inl (List.mem_map_of_mem hm)))
    rw [he, decl_str (srcS_none h1).2, h2, find_nodup fns_nodup hm]; rfl

theorem lit_strG (he : Q.decl? = (progSrc (strDs ds)).decl?) (hb : ∀ f ∈ baseNs, Q.prim? f = baseP f) {s : String}
    (hs : s ∈ litsD (strKeep ds)) : Call Q (litN s) [] (strB s) := by
  obtain ⟨h1, h2⟩ := ok_name hok (List.mem_append.2 (.inr (List.mem_map_of_mem hs)))
  have h3 : strFns.find? (·.1 == litN s) = none := List.find?_eq_none.2 fun e he h => fns_lit e he s (beq_iff_eq.1 h).symm
  have h4 : (litsD (strKeep ds)).find? (litN · == litN s) = some s := by
    cases h : (litsD (strKeep ds)).find? (litN · == litN s) with
    | none => exact absurd (beq_self_eq_true _) (List.find?_eq_none.1 h s hs)
    | some t =>
      have := beq_iff_eq.1 (List.find?_some (p := fun t => litN t == litN s) h)
      rw [litN_inj this]
  have hd : Q.decl? (litN s) = some (litD s) := by
    rw [he, decl_str (srcS_none h1).2, h2, h3, h4]; rfl
  refine bd_call hd rfl (.ret (lit_ev (fns_strG hok he hb) [] _ ?_))
  intro b hb
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hb
  exact u.toNat_lt

omit hok [BKeep] in
theorem srcT_none {f : Name} (h : srcPrimsS f = none) : srcT f = none := by
  obtain ⟨h1, h2⟩ := srcS_none h
  have h3 : strT f = none := strPrimsG_none h1
  rw [srcT, h3, h2]; rfl

/-- **The premises of the simulation, for any table of builtins** `S` of the source: on the names of the two tables of the pass it
    is `srcT`, and each other builtin keeps its name and gives the same on the new values. -/
theorem sim_strG {S : Name → Option (Nat × (List IVal → Option IVal))} (he : Q.decl? = (progSrc (strDs ds)).decl?)
    (hb : ∀ f ∈ baseNs, Q.prim? f = baseP f) (hS : ∀ f ∈ tabNs, S f = srcT f)
    (hr : ∀ f, f ∉ tabNs → ∀ ar g, S f = some (ar, g) → (srcPrims f).isSome ∧ ∃ g', Q.prim? f = some (ar, g') ∧
      ∀ π vs w, g vs = some w → g' (vs.map (sV π)) = some (sV π w)) :
    SimS { decl? := (progStr ds).decl?, prim? := S } Q (litsD (strKeep ds)) := by
  have hF := fns_strG hok he hb
  have key : ∀ f ar g, S f = some (ar, g) → ∀ b, Q.arity? (strRen b f) = some ar ∧
      ∀ π vs w, vs.length = ar → g vs = some w → Call Q (strRen b f) (vs.map (sV π)) (sV π w) := by
    intro f ar g hg b
    rcases strRen_cases f with ⟨e, he, rfl, h⟩ | ⟨e, he, rfl, h⟩ | ⟨hn, h⟩
    · rw [hS _ (List.mem_append.2 (.inl (List.mem_map_of_mem he)))] at hg
      obtain ⟨hm, g', hg', hc⟩ := cmpTab_ok e he
      rw [hg] at hg'; cases hg'
      have hb : e.2 ∈ baseNs := by
        simp only [cmpNs, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h | h <;> rw [h] <;> simp [baseNs]
      have hbox : (boxN e.2, 2, Bd.box e.2) ∈ strFns := by
        simp only [strFns, List.mem_append]
        exact .inl (.inr (List.mem_map.2 ⟨e.2, hm, rfl⟩))
      have hr : ∀ vs w, g vs = some w → Call Q (if b then boxN e.2 else e.2) vs w ∧
          ∀ π, vs.map (sV π) = vs ∧ sV π w = w := by
        intro vs w hw
        obtain ⟨x, y, c, rfl, rfl, hc⟩ := hc _ hF vs w hw
        refine ⟨?_, fun π => ⟨by simp, sV_boolI c⟩⟩
        cases b
        · exact hc
        · exact hF.f hbox rfl (box_ev hc)
      rw [h]
      refine ⟨?_, fun π vs w _ hw => ?_⟩
      · cases b
        · have : ∃ g, baseP e.2 = some (2, g) := by
            simp only [cmpNs, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h | h | h | h | h | h <;> rw [h] <;> exact ⟨_, rfl⟩
          obtain ⟨g', h'⟩ := this
          exact hF.arB hb h'
        · exact hF.ar hbox
      · obtain ⟨h1, h2⟩ := hr vs w hw
        rw [(h2 π).1, (h2 π).2]; exact h1
    · rw [hS _ (List.mem_append.2 (.inr (List.mem_map_of_mem he)))] at hg
      obtain ⟨ar', g', hg', hc⟩ := opTab_ok e he
      rw [hg] at hg'; cases hg'
      rw [h]; exact hc _ hF
    · rw [h]
      obtain ⟨h1, g', h2, hc⟩ := hr f hn ar g hg
      have h3 : Q.decl? f = none := by rw [he]; simp only [progSrc, h1, ite_true]
      exact ⟨by unfold IProg.arity?; rw [h3, h2]; rfl, fun π vs w hl hw =>
        .prim h3 h2 (by rw [List.length_map, hl]) (hc π vs w hw)⟩
  refine ⟨fun f d hd => ?_, fun f ar g _ h b => (key f ar g h b).1, fun f ar g _ h b => (key f ar g h b).2,
    fun s hs => lit_strG hok he hb hs⟩
  simp only [progStr] at hd
  split at hd
  · cases hd
  · rename_i hs
    have hf : srcPrimsS f = none := by
      cases h : srcPrimsS f with
      | none => rfl
      | some p => rw [h] at hs; exact absurd rfl hs
    refine ⟨strRen_self (srcT_none hf), by rw [he, decl_str (srcS_none hf).2, keep_find hf, hd]; rfl, fun b hb => strK_lits b fun s hs => ?_⟩
    rw [← keep_find hf] at hd
    simp only [litsD, List.mem_eraseDups, List.mem_flatMap]
    exact ⟨d, List.mem_of_find?_eq_some hd, by rw [hb]; exact hs⟩

omit hok in
/-- A run with a number as result, from the simulation. -/
theorem run_strG {P : IProg} {L : List String} (hS : SimS P Q L) {n k : Nat} {root : Name} (hroot : srcPrimsS root = none)
    (h : callDecl P n root [] = .ok (.num k)) : ∃ m, callDecl Q m root [] = .ok (.num k) := by
  obtain ⟨h1, -⟩ := (sim_aux hS n).2.2.1 root [] _ h rfl
  have := h1 false
  rwa [strRen_self (srcT_none hroot), sV_num] at this
end

/-! ### The λpure program -/

omit hok in
theorem kCtor : @BKeep bCtor :=
  letI := bCtor
  { sV_mkB := fun _ bs => sV_bytesI bs, rd_sV := fun h => bytesOfI?_sV h }

omit hok in
theorem baseP_ctor {f : Name} (hf : f ∈ baseNs) : @baseP bCtor f = impurePrims false f := by
  revert f
  simp only [baseNs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> rfl

omit hok in
/-- A builtin that is in no table of the pass is one of λpure. -/
theorem srcS_rest {f : Name} (hn : f ∉ tabNs) {p : Nat × (List IVal → Option IVal)} (h : srcPrimsS f = some p) : srcPrims f = some p := by
  letI := bCtor; letI := kCtor
  have h1 : strPrims f = none := by
    cases h1 : strPrims f with
    | none => rfl
    | some p => exact absurd (List.mem_append.2 (.inr (strT_mem (f := f) h1))) hn
  rw [srcPrimsS, h1] at h; exact h

omit hok in
/-- The two names that `prim_sV` does not have are in the table. -/
theorem not_tab {f : Name} (hn : f ∉ tabNs) : f ≠ ``String.decEq ∧ f ≠ ``Char.ofNatAux := by
  constructor <;> rintro rfl <;> exact hn (List.mem_append.2 (.inr (by simp [opTab, strOps])))

/-- **The premises of the simulation.** -/
theorem sim_str : @SimS bCtor (progStr ds) (progSrc (strDs ds)) (litsD (strKeep ds)) := by
  letI := bCtor; letI := kCtor
  refine sim_strG hok (Q := progSrc (strDs ds)) (S := srcPrimsS) rfl (fun f hf => ?_) (fun f _ => rfl) fun f hn ar g hg => ?_
  · rw [baseP_ctor hf]; exact (by rw [srcPrims, ite_eq_right (base_src hf).1] : srcPrims f = _)
  · have h2 := srcS_rest hn hg
    refine ⟨by rw [h2]; rfl, g, h2, fun π vs w hw => ?_⟩
    unfold srcPrims at h2
    split at h2
    · cases h2
      simp only at hw
      split at hw
      · obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
        simp [arrOfI?_sV hx]
      · cases hw
    · exact prim_sV (not_tab hn).1 (not_tab hn).2 h2 hw

/-- **A run of the source with strings** is a run of the program with byte arrays, with the same number as result. -/
theorem callDecl_str {n k : Nat} {root : Name} (hroot : srcPrimsS root = none)
    (h : callDecl (progStr ds) n root [] = .ok (.num k)) : ∃ m, callDecl (progSrc (strDs ds)) m root [] = .ok (.num k) :=
  letI := bCtor
  letI := kCtor
  run_strG (sim_str hok) hroot h
end

/-! ## The program theorem from the source with strings -/

open Veir Veir.Data
open PureVeir.Proof.ArrFront PureVeir.Proof.Arena PureVeir.Proof.Ren PureVeir.Proof.Loop PureVeir.Proof.RcNumR PureVeir.Proof.RcMain.Live.Reu
open PureVeir.Proof.RcMain.ArrF PureVeir.Proof.RcMain.Free.Reu.ArrS PureVeir.Proof.RcLink PureVeir.Proof.RcFront
open PureVeir.Proof.RcBlink PureVeir.Proof.RcTag
open PureVeir.Proof.NumAlloc (NumHandlers ownShapesB)
open PureVeir.Proof.Mpn (KernelRuns)
open PureVeir.Proof.RcMain.Free (cntMode cntModeA cntRep RtCnt FreeBigOK RunFreed CNum)
open PureVeir.Proof.RcRlink (srcD Kd)
open PureVeir.Proof.Used
open PureVeir.Proof.Mpn.Cnt (cntStart)

attribute [local instance] cntStart

/-- **The theorem for programs with strings**, byte arrays, arrays, closures and numbers: `lib_rcFrontA_src_start` for the
    declarations `ds` with strings. The premise `hrun` is on the source `progStr ds`, where the operations on strings are Lean's;
    the emitted program is that of `uszDs (strDs ds)`. -/
theorem lib_rcFrontS_src_start {ctx ctx' : WfIRContext OpCode} {M : ModuleEnv ctx} {M' : ModuleEnv ctx'} {K : List ByteArray}
    {kb : Nat} {T : MTy → TypeAttr} {on lp : Bool} {dr ds : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool}
    {Yv : Name → List FVarId} {Cs Bs : List Name} {root : Name} {e : FVarId} {A : Fl.Tab} {fa fc : Nat}
    (hT : TOK T) (hM : KeptP K M') (hN : KeptN K M') (hR : ownShapesB M T = true)
    (hK : KernelRuns (keptO K (interpretSym M'))) (h : rcFragA dr ss F Yv Cs Bs = true)
    (hO : outA on lp dr ss Cs Bs = true) (hP : shapesA M T (finA on lp (tableA dr ss Cs Bs)) = true)
    (hU : partB K kb M M' (sym (mangle (nameStr root))) = true) (hroot : root ∈ dr.map (·.name))
    (har : arA dr ss root = 0) (hstr : strOK ds = true) (hok : uszOK (strDs ds) = true) (hr : srcPrimsS root = none)
    (hS : srcGateA A fa fc e root (uszDs (strDs ds)) dr ss = true) {n₀ k : Nat}
    (hrun : callDecl (progStr ds) n₀ root [] = .ok (.num k))
    (l : Nat) (hb : (MemoryState.ofModule M' l).nextBase < 2 ^ 64) :
    (∃ r, interpretSym M' (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M' l) = .ok r ∧
      RunFreed (MemoryState.ofModule M' l).objects.size k r ∧ NLA r.1 ∧
      r.1.depth = (MemoryState.ofModule M' l).depth) ∨
    ∀ Fu fi fuel n, ∃ op, @knotP decCArr (numRt (wholeP K M M') T Fu) T fi
      (fueled (fuel + 4) (finA on lp (tableA dr ss Cs Bs))) n (sym (mangle (nameStr root))) #[]
        (MemoryState.ofModule M' l) = .fail op := by
  obtain ⟨m, hm⟩ := callDecl_str hstr hr hrun
  exact ArrFront.USz.lib_rcFrontA_src_start hT hM hN hR hK h hO hP hU hroot har hok (srcS_none hr).2 hS hm l hb

end PureVeir.Proof.StrFront
