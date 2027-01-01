module

public import PureVeir.Proof.Gate.ArrRc
public import PureVeir.Proof.ArrFront.Opq
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all PureVeir.Compiler.ArrMain
import all PureVeir.Proof.RcReuse.LinkB
import all PureVeir.Proof.ArrFront.EmitA
import all PureVeir.Proof.ArrFront.FwdA
import all PureVeir.Proof.ArrFront.FlowA
import all PureVeir.Proof.ArrFront.Src
import all PureVeir.Proof.ArrFront.SrcRun
import all Lean.Compiler.LCNF.Basic

/-!
# The gate of the route with arrays on the class of source programs

`classA root ds`: the class for the route with arrays. For a program of the class, after the pass `uqP`:

* `classA_frag`: `rcFragA` accepts the counted program;
* `classA_gate`: `srcGateA` is `flowA`; its other two checks (`srcA`, `fwdBA`) hold;
* `classA_accepts`: `srcGateO`, the gate of the program theorem from a run over opaque arrays, accepts the program.

`flowA` says that the program never takes an array for a constructor. The types of λpure do not tell the two apart, so no class
by λpure typing gives it. `srcGateO` does not have this part (`ArrFront/Opq.lean`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.Uniq
open PureVeir.Proof.RcMain.Live.Reu
open PureVeir.Proof.RcRlink (Kd Cnt srcD cfB)
open PureVeir.Proof.ArrFront (cntOfA csA bsA dsA nmD nmsA srcA fwdBA srcGateA arrPrims srcGateO namesO)
open PureVeir.Proof.ArrFront.Fl (progS flowA)
open PureVeir.Proof.RcMain.ArrF (arrN bytN progO arrMem)
open PureVeir.Proof.RcMain.Free.Reu.ArrS (rcFragA)

/-! ## The class -/

/-- **The class of source programs for the route with arrays**: `classX` for the array functions, and on the declarations that
`root` reaches:

* each jump goes to a join point in scope;
* no constructor is `Array.mk` or `ByteArray.mk`, and no alternative of a `match` has the tag 250 or one from `2^63` on;
* no function is named as an array function with `sem` behind it, and no symbol is `pg_arr_excl` or `pg_bytes_excl`. -/
def classA (root : Name) (ds : List (Decl .impure)) : Bool :=
  let Ks := keep (reachD root ds) ds
  classX arrMem root ds && Ks.all lblD && Ks.all (fun d => sqB true (bodyD d)) &&
  Ks.all (fun d => arrMem.all fun e => decide (d.name ≠ .str e.name "sem")) &&
  (Ks.map (·.name) ++ (bsX arrMem root ds ++ arrMem.map (·.name))).all fun f =>
    decide (sy f ≠ "pg_arr_excl") && decide (sy f ≠ "pg_bytes_excl")

variable {e : FVarId} {root : Name} {ds : List (Decl .impure)} {K : Kd} {fc : Nat}

theorem closD_sub (e : FVarId) (d : Decl .impure) (g : Name) : g ∈ closD d ↔ g ∈ RCB.papNames (bodyD (subD e d)) := by
  cases hv : d.value with
  | code b =>
    have : bodyD (subD e d) = subB e b := by rw [subD_code hv]; rfl
    rw [mem_closD_pap hv, this, mem_paps_subB]
  | extern x =>
    have h1 : subD e d = d := by unfold subD; rw [hv]
    have h2 : bodyD d = .return ⟨.anonymous⟩ := by unfold bodyD; rw [hv]
    rw [h1, h2]
    simp [closD, hv, RCB.papNames]

/-- The companions of the source are the names in its closures. -/
theorem mem_csA (g : Name) : g ∈ csA root ds ↔ g ∈ cloN (srcD e root ds) := by
  unfold csA csOf
  rw [List.mem_eraseDups, List.mem_flatMap]
  show _ ↔ g ∈ ((keep (reachD root ds) ds).map (subD e)).flatMap fun d => RCB.papNames (bodyD d)
  rw [List.flatMap_map, List.mem_flatMap]
  exact exists_congr fun d => and_congr_right fun _ => closD_sub e d g

theorem csA_nodup : (csA root ds).Nodup := nodup_dups _

/-- **After the pass a program of the class meets the conditions of the route with arrays.** -/
theorem classA_sound {rrd : RCB.RMode} (hf : freshE e = true) (h : classA root ds = true) :
    srcA e root (uqP ds) = true ∧ ProgOK arrMem (srcD e root (uqP ds)) root (bsA root (uqP ds)) rrd ∧
      SymOK (srcD e root (uqP ds)) (bsA root (uqP ds) ++ arrMem.map (·.name)) ∧
      ArrOK (srcD e root (uqP ds)) (bsA root (uqP ds)) ∧ JmpOK (srcD e root (uqP ds)) ∧
      ∀ d ∈ srcD e root (uqP ds), d.name ∈ cloN (srcD e root (uqP ds)) → d.params.size < 8190 := by
  unfold classA at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hX, hl⟩, hq⟩, hs⟩, hx⟩ := h
  have hj := classX_jumps (e := e) hX hl
  obtain ⟨⟨s1, s2, s3⟩, hP, hy, har⟩ := classX_sound (rrd := rrd) ExOK.arr hf hX
  have hX' := hX
  unfold classX at hX'
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hX' hq hs hx
  have hn : (ds.map (·.name)).Nodup := hX'.1.1.1.1.1.1.1.1
  have hD := hX'.1.1.1.1.1.1.2
  have hn' : ((uqP ds).map (·.name)).Nodup := by rw [uqP_names]; exact hn
  have hsub := reachD_uq (root := root) hn
  have hmem : ∀ d' ∈ srcD e root (uqP ds), ∃ d ∈ keep (reachD root ds) ds, d' = outD e d := fun d' hd' => by
    rw [srcD_uq] at hd'
    obtain ⟨d, h1, rfl⟩ := List.mem_map.1 hd'
    obtain ⟨h2, h3⟩ := List.mem_filter.1 h1
    exact ⟨d, List.mem_filter.2 ⟨h2, List.contains_iff_mem.2 (hsub _ (List.contains_iff_mem.1 h3))⟩, rfl⟩
  have hbs : ∀ f ∈ bsX arrMem root (uqP ds), f ∈ bsX arrMem root ds := fun f h1 => by
    obtain ⟨h1, h2⟩ := mem_bsX.1 h1
    obtain ⟨h3, h4⟩ := List.mem_filter.1 h1
    refine mem_bsX.2 ⟨List.mem_filter.2 ⟨hsub f h3, ?_⟩, h2⟩
    rw [uqP_decl] at h4
    simpa using h4
  refine ⟨?_, hP, hy, ⟨?_, fun d' hd' x hx' => ?_, fun f hf' => ?_, fun d' hd' => ?_⟩, hj, har⟩
  · unfold srcA
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨s1, s2⟩, fun f hf' => ?_⟩, s3⟩
    by_cases h1 : f ∈ arrMem.map (·.name)
    · exact List.mem_append_right _ h1
    · exact List.mem_append_left _ (hP.prim f (mem_bsX.2 ⟨hf', fun x hx' h2 => h1 (List.mem_map.2 ⟨x, hx', h2.symm⟩)⟩))
  · refine List.nodup_append.2 ⟨hP.nd, List.nodup_append.2 ⟨((reachD_closed root hn').2.1.filter _).filter _, arrMem_nodup,
      fun a ha b hb h1 => ?_⟩, fun a ha b hb h1 => ?_⟩
    · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hb
      exact (mem_bsX.1 ha).2 x hx' h1
    · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 ha
      rcases List.mem_append.1 hb with hb | hb
      · subst h1
        obtain ⟨d, hd, rfl⟩ := hmem d' hd'
        have h2 := (List.mem_filter.1 (mem_bsX.1 hb).1).2
        have h3 := progC_mem hn' (List.mem_map.2 ⟨d, (List.mem_filter.1 hd).1, rfl⟩ : uqD d ∈ uqP ds)
        rw [uqD_name] at h3
        rw [outD_name, h3] at h2; cases h2
      · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hb
        exact hP.exD d' hd' x hx' h1
  · obtain ⟨d, hd, rfl⟩ := hmem d' hd'
    rw [outD_name]; exact hs d hd x hx'
  · refine hx f ?_
    rcases List.mem_append.1 hf' with h1 | h1
    · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 h1
      obtain ⟨d, hd, rfl⟩ := hmem d' hd'
      exact List.mem_append_left _ (List.mem_map.2 ⟨d, hd, (outD_name e d).symm⟩)
    · exact List.mem_append_right _ ((List.mem_append.1 h1).elim (fun h => List.mem_append_left _ (hbs f h))
        fun h => List.mem_append_right _ h)
  · obtain ⟨d, hd, rfl⟩ := hmem d' hd'
    obtain ⟨b, hv, -⟩ := tyD_code (hD d hd).1.1
    have h1 := hq d hd
    unfold bodyD at h1
    rw [hv] at h1
    exact sqB_outD hv h1

/-! ## The check that the counted program follows the source -/

section
variable {Ds : List (Decl .impure)} {Bs : List Name}

theorem dsA_name {f : Name} : f ∈ (dsA Ds).map (·.name) ↔ f ∈ Ds.map (·.name) ∨ f ∈ nmsA := by
  rw [ArrFront.dsA_names, List.mem_append]

/-- The names of the output satisfy the check of the route with arrays. -/
theorem ProgOK.namesA (h : ProgOK arrMem Ds root Bs K.rrd) (hp : K.projB = true) {d : Decl .impure} (hd : d ∈ Ds) :
    NmC (dsA Ds) (cntX arrMem Ds root K).dr (cntX arrMem Ds root K).ss K.rrd (oB arrMem Ds root K d) := by
  refine ⟨fun f hf hr => ?_, fun s hs hk => ?_, fun f hf => ?_⟩
  · rcases h.outCalled hd f hf with ⟨h1, -⟩ | ⟨s, -, rfl, -⟩
    · unfold nameOKB
      by_cases hm : f ∈ (dsA Ds).map (·.name)
      · rw [decide_eq_true hm, Bool.true_or]
      · rcases h.srcCalled hd f h1 with ⟨d', h2, rfl⟩ | ⟨h2, h3⟩ | ⟨x, hx, rfl⟩
        · exact absurd (dsA_name.2 (.inl (List.mem_map.2 ⟨d', h2, rfl⟩))) hm
        · have h4 : (progC (dsA Ds)).decl? f = none :=
            List.find?_eq_none.2 fun d' hd' e => hm (List.mem_map.2 ⟨d', hd', beq_iff_eq.1 e⟩)
          rw [decide_eq_true (h.prim f h3), h4, h.progR_none hp h2 hr]
          simp
        · exact absurd (dsA_name.2 (.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨x, hx, rfl⟩))))) hm
    · exact absurd (rtName_sk s) hr
  · have hs' : s ∈ ssN arrMem Ds root K := by
      rcases h.outCalled hd _ hs with ⟨-, h1⟩ | ⟨s', h1, h2, -⟩
      · exact absurd (rtName_sk s) h1
      · obtain rfl := sk_inj hk (sks_ok s' h1) (by rw [h2])
        exact mem_ssN.2 ⟨h1, h.used_iff.2 ⟨d, hd, hs⟩⟩
    exact ⟨by rw [h.ss_eq hp]; exact hs', h.semOK hp hs'⟩
  · obtain ⟨d', h1, rfl, -⟩ := h.papSrc hd f
      (DeclOK.outPap h.env (h.decl d hd) (h.rtIn hd) (h.s1_src hd) (h.rets hd) f hf)
    exact dsA_name.2 (.inl (List.mem_map.2 ⟨d', h1, rfl⟩))

/-- **`fwdBA` accepts the output of the passes** on every program of the class, for every fuel from the depth of the output
    on. -/
theorem ProgOK.fwdA (h : ProgOK arrMem Ds root Bs K.rrd) (hp : K.projB = true) (hj : JmpOK Ds)
    (hf : depP (cntX arrMem Ds root K).dr ≤ fc) :
    fwdBA fc Ds (cntX arrMem Ds root K).dr (cntX arrMem Ds root K).ss = true := by
  unfold fwdBA
  refine List.all_eq_true.2 fun d hd => ?_
  have h1 : (progS Ds).decl? d.name = some d := progC_mem h.nd hd
  rw [h1, h.progO_src hp hd]
  dsimp only
  rw [h.val hd]
  simp only [oD, Bool.and_eq_true]
  have hF := h.follows hj hd
  refine ⟨⟨beq_self_eq_true _, by simp⟩, hF.cfB (h.namesA hp hd) (Nat.le_trans ?_ hf)
    (hF.crN_le (fun _ => Nat.le_refl _) _) fun _ _ => rfl⟩
  unfold depP
  rw [h.dr_eq hp]
  exact le_foldr_max (List.mem_map.2 ⟨oD arrMem Ds root K d, List.mem_map.2 ⟨d, hd, rfl⟩, rfl⟩)

end

/-! ## The gate -/

/-- **The check of the counted program with arrays accepts every program of the class after `uqP`**, for all kinds of the
    emitter with borrowed projections. -/
theorem classA_frag (hp : K.projB = true) (hf : freshE e = true) (h : classA root ds = true) :
    rcFragA (cntOfA e root (uqP ds) K).dr (cntOfA e root (uqP ds) K).ss (cntOfA e root (uqP ds) K).F
      (cntOfA e root (uqP ds) K).Yv (csA root (uqP ds)) (bsA root (uqP ds)) = true := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := classA_sound (rrd := K.rrd) hf h
  rw [cntOfA_eq]
  exact h1.fragA hp h2 h3 h4 (fun g => mem_csA g) csA_nodup h5

/-- No function of the program has the name of the external `pg_free_big`. -/
theorem classA_big (hp : K.projB = true) (hf : freshE e = true) (h : classA root ds = true) :
    "pg_free_big" ∉ Free.Reu.ArrS.namesA (cntOfA e root (uqP ds) K).dr (cntOfA e root (uqP ds) K).ss (csA root (uqP ds))
      (bsA root (uqP ds)) := by
  obtain ⟨-, h1, h2, h3, -, -⟩ := classA_sound (rrd := K.rrd) hf h
  rw [cntOfA_eq]
  exact fun hs => ((h1.symbolsA hp h2 h3 (fun g hg => (mem_csA g).1 hg) csA_nodup).2 _ hs).2 rfl

/-- **Of the source gate only `flowA` can refuse a program of the class after `uqP`**, for every fuel `fc` from the depth of the
    counted program on. -/
theorem classA_gate (hp : K.projB = true) (hf : freshE e = true) (h : classA root ds = true)
    (hfc : depP (cntOfA e root (uqP ds) K).dr ≤ fc) (A : ArrFront.Fl.Tab) (fa : Nat) :
    srcGateA A fa fc e root (uqP ds) (cntOfA e root (uqP ds) K).dr (cntOfA e root (uqP ds) K).ss =
      flowA A fa root (srcD e root (uqP ds)) := by
  obtain ⟨h0, h1, -, -, h4, -⟩ := classA_sound (rrd := K.rrd) hf h
  rw [cntOfA_eq] at hfc ⊢
  unfold srcGateA
  rw [h0, h1.fwdA hp h4 hfc, Bool.true_and, Bool.and_true]

/-- **`srcGateO` accepts every program of the class after `uqP`** that has no function `pg_inc` or `pg_dec`: the gate of the
    program theorem from a run over opaque arrays has no part that can refuse such a program. -/
theorem classA_accepts (hp : K.projB = true) (hf : freshE e = true) (h : classA root ds = true) (hn : namesO ds = true)
    (hfc : depP (cntOfA e root (uqP ds) K).dr ≤ fc) :
    srcGateO fc e root (uqP ds) (cntOfA e root (uqP ds) K).dr (cntOfA e root (uqP ds) K).ss = true := by
  obtain ⟨h0, h1, -, -, h4, -⟩ := classA_sound (rrd := K.rrd) hf h
  rw [cntOfA_eq] at hfc ⊢
  unfold srcGateO
  rw [h0, h1.fwdA hp h4 hfc, Bool.true_and, Bool.and_true, Bool.and_eq_true]
  constructor
  · unfold namesO at hn ⊢
    refine List.all_eq_true.2 fun d hd => ?_
    have h2 : d.name ∈ (uqP ds).map (·.name) := List.mem_map.2 ⟨d, hd, rfl⟩
    rw [uqP_names] at h2
    obtain ⟨d0, h3, h5⟩ := List.mem_map.1 h2
    rw [← h5]; exact List.all_eq_true.1 hn d0 h3
  · refine List.all_eq_true.2 fun d hd => ?_
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hA
    obtain ⟨x, hx, h2⟩ := ArrFront.Fl.isA_mem hA
    exact h1.exD d hd x hx h2.symm

end PureVeir.Proof.RcMain.Gate
