module

public import PureVeir.Proof.Gate.EmitOk
public import PureVeir.Proof.Gate.Full
public import PureVeir.Proof.Gate.ArrGate
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all PureVeir.Compiler.ArrMain
import all Lean.Compiler.LCNF.Basic

/-!
# The emitter succeeds on every declaration of the counted program

`compBR` and `compBA` say that `compileDecl` succeeds on each declaration of the counted program. Here they follow from the
ownership check and the number of arguments of the jumps (`compBR_of`, `compBA_of`), and for a program of the class from a
condition on the source, `jarS` (`classR_comp`, `classA_comp`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.Uniq PureVeir.Proof
open PureVeir.Proof.RcRlink (Kd cntOf)
open PureVeir.Proof.RcMain.Live.Reu (Sk rcFragR rcFragR_sound compBR compCR progR isTok)
open PureVeir.Proof.ArrFront (cntOfA csA bsA)
open PureVeir.Proof.RcMain.ArrF (progG arrMem)
open PureVeir.Proof.RcMain.Free.Reu.ArrS (rcFragA rcFragA_sound compBA compCA)

variable {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId} {Cs Bs : List Name}

/-- **The emitter succeeds on the declarations** of a program that passes the ownership check. -/
theorem compBR_of (h : rcFragR dr ss F Yv Cs Bs = true) (hn : (dr.map (·.name)).Nodup)
    (hA : ∀ d ∈ dr, arC .nil (bodyD d) = true) : compBR dr ss = true := by
  refine List.all_eq_true.2 fun d hd => ?_
  obtain ⟨d', hd', -, he, b, ts, hD⟩ := (rcFragR_sound h).decl d hd
  obtain rfl := RcBlink.inj_of_nodup_map hn hd' hd he
  have h1 := hA d' hd
  unfold bodyD at h1
  rw [hD.val] at h1
  obtain ⟨fn, ms', hc⟩ := compileDecl_okO (Q := progR dr ss) (fun _ => rfl) hD.val hD.htys hD.obj hD.res hD.self hD.own h1 {}
  unfold compCR; rw [hc]; rfl

/-- **The same for a program with arrays.** -/
theorem compBA_of (h : rcFragA dr ss F Yv Cs Bs = true) (hn : (dr.map (·.name)).Nodup)
    (hA : ∀ d ∈ dr, arC .nil (bodyD d) = true) : compBA dr ss = true := by
  refine List.all_eq_true.2 fun d hd => ?_
  obtain ⟨d', hd', -, he, b, ts, hD⟩ := (rcFragA_sound h).decl d hd
  obtain rfl := RcBlink.inj_of_nodup_map hn hd' hd he
  have h1 := hA d' hd
  unfold bodyD at h1
  rw [hD.val] at h1
  obtain ⟨fn, ms', hc⟩ := compileDecl_okO (Q := progG dr ss) (rcFragA_sound h).phi.decl hD.val hD.htys hD.obj hD.res
    hD.self hD.own h1 {}
  unfold compCA; rw [hc]; rfl

/-! ## For a program of the class -/

variable {e : FVarId} {root : Name} {ds : List (Decl .impure)} {K : Kd} {Es : List MemCall}

/-- The jumps of the program that the passes get. -/
theorem jarS_src (hS : classX Es root ds = true) (hj : jarS root ds = true) :
    ∀ d ∈ RcRlink.srcD e root (uqP ds), arC .nil (bodyD d) = true := by
  intro d' hd'
  unfold classX at hS
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hS
  have hn : (ds.map (·.name)).Nodup := hS.1.1.1.1.1.1.1.1
  rw [srcD_uq] at hd'
  obtain ⟨d, h2, rfl⟩ := List.mem_map.1 hd'
  obtain ⟨h3, h4⟩ := List.mem_filter.1 h2
  have hm : d ∈ keep (reachD root ds) ds :=
    List.mem_filter.2 ⟨h3, List.contains_iff_mem.2 (reachD_uq hn _ (List.contains_iff_mem.1 h4))⟩
  obtain ⟨b, hv, -⟩ := tyD_code (hS.1.1.1.1.1.1.2 d hm).1.1
  have h5 := List.all_eq_true.1 hj d hm
  unfold bodyD at h5
  rw [hv] at h5
  exact arC_outD hv h5

/-- The jumps of the counted program. -/
theorem ProgOK.jumps {Ds : List (Decl .impure)} {Bs : List Name} (hp : K.projB = true) (h : ProgOK Es Ds root Bs K.rrd)
    (hj : JmpOK Ds) (hs : ∀ d ∈ Ds, arC .nil (bodyD d) = true) :
    ∀ d ∈ (cntX Es Ds root K).dr, arC .nil (bodyD d) = true := by
  intro d' hd'
  rw [h.dr_eq hp] at hd'
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
  exact arC_fw (h.follows hj hd) (fun _ _ _ h => h) (hs d hd)

/-- **The emitter succeeds on every declaration of the counted program** for a program of the class with the right number of
    arguments in its jumps. -/
theorem classR_comp (hp : K.projB = true) (hf : freshE e = true) (h : classR root ds = true) (hj : jarS root ds = true) :
    compBR (cntOf e root (uqP ds) K).dr (cntOf e root (uqP ds) K).ss = true := by
  have hS : classS root ds = true := by unfold classR at h; exact (Bool.and_eq_true _ _ ▸ h).1
  obtain ⟨-, h1, h2, h3⟩ := classS_sound (rrd := K.rrd) hf hS
  have hg := RcRlink.cntGate_sound (infer_accepts h1 hp h2 rfl h3)
  rw [cntOf_eq]
  exact compBR_of hg.frag (by rw [dr_names hp h1]; exact h1.nd) (h1.jumps hp (classR_jumps h) (jarS_src hS hj))

/-- **The same for a program with arrays.** -/
theorem classA_comp (hp : K.projB = true) (hf : freshE e = true) (h : classA root ds = true) (hj : jarS root ds = true) :
    compBA (cntOfA e root (uqP ds) K).dr (cntOfA e root (uqP ds) K).ss = true := by
  obtain ⟨-, h1, -, -, h4, -⟩ := classA_sound (rrd := K.rrd) hf h
  have hX : classX arrMem root ds = true := by
    unfold classA at h; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1
  refine compBA_of (classA_frag hp hf h) ?_ ?_
  · rw [cntOfA_eq, dr_names hp h1]; exact h1.nd
  · rw [cntOfA_eq]; exact h1.jumps hp h4 (jarS_src hX hj)

end PureVeir.Proof.RcMain.Gate
