module

public import PureVeir.Proof.Gate.ArrCode
public import PureVeir.Proof.ArrFront.EmitA
import all Init.Prelude
import all Init.Core
import all Init.Meta.Defs
import all Init.Data.Repr
import all Init.Data.Char.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all PureVeir.Compiler.Mlir
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all PureVeir.Compiler.RCReuse
import all PureVeir.Compiler.ArrMain
import all PureVeir.Proof.ArrFront.EmitA
import all PureVeir.Proof.ArrFront.ProgA
import all PureVeir.Proof.ArrFront.Sem
import all Lean.Compiler.LCNF.Basic

/-!
# The check of the counted program with arrays accepts the output of the passes

`cntOfA_eq`: the counted program of the route with arrays is `cntX arrMem`. `ProgOK.fragA`: `rcFragA` accepts it for a program of
the class (`ProgOK arrMem`, `SymOK`, `ArrOK`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Reu
open PureVeir.Proof.RcRlink (Kd Cnt shNm skL)
open PureVeir.Proof.ArrFront (cntOfA inferA progPA arrDecl)
open PureVeir.Proof.RcMain.Free.Reu.ArrS (arA namesA declA rcFragA)
open PureVeir.Proof.RcMain.ArrF (nmkB arrN bytN Xd xOK xSk xMem xsA xnA xsA_names progO progX progX_mem arrMem arrO)
open PureVeir.Proof.RcMain.Free.Reu (altRB)

/-! ## The counted program -/

theorem fm_flatMap {α β γ : Type} {g : α → Option β} {h : α × β → List γ} : ∀ l : List α,
    (l.filterMap fun f => (g f).map fun p => (f, p)).flatMap h = l.flatMap fun f => match g f with
      | some p => h (f, p) | none => []
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons]
    cases hg : g a with
    | none => rw [List.filterMap_cons_none (by rw [hg]; rfl)]; exact fm_flatMap l
    | some p => rw [List.filterMap_cons_some (by rw [hg]; rfl), List.flatMap_cons, fm_flatMap l]

theorem fm_map {α β γ : Type} {g : α → Option β} {h : α × β → γ} : ∀ l : List α,
    (l.filterMap fun f => (g f).map fun p => (f, p)).map h = l.filterMap fun f => match g f with
      | some p => some (h (f, p)) | none => none
  | [] => rfl
  | a :: l => by
    cases hg : g a with
    | none => rw [List.filterMap_cons_none (by rw [hg]; rfl), List.filterMap_cons_none (by rw [hg])]; exact fm_map l
    | some p =>
      rw [List.filterMap_cons_some (by rw [hg]; rfl), List.map_cons, fm_map l,
        List.filterMap_cons_some (b := h (a, p)) (by rw [hg])]

theorem fm_sum {α β : Type} {g : α → Option β} {h : α × β → Nat} : ∀ l : List α,
    ((l.filterMap fun f => (g f).map fun p => (f, p)).map h).sum = (l.map fun f => match g f with
      | some p => h (f, p) | none => 0).sum
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.sum_cons]
    cases hg : g a with
    | none => rw [List.filterMap_cons_none (by rw [hg]; rfl), fm_sum l]; simp
    | some p => rw [List.filterMap_cons_some (by rw [hg]; rfl), List.map_cons, List.sum_cons, fm_sum l]

theorem inferA_eq (P : IProg) (roots : List Name) (projB : Bool) : inferA P roots projB = inferX arrMem P roots projB := by
  have e1 : (((RCB.reach P roots).filterMap fun f => (RCB.bodyOf P f).map fun p => (f, p)).flatMap
      fun q => RCB.papNames q.2.2) = (RCB.reach P roots).flatMap fun f => match RCB.bodyOf P f with
        | some (_, b) => RCB.papNames b
        | none => [] := by
    rw [fm_flatMap]; congr 1; funext f; cases RCB.bodyOf P f <;> rfl
  have e2 : (((RCB.reach P roots).filterMap fun f => (RCB.bodyOf P f).map fun p => (f, p)).map
      fun q => q.2.1.params.size).sum = ((RCB.reach P roots).map fun f => match RCB.bodyOf P f with
        | some (d, _) => d.params.size | none => 0).sum := by
    rw [fm_sum]; congr 2; funext f; cases RCB.bodyOf P f <;> rfl
  have e3 : ∀ keep : List Name, (((RCB.reach P roots).filterMap fun f => (RCB.bodyOf P f).map fun p => (f, p)).map
      fun q => (q.1, q.2.1.params.toList.map fun _ => keep.contains q.1)) =
        (RCB.reach P roots).filterMap fun f => match RCB.bodyOf P f with
          | some (d, _) => some (f, d.params.toList.map fun _ => keep.contains f)
          | none => none := fun keep => by
    rw [fm_map]; congr 1; funext f; cases RCB.bodyOf P f <;> rfl
  unfold inferA inferX sig0 keepN exSig
  dsimp only
  rw [e1, e2, e3]
  rfl

theorem cntOfA_eq (e : FVarId) (root : Name) (ds : List (Decl .impure)) (K : Kd) :
    cntOfA e root ds K = cntX arrMem (dsOf e (reachD root ds) ds) root K := by
  unfold cntOfA cntX
  simp only [inferA_eq]
  rfl

/-! ## The array functions -/

theorem arrMem_ok : (arrMem.all fun e => !"_rcb_re".toList.isPrefixOf (mangleL (nameL e.name)) &&
    decide (e.fl.length = e.ps.length) && decide (Name.str e.name "sem" ∉ natPrimsC) &&
    decide (Name.str e.name "sem" ∉ arrMem.map (·.name))) = true := by decide +kernel

theorem arrMem_nodup : (arrMem.map (·.name)).Nodup := by decide +kernel

theorem ExOK.arr : ExOK arrMem where
  rt e he := by
    have := List.all_eq_true.1 arrMem_ok e he
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    unfold rtSym; rw [sy_toList]; exact this.1.1.1
  nd := arrMem_nodup
  len e he := by
    have := List.all_eq_true.1 arrMem_ok e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.2

theorem arrMem_sem {e : MemCall} (he : e ∈ arrMem) :
    Name.str e.name "sem" ∉ natPrimsC ∧ Name.str e.name "sem" ∉ arrMem.map (·.name) := by
  have := List.all_eq_true.1 arrMem_ok e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.2, this.2⟩

variable {Ds : List (Decl .impure)} {root : Name} {Bs Cs : List Name} {K : Kd}

/-- **The further conditions of the route with arrays.** -/
structure ArrOK (Ds : List (Decl .impure)) (Bs : List Name) : Prop where
  /-- The names are distinct. -/
  nd : (Ds.map (·.name) ++ (Bs ++ arrMem.map (·.name))).Nodup
  /-- No function has the name of an array function with `sem` behind it. -/
  sem : ∀ d ∈ Ds, ∀ e ∈ arrMem, d.name ≠ .str e.name "sem"
  /-- No symbol is that of one of the two functions that copy a shared array. -/
  excl : ∀ f ∈ Ds.map (·.name) ++ (Bs ++ arrMem.map (·.name)), sy f ≠ "pg_arr_excl" ∧ sy f ≠ "pg_bytes_excl"
  /-- No constructor is `Array.mk`, no alternative has the tag 250. -/
  sq : ∀ d ∈ Ds, sqB true (bodyD d) = true

section
variable (h : ProgOK arrMem Ds root Bs K.rrd) (hp : K.projB = true)
include h hp

/-- The names of the functions that the emitter supplies, for the counted program. -/
theorem ProgOK.xnA_eq : xnA (cntX arrMem Ds root K).ss = (ssN arrMem Ds root K).map skName ++ arrMem.map (·.name) := by
  rw [h.ss_eq hp]; rfl

/-- The declarations and the functions that the emitter supplies have distinct names. -/
theorem ProgOK.namesO_nodup : ((cntX arrMem Ds root K).dr.map (·.name) ++ xnA (cntX arrMem Ds root K).ss).Nodup := by
  rw [h.xnA_eq hp, dr_names hp h]
  refine List.nodup_append.2 ⟨h.nd, List.nodup_append.2 ⟨h.ss_names, arrMem_nodup, fun a ha b hb e => ?_⟩, fun a ha b hb e => ?_⟩
  · obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    exact h.exRt (rtName_sk s) x hx e
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hb
      exact h.src_ne hd (rtName_sk s) e
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
      exact h.exD d hd x hx e

theorem ProgOK.progO_nodup : (((cntX arrMem Ds root K).dr ++ (xsA arrO (cntX arrMem Ds root K).ss).map Xd.decl).map
    (·.name)).Nodup := by
  have : ((xsA arrO (cntX arrMem Ds root K).ss).map Xd.decl).map (·.name) = xnA (cntX arrMem Ds root K).ss := by
    rw [List.map_map]
    exact xsA_names arrO
  rw [List.map_append, this]
  exact h.namesO_nodup hp

theorem ProgOK.progO_src {d : Decl .impure} (hd : d ∈ Ds) :
    (progO (cntX arrMem Ds root K).dr (cntX arrMem Ds root K).ss).decl? d.name = some (oD arrMem Ds root K d) :=
  progC_mem (h.progO_nodup hp) (d := oD arrMem Ds root K d)
    (List.mem_append_left _ (by rw [h.dr_eq hp]; exact List.mem_map.2 ⟨d, hd, rfl⟩))

theorem ProgOK.progO_x {x : Xd} (hx : x ∈ xsA arrO (cntX arrMem Ds root K).ss) :
    (progO (cntX arrMem Ds root K).dr (cntX arrMem Ds root K).ss).decl? x.name = some x.decl :=
  progC_mem (h.progO_nodup hp) (d := x.decl) (List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩))

theorem ProgOK.progO_none {f : Name} (hf : (pX arrMem Ds).decl? f = none) (hr : ¬ RtName f) :
    (progO (cntX arrMem Ds root K).dr (cntX arrMem Ds root K).ss).decl? f = none := by
  cases hd : (progO (cntX arrMem Ds root K).dr (cntX arrMem Ds root K).ss).decl? f with
  | none => rfl
  | some d' =>
    rcases progX_mem hd with ⟨h1, h2⟩ | ⟨x, hx, -, rfl⟩
    · rw [h.dr_eq hp] at h1
      obtain ⟨d, hdm, rfl⟩ := List.mem_map.1 h1
      have := pX_mem (Es := arrMem) h.nd hdm
      rw [show d.name = f from h2, hf] at this; cases this
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
        exact absurd (rtName_sk s) hr
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        exact absurd rfl ((pX_none_inv hf).2 e he)

omit h hp in
/-- The signature of a function that the emitter supplies. -/
theorem xd_sig {P : IProg} {x : Xd} (hd : P.decl? x.name = some x.decl) :
    SigT P x.name x.decl (List.replicate x.arity .obj) .obj := by
  refine ⟨hd, ⟨_, rfl⟩, ?_, rfl⟩
  have := mapM_objs (l := x.decl.params.toList) fun p hp => by
    simp only [Xd.decl, List.toList_toArray, List.mem_map] at hp
    obtain ⟨_, -, rfl⟩ := hp; rfl
  rw [this, Array.length_toList, Xd.decl_size]

/-- **The program of the check `rcFragA`** declares what the output calls. -/
theorem ProgOK.qO : QOK arrMem Ds root Bs K (progO (cntX arrMem Ds root K).dr (cntX arrMem Ds root K).ss) Bs where
  src _ hd := h.progO_src hp hd
  sk s hs := ⟨_, xd_sig (x := xSk s) (h.progO_x hp (List.mem_append_left _ (List.mem_map.2 ⟨s, by rw [h.ss_eq hp]; exact hs, rfl⟩)))⟩
  ex e he := ⟨_, xd_sig (x := xMem arrO e) (h.progO_x hp (List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩)))⟩
  none _ hf hr := h.progO_none hp hf hr
  bs _ _ _ h4 := h4

/-- The names of the functions that the emitter supplies are free. -/
theorem ProgOK.xOK_of {n : Name} (hn : n ∈ xnA (cntX arrMem Ds root K).ss)
    (h1 : ∀ d ∈ Ds, d.name ≠ .str n "sem") (h2 : ∀ s : Sk, skName s ≠ .str n "sem") (h3 : ∀ e ∈ arrMem, e.name ≠ .str n "sem")
    (h4 : Name.str n "sem" ∉ natPrimsC) : xOK (cntX arrMem Ds root K).dr (xnA (cntX arrMem Ds root K).ss) n = true := by
  have hnd := List.nodup_append.1 (h.namesO_nodup hp)
  unfold xOK
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨⟨fun d' hd' => ?_, fun n' hn' => ?_⟩, ?_⟩, h4⟩
  · refine ⟨hnd.2.2 _ (List.mem_map.2 ⟨d', hd', rfl⟩) _ hn, ?_⟩
    rw [h.dr_eq hp] at hd'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    exact h1 d hd
  · rcases List.mem_append.1 hn' with hn' | hn'
    · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hn'; exact h2 s
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hn'; exact h3 e he
  · have h5 := List.nodup_iff_count.1 hnd.2.1 n
    have h6 := List.count_pos_iff.2 hn
    rw [← List.countP_eq_length_filter]
    show List.count n _ = 1
    omega

omit h hp in
theorem skName_not_str (s : Sk) (n : Name) (t : String) : skName s ≠ .str n t := by
  cases s with
  | reset n M => by_cases hM : M = 0 <;> simp [skName, hM, RCB.resetName, RCB.resetMName]
  | reuse t n | reuseD t n => simp [skName, RCB.reuseName]

/-- **The ownership check of a declaration** in the counted program with arrays. -/
theorem ProgOK.declA (ha : ArrOK Ds Bs) (hj : JmpOK Ds) (hC : ∀ g ∈ cloN Ds, g ∈ Cs) {d : Decl .impure} (hd : d ∈ Ds) :
    Free.Reu.ArrS.declA (cntX arrMem Ds root K).dr (cntX arrMem Ds root K).ss (cntX arrMem Ds root K).F (cntX arrMem Ds root K).Yv
      Cs Bs (oD arrMem Ds root K d) = true := by
  have hD := h.decl d hd
  have hout := h.declG hp (h.qO hp) hd (Cs' := Cs) fun f hf => by
    obtain ⟨d', -, h1, -, h2⟩ := h.papSrc hd f (hD.outPap h.env (h.rtIn hd) (h.s1_src hd) (h.rets hd) f hf)
    exact hC f h2
  have hsq : sqB true (oB arrMem Ds root K d) = true := sqB_fw (h.follows hj hd) (ha.sq d hd)
  unfold sqB at hsq
  rw [Bool.not_true, Bool.false_or] at hsq
  have htys := mapM_objs hD.par
  unfold Free.Reu.ArrS.declA
  have e1 : (oD arrMem Ds root K d).value = .code (oB arrMem Ds root K d) := rfl
  have e2 : (oD arrMem Ds root K d).params = d.params := rfl
  have e3 : declParams (oD arrMem Ds root K d) = declParams d := rfl
  have e4 : (oD arrMem Ds root K d).name = d.name := rfl
  have e5 : (oD arrMem Ds root K d).type = d.type := rfl
  rw [e1, e2, htys, e3, e4, e5]
  dsimp only
  rw [hsq]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true, and_true]
  exact hout

theorem ProgOK.arA_src {d : Decl .impure} (hd : d ∈ Ds) :
    arA (cntX arrMem Ds root K).dr (cntX arrMem Ds root K).ss d.name = d.params.size := by
  simp only [arA, IProg.arity?, h.progO_src hp hd]
  rfl

/-- A function in a closure of the source owns its parameters. -/
theorem ProgOK.F_cloS {d' : Decl .impure} (hd' : d' ∈ Ds) (hg : d'.name ∈ cloN Ds) :
    (cntX arrMem Ds root K).F d'.name = List.replicate d'.params.size true ∧ 0 < d'.params.size := by
  obtain ⟨d, hd, h1⟩ := List.mem_flatMap.1 hg
  have h2 := (rr_rrCode (rrd := K.rrd) (RC.declCtx (pS arrMem Ds) d).isObj (fun _ => []) (bodyD d)).paps _ h1
  refine ⟨h.F_clo hp hd hd' h2, ?_⟩
  obtain ⟨d2, h3, h4, h5, -⟩ := h.papSrc hd _ h2
  have h6 := pX_mem (Es := arrMem) h.nd h3
  rw [h4, pX_mem (Es := arrMem) h.nd hd'] at h6
  cases h6; exact h5

/-! ## The symbols -/

omit h hp in
theorem fixed_ok : (["pg_apply_1", "pg_arr_excl", "pg_bytes_excl"].all fun s => decide (s ∉ rcNames) && decide (s ∉ rtNames) &&
    !rtSym s && !"._clo".toList.isSuffixOf s.toList) = true ∧ ["pg_apply_1", "pg_arr_excl", "pg_bytes_excl"].Nodup := by
  decide +kernel

/-- **The symbols of the counted program with arrays** are distinct, and none is one of the runtime. -/
theorem ProgOK.symbolsA (hy : SymOK Ds (Bs ++ arrMem.map (·.name))) (ha : ArrOK Ds Bs) (hC : ∀ g ∈ Cs, g ∈ cloN Ds)
    (hCn : Cs.Nodup) : (namesA (cntX arrMem Ds root K).dr (cntX arrMem Ds root K).ss Cs Bs).Nodup ∧
    ∀ s ∈ namesA (cntX arrMem Ds root K).dr (cntX arrMem Ds root K).ss Cs Bs,
      (s ∉ rcNames ∧ s ∉ rtNames) ∧ s ≠ "pg_free_big" := by
  let M := (Ds.map (·.name) ++ (Bs ++ arrMem.map (·.name))).map sy
  let C := Cs.map fun g => sy g ++ "._clo"
  let S := (ssN arrMem Ds root K).map fun s => sy (skName s)
  have hperm : (namesA (cntX arrMem Ds root K).dr (cntX arrMem Ds root K).ss Cs Bs).Perm
      (["pg_apply_1", "pg_arr_excl", "pg_bytes_excl"] ++ (M ++ (C ++ S))) := by
    have e1 : (cntX arrMem Ds root K).dr.map (fun d => mangle (nameStr d.name)) = (Ds.map (·.name)).map sy := by
      rw [h.dr_eq hp, List.map_map, List.map_map]; rfl
    have e2 : arrMem.map (fun e => mangle (nameStr e.name)) = (arrMem.map (·.name)).map sy := by
      rw [List.map_map]; rfl
    unfold namesA
    rw [e1, e2, h.ss_eq hp]
    refine List.Perm.append_left ["pg_apply_1", "pg_arr_excl", "pg_bytes_excl"] (List.perm_iff_count.2 fun a => ?_)
    show List.count a ((Ds.map (·.name)).map sy ++ (C ++ (Bs.map sy ++ (S ++ (arrMem.map (·.name)).map sy)))) = _
    simp only [M, List.map_append, List.count_append]
    omega
  have rM : ∀ f ∈ Ds.map (·.name) ++ (Bs ++ arrMem.map (·.name)), rtSym (sy f) = false := fun f hf => by
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hf; exact h.rt d hd
    · rcases List.mem_append.1 hf with hf | hf
      · exact prim_rt (h.prim f hf)
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hf; exact h.ex.rt e he
  have rC : ∀ g ∈ Cs, rtSym (sy g ++ "._clo") = false := fun g hg => by
    cases hr : rtSym (sy g ++ "._clo") with
    | false => rfl
    | true =>
      have := rtSym_clo hr
      rw [rM g (List.mem_append_left _ (h.clo g (hC g hg)))] at this; cases this
  have rS : ∀ s : Sk, rtSym (sy (skName s)) = true := fun s => rtSym_rt (rtName_sk s)
  have ne_of : ∀ {a b : String}, rtSym a = false → rtSym b = true → a ≠ b := fun h1 h2 e => by
    rw [e, h2] at h1; cases h1
  have hfx := List.all_eq_true.1 fixed_ok.1
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hfx
  have hM : ∀ s ∈ M, s ∉ ["pg_apply_1", "pg_arr_excl", "pg_bytes_excl"] := fun s hs hm => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs
    have h1 := hy.fix f hf
    obtain ⟨h2, h3⟩ := ha.excl f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm
    · exact h1 (by rw [hm]; exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
    · exact h2 hm
    · exact h3 hm
  refine ⟨hperm.nodup_iff.2 ?_, fun s hs => ?_⟩
  · refine List.nodup_append.2 ⟨fixed_ok.2, List.nodup_append.2 ⟨nodup_map_on ha.nd fun a h1 b h2 => hy.inj a h1 b h2,
      List.nodup_append.2 ⟨nodup_map_on hCn fun a h1 b h2 e => ?_, nodup_map_on (h.sks_nodup.filter _) fun a h1 b h2 e =>
        sk_inj (sks_ok a (mem_ssN.1 h1).1) (sks_ok b (mem_ssN.1 h2).1) e, fun a h1 b h2 => ?_⟩, fun a h1 b h2 => ?_⟩,
      fun a h1 b h2 e => ?_⟩
    · refine hy.inj a (List.mem_append_left _ (h.clo a (hC a h1))) b (List.mem_append_left _ (h.clo b (hC b h2))) ?_
      have := congrArg String.toList e
      rw [String.toList_append, String.toList_append] at this
      exact String.toList_inj.1 (List.append_cancel_right this)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h1
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 h2
      exact ne_of (rC g hg) (rS s)
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h1
      rcases List.mem_append.1 h2 with h2 | h2
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h2
        exact fun e => hy.clo g (hC g hg) f hf e.symm
      · obtain ⟨s, -, rfl⟩ := List.mem_map.1 h2
        exact ne_of (rM f hf) (rS s)
    · subst e
      rcases List.mem_append.1 h2 with h2 | h2
      · exact hM a h2 h1
      · rcases List.mem_append.1 h2 with h2 | h2
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h2
          have h3 := (hfx _ h1).2
          rw [String.toList_append, Bool.eq_false_iff] at h3
          exact h3 (List.isSuffixOf_iff_suffix.2 (List.suffix_append _ _))
        · obtain ⟨s, -, rfl⟩ := List.mem_map.1 h2
          have h3 := (hfx _ h1).1.2
          rw [rS s] at h3; cases h3
  · have key : s ∉ fixSyms → (s ∉ rcNames ∧ s ∉ rtNames) ∧ s ≠ "pg_free_big" := fun h1 =>
      ⟨⟨fun h2 => h1 (List.mem_append_left _ h2), fun h2 => h1 (List.mem_append_right _ (List.mem_append_left _ h2))⟩,
        fun h2 => h1 (h2 ▸ List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
    rcases List.mem_append.1 (hperm.mem_iff.1 hs) with hs | hs
    · refine ⟨(hfx s hs).1.1, fun h2 => ?_⟩
      rw [h2] at hs; revert hs; decide
    · rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs; exact key (hy.fix f hf)
      · rcases List.mem_append.1 hs with hs | hs
        · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hs; exact key (clo_fix _)
        · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hs; exact key (rtSym_fix (rS s))

/-! ## The names of the opaque arrays -/

omit h hp in
theorem opq_ok : [arrN, bytN].all (fun g => decide (String.ofList (mangleL (nameL g)) ∈ rcNames) && decide (g ∉ natPrimsC) &&
    decide (g ∉ arrMem.map (·.name))) = true := by decide +kernel

/-- The name of an opaque array is not one of the program. -/
theorem ProgOK.opq_none (hy : SymOK Ds (Bs ++ arrMem.map (·.name))) {g : Name} (hg : g ∈ [arrN, bytN]) :
    ((progO (cntX arrMem Ds root K).dr (cntX arrMem Ds root K).ss).arity? g).isNone = true := by
  have h0 := List.all_eq_true.1 opq_ok g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
  obtain ⟨⟨h1, h2⟩, h3⟩ := h0
  have h1 : sy g ∈ rcNames := by
    rw [← sy_toList, String.ofList_toList] at h1; exact h1
  have hf : sy g ∈ fixSyms := List.mem_append_left _ h1
  have hr : ¬ RtName g := fun hr => rtSym_fix (rtSym_rt hr) hf
  have hn : (pX arrMem Ds).decl? g = none := by
    refine pX_none ?_ fun e he h4 => h3 (List.mem_map.2 ⟨e, he, h4.symm⟩)
    cases hd : (progC Ds).decl? g with
    | none => rfl
    | some d =>
      obtain ⟨h4, h5⟩ := progC_some hd
      exact absurd hf (hy.fix g (List.mem_append_left _ (List.mem_map.2 ⟨d, h4, h5⟩)))
  unfold IProg.arity?
  rw [h.progO_none hp hn hr]
  have hpr : (progO (cntX arrMem Ds root K).dr (cntX arrMem Ds root K).ss).prim? g = none := by
    unfold progO progX
    dsimp only
    rw [if_neg h2, Option.map_eq_none_iff, List.find?_eq_none]
    intro x _ h4
    have h5 : Name.str x.name "sem" = g := beq_iff_eq.1 h4
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> exact absurd (Name.str.inj h5).2 (by decide)
  rw [hpr]; rfl

/-! ## The check -/

/-- **`rcFragA` accepts the output of the passes** on every program of the class. -/
theorem ProgOK.fragA (hy : SymOK Ds (Bs ++ arrMem.map (·.name))) (ha : ArrOK Ds Bs) (hj : JmpOK Ds)
    (hC : ∀ g, g ∈ Cs ↔ g ∈ cloN Ds) (hCn : Cs.Nodup) (har : ∀ d ∈ Ds, d.name ∈ cloN Ds → d.params.size < 8190) :
    rcFragA (cntX arrMem Ds root K).dr (cntX arrMem Ds root K).ss (cntX arrMem Ds root K).F (cntX arrMem Ds root K).Yv Cs Bs =
      true := by
  obtain ⟨s1, s2⟩ := h.symbolsA hp hy ha (fun g hg => (hC g).1 hg) hCn
  unfold rcFragA
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨fun d' hd' => ?_, fun s hs => ?_⟩, fun e he => ?_⟩, ?_⟩, fun g hg => ?_⟩, h.prim⟩, nodupS_complete s1⟩,
    fun s hs => (s2 s hs).1⟩
  · rw [h.dr_eq hp] at hd'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    rw [show (oD arrMem Ds root K d).name = d.name from rfl, h.progO_src hp hd]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨rfl, h.declA hp ha hj (fun g hg => (hC g).2 hg) hd⟩
  · have hs' : s ∈ ssN arrMem Ds root K := by rw [← h.ss_eq hp]; exact hs
    refine ⟨⟨h.xOK_of hp (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩)) (fun d hd e => ?_)
      (fun s' => skName_not_str _ _ _) (fun e he e1 => ?_) fun hm => ?_, h.skOK hp hs'⟩, by rw [h.ss_eq hp]; exact h.find_sk hs'⟩
    · have := h.rt d hd
      rw [e] at this
      exact absurd (rtSym_sem s) (by rw [show semName s = .str (skName s) "sem" from rfl, this]; exact Bool.false_ne_true)
    · have := h.ex.rt e he
      rw [e1] at this
      exact absurd (rtSym_sem s) (by rw [show semName s = .str (skName s) "sem" from rfl, this]; exact Bool.false_ne_true)
    · have := prim_rt hm
      exact absurd (rtSym_sem s) (by rw [show semName s = .str (skName s) "sem" from rfl, this]; exact Bool.false_ne_true)
  · refine ⟨⟨h.xOK_of hp (List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩)) (fun d hd => ha.sem d hd e he)
      (fun s' => skName_not_str _ _ _) (fun e' he' e1 => (arrMem_sem he).2 (List.mem_map.2 ⟨e', he', e1⟩)) (arrMem_sem he).1,
      h.F_ex hp he⟩, spR_not fun hr => h.exRt hr e he rfl⟩
  · exact ⟨h.opq_none hp hy List.mem_cons_self, h.opq_none hp hy (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · have hg := (hC g).1 hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (h.clo g hg)
    obtain ⟨h1, h2⟩ := h.F_cloS hp hd hg
    rw [h.arA_src hp hd, dr_names hp h]
    exact ⟨⟨⟨List.mem_map.2 ⟨d, hd, rfl⟩, h2⟩, har d hd hg⟩, h1⟩

end

end PureVeir.Proof.RcMain.Gate
