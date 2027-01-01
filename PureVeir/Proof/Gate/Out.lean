module

public import PureVeir.Proof.Gate.Env
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The program that the emitter gets

`passR (pS Es Ds) root K` for a program of the class (`ProgOK`):

* `ProgOK.p4_src`: a declaration of the source has the body `outB`;
* `ProgOK.p4_sk`: a function of reset and reuse is declared, with the parameters of its shape and code without calls;
* `ProgOK.p4_none`: other names are not declared;
* `ProgOK.outCalled`: the calls of the output are calls of the source and functions of reset and reuse;
* `ProgOK.mask_ne`: no mask is zero.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Reu (Sk skName skArity semName)
open PureVeir.Proof.RcRlink (Kd shSk shNm skL passR)

variable {Es : List MemCall} {Ds : List (Decl .impure)} {root : Name} {Bs : List Name} {K : Kd}

/-- The kind has masked resets. -/
def mkK (K : Kd) : Bool := K.mask && !K.rrd

/-- The body that the emitter gets. -/
abbrev oB (Es : List MemCall) (Ds : List (Decl .impure)) (root : Name) (K : Kd) (d : Decl .impure) : Code .impure :=
  outB (mkK K) (pS Es Ds) (s1 Es Ds root K.rrd) K.rrd (sg Es Ds root K.rrd) d (bodyD d)

/-- The declaration that the emitter gets. -/
def oD (Es : List MemCall) (Ds : List (Decl .impure)) (root : Name) (K : Kd) (d : Decl .impure) : Decl .impure :=
  { d with value := .code (oB Es Ds root K d) }

/-! ## The passes, one after the other -/

/-- The program after the counting pass. -/
abbrev p2 (Es : List MemCall) (Ds : List (Decl .impure)) (root : Name) (K : Kd) : IProg :=
  RCB.rcProgB (p1 Es Ds root K.rrd) (sg Es Ds root K.rrd) true true

/-- The names that the pass of the masked resets treats. -/
abbrev fsR (Es : List MemCall) (Ds : List (Decl .impure)) (root : Name) (K : Kd) : List Name :=
  RCB.reach (p1 Es Ds root K.rrd) (rts Es Ds root K.rrd)

/-- The program after the masked resets, and the masks. -/
def r3 (Es : List MemCall) (Ds : List (Decl .impure)) (root : Name) (K : Kd) : IProg × List (Nat × Nat) :=
  if mkK K then RCB.rmProg (p2 Es Ds root K) (fsR Es Ds root K) else (p2 Es Ds root K, [])

/-- The program that the emitter gets. -/
abbrev p4 (Es : List MemCall) (Ds : List (Decl .impure)) (root : Name) (K : Kd) : IProg :=
  RCB.tailProg (r3 Es Ds root K).1

theorem passR_eq (hp : K.projB = true) :
    passR (progC Ds) root K = (p4 [] Ds root K, shs [] Ds root K.rrd, (r3 [] Ds root K).2) := by
  unfold p4 r3 mkK p2 fsR sg
  rw [inferX_nil]
  unfold p1 rts shs passR
  rw [hp, pX_nil]

theorem rcDeclB_code {P : IProg} {S : RCB.Sig} {d1 : Decl .impure} {b1 : Code .impure} (h : d1.value = .code b1) :
    RCB.rcDeclB P S d1 true true = { d1 with value := .code (rcB P S d1 b1) } := by
  unfold RCB.rcDeclB; rw [h]; rfl

/-- A declaration after the masked resets, if the pass reaches it. -/
def rmD (mk : Bool) (d : Decl .impure) : Decl .impure :=
  if mk then (match d.value with
    | .code b => { d with value := .code (RCB.rmCode [] b) }
    | .extern _ => d) else d

theorem r3_some {f : Name} {d : Decl .impure} (hf : f ∈ fsR Es Ds root K) (hd : (p2 Es Ds root K).decl? f = some d) :
    (r3 Es Ds root K).1.decl? f = some (rmD (mkK K) d) := by
  unfold r3 rmD
  cases mkK K with
  | false => exact hd
  | true =>
    simp only [ite_true]
    unfold RCB.rmProg
    dsimp only
    rw [hd]
    simp only [Option.map_some, List.contains_iff_mem.2 hf, ite_true]
    rfl

theorem r3_none {f : Name} (hd : (p2 Es Ds root K).decl? f = none) :
    (r3 Es Ds root K).1.decl? f = ((r3 Es Ds root K).2.map fun q => RCB.rrDecl (RCB.resetMName q.1 q.2) 1).find? (·.name == f) := by
  unfold r3
  cases mkK K with
  | false => exact hd
  | true =>
    simp only [ite_true]
    unfold RCB.rmProg
    dsimp only
    rw [hd]
    rfl

theorem p2_decl (f : Name) : (p2 Es Ds root K).decl? f =
    ((p1 Es Ds root K.rrd).decl? f).map (RCB.rcDeclB (p1 Es Ds root K.rrd) (sg Es Ds root K.rrd) · true true) := rfl

theorem p4_decl (f : Name) : (p4 Es Ds root K).decl? f = ((r3 Es Ds root K).1.decl? f).map RCB.markTailD := rfl

/-- The declaration before `markTail`. -/
theorem ProgOK.r3_src (h : ProgOK Es Ds root Bs K.rrd) {d : Decl .impure} (hd : d ∈ Ds) :
    (r3 Es Ds root K).1.decl? d.name = some { d with value := .code (
      let c := rcB (s1 Es Ds root K.rrd) (sg Es Ds root K.rrd) (rrDc (pS Es Ds) K.rrd d (bodyD d)) (rrB (pS Es Ds) K.rrd d (bodyD d))
      if mkK K then RCB.rmCode [] c else c) } := by
  rw [r3_some (h.reach1.1 d hd) (by rw [p2_decl, h.p1_src hd, Option.map_some, rcDeclB_code rfl, ← rcB_st])]
  unfold rmD
  cases mkK K <;> rfl

/-- **A declaration of the source in the output.** -/
theorem ProgOK.p4_src (h : ProgOK Es Ds root Bs K.rrd) {d : Decl .impure} (hd : d ∈ Ds) :
    (p4 Es Ds root K).decl? d.name = some (oD Es Ds root K d) := by
  rw [p4_decl, h.r3_src hd]; rfl

/-! ## The masks -/

theorem callees_markTail (self : Name) : ∀ c : Code .impure, RCB.callees (RCB.markTail self c) = RCB.callees c := by
  refine code_ind (fun d k ih => ?_) (fun d k ih1 ih2 => ?_) (fun cs ih => ?_) (fun x i y k h ih => ?_)
    (fun x i off y ty k h ih => ?_) (fun x n cc pp k h ih => ?_) (fun x n cc pp o k h ih => ?_) fun c h => ?_
  · rw [RCB.markTail.eq_def]
    dsimp only
    split
    · split
      · unfold RC.mkInc; rw [callees_let, callees_let, RCB.callees]
      · rw [callees_let, callees_let, ih]
    · rw [if_neg (by simp), callees_let, callees_let, ih]
  · rw [RCB.markTail, RCB.callees, RCB.callees, RCPass.funWith_value, ih1, ih2]
  · rw [RCB.markTail, mapAlts_attach fun a => RCB.markTail self a.getCode, callees_cases, callees_cases, toList_mapAlts,
      List.flatMap_def, List.flatMap_def]
    congr 1
    exact List.map_congr_left ih
  · rw [RCB.markTail, RCB.callees, RCB.callees, ih]
  · rw [RCB.markTail, RCB.callees, RCB.callees, ih]
  · rw [RCB.markTail] <;> simp
  · rw [RCB.markTail] <;> simp
  · have := (rm_markTail (Y := []) self c).length
    rw [h.callees] at this ⊢
    exact List.eq_nil_of_length_eq_zero (by simpa using this)

/-- The code after the masked resets. -/
abbrev mB (Es : List MemCall) (Ds : List (Decl .impure)) (root : Name) (K : Kd) (d : Decl .impure) : Code .impure :=
  RCB.rmCode [] (rcB (s1 Es Ds root K.rrd) (sg Es Ds root K.rrd) (rrDc (pS Es Ds) K.rrd d (bodyD d))
    (rrB (pS Es Ds) K.rrd d (bodyD d)))

theorem ProgOK.rm (h : ProgOK Es Ds root Bs K.rrd) {d : Decl .impure} (hd : d ∈ Ds) :
    Rm (yvD (pS Es Ds) K.rrd (sg Es Ds root K.rrd) d (bodyD d))
      (rcB (s1 Es Ds root K.rrd) (sg Es Ds root K.rrd) (rrDc (pS Es Ds) K.rrd d (bodyD d)) (rrB (pS Es Ds) K.rrd d (bodyD d)))
      (mB Es Ds root K d) :=
  rm_rmCode _ [] (ownB_decl h.env (h.decl d hd) (h.rtIn hd) (h.s1_src hd) (h.rets hd)).1

/-- The masked resets of a declaration have a mask that is not zero. -/
theorem ProgOK.rmNe (h : ProgOK Es Ds root Bs K.rrd) {d : Decl .impure} (hd : d ∈ Ds) {n M : Nat}
    (hm : RCB.resetMName n M ∈ RCB.callees (mB Es Ds root K d)) : M ≠ 0 := by
  rcases (h.rm hd).callees _ hm with h1 | ⟨n', M', h0, h1, -⟩
  · rw [callees_congr (rcB_erase _ _ _ _)] at h1
    rcases h.called hd _ h1 with ⟨-, h2⟩ | ⟨⟨n', _ | t⟩, -, h2, -⟩
    · exact absurd (.inr (.inr (.inl ⟨n, M, rfl⟩))) h2
    · simp [shNm, RCB.resetName, RCB.resetMName] at h2
    · simp [shNm, RCB.reuseName, RCB.resetMName] at h2
  · simp only [RCB.resetMName, Name.num.injEq] at h1
    rw [h1.2]; exact h0

theorem ProgOK.reach_cases (h : ProgOK Es Ds root Bs K.rrd) {f : Name} (hf : f ∈ fsR Es Ds root K) :
    (∃ d ∈ Ds, d.name = f) ∨ ∃ q ∈ shs Es Ds root K.rrd, shNm q = f := h.p1_body (reach_body f hf)

/-- The declaration of a shape after the counting pass has no calls. -/
theorem ProgOK.p2_rt (h : ProgOK Es Ds root Bs K.rrd) {q : Nat × Option Nat} (hq : q ∈ shs Es Ds root K.rrd) :
    ∃ b, (p2 Es Ds root K).decl? (shNm q) = some { shD K.rrd q with value := .code b } ∧ Lin b := by
  obtain ⟨b, h1, h2⟩ := shD_lin (rrd := K.rrd) q
  refine ⟨rcB (s1 Es Ds root K.rrd) (sg Es Ds root K.rrd) (shD K.rrd q) b, ?_, ?_⟩
  · rw [p2_decl, h.p1_rt hq, Option.map_some, rcDeclB_code h1, ← rcB_st]
  · refine Lin.of_erase _ ?_
    rw [rcB_erase]
    cases h2 with
    | ret x => rw [RCPass.eraseRC_return]; exact .ret _
    | «let» d k h3 h4 =>
      have : ∀ {c : Code .impure}, Lin c → Lin (RC.eraseRC c) := by
        intro c hc
        induction hc with
        | ret => rw [RCPass.eraseRC_return]; exact .ret _
        | «let» d k h _ ih => rw [RCPass.eraseRC_let]; exact .let _ _ h ih
        | inc _ _ _ _ _ _ _ ih => rw [RCPass.eraseRC_inc]; exact ih
        | dec _ _ _ _ _ _ _ _ ih => rw [RCPass.eraseRC_dec]; exact ih
      exact this (.let d k h3 h4)
    | inc _ _ _ _ _ _ h4 =>
      obtain ⟨n, _ | t⟩ := q
      · cases h1
      · cases hr : K.rrd.d <;> rw [hr] at h1 <;> cases h1
    | dec _ _ _ _ _ _ _ h4 =>
      obtain ⟨n, _ | t⟩ := q
      · cases h1
      · cases hr : K.rrd.d <;> rw [hr] at h1 <;> cases h1

theorem Lin.rmCode_nil {c : Code .impure} (h : Lin c) : RCB.rmCode [] c = c := h.rmCode []

theorem ProgOK.r3_rt (h : ProgOK Es Ds root Bs K.rrd) {q : Nat × Option Nat} (hq : q ∈ shs Es Ds root K.rrd) :
    ∃ b, (r3 Es Ds root K).1.decl? (shNm q) = some { shD K.rrd q with value := .code b } ∧ Lin b := by
  obtain ⟨b, h1, h2⟩ := h.p2_rt hq
  refine ⟨b, ?_, h2⟩
  rw [r3_some (h.reach1.2 q hq) h1]
  unfold rmD
  dsimp only
  rw [h2.rmCode_nil]
  split <;> rfl

/-- The program with masked resets, without their declarations. -/
def trRm (Es : List MemCall) (Ds : List (Decl .impure)) (root : Name) (K : Kd) : IProg :=
  { p2 Es Ds root K with decl? := fun f => ((p2 Es Ds root K).decl? f).map fun d =>
      if (fsR Es Ds root K).contains f then
        (match d.value with
          | .code b => { d with value := .code (RCB.rmCode [] b) }
          | .extern _ => d)
      else d }

/-- The masks are those of the masked resets that the declarations call. -/
theorem ProgOK.mem_masks (h : ProgOK Es Ds root Bs K.rrd) (n M : Nat) : (n, M) ∈ (r3 Es Ds root K).2 ↔
    mkK K = true ∧ ∃ d ∈ Ds, RCB.resetMName n M ∈ RCB.callees (mB Es Ds root K d) := by
  have hr3 := fun d hd => h.r3_src (K := K) (d := d) hd
  have hrt := fun q hq => h.r3_rt (K := K) (q := q) hq
  unfold r3 at hr3 hrt ⊢
  cases hmk : mkK K with
  | false => simp
  | true =>
    simp only [hmk, ite_true, true_and] at hr3 hrt ⊢
    have e : (RCB.rmProg (p2 Es Ds root K) (fsR Es Ds root K)).2 = ((fsR Es Ds root K).flatMap fun f =>
        match RCB.bodyOf (trRm Es Ds root K) f with
        | some (_, b) => RCB.rmShapes b
        | none => []).eraseDups := rfl
    have hbd : ∀ d ∈ Ds, RCB.bodyOf (trRm Es Ds root K) d.name =
        some ({ d with value := .code (mB Es Ds root K d) }, mB Es Ds root K d) := by
      intro d hd
      unfold RCB.bodyOf trRm
      dsimp only
      rw [p2_decl, h.p1_src hd, Option.map_some, rcDeclB_code rfl, ← rcB_st]
      simp only [Option.map_some, List.contains_iff_mem.2 (h.reach1.1 d hd), ite_true]
      rfl
    have hbq : ∀ q ∈ shs Es Ds root K.rrd, ∃ d' b, RCB.bodyOf (trRm Es Ds root K) (shNm q) = some (d', b) ∧ Lin b := by
      intro q hq
      obtain ⟨b, h1, h2⟩ := h.p2_rt hq
      refine ⟨{ shD K.rrd q with value := .code b }, b, ?_, h2⟩
      unfold RCB.bodyOf trRm
      dsimp only
      rw [h1]
      simp only [Option.map_some, List.contains_iff_mem.2 (h.reach1.2 q hq), ite_true, h2.rmCode_nil]
    rw [e, List.mem_eraseDups, List.mem_flatMap]
    constructor
    · rintro ⟨f, hf, hm⟩
      rcases h.reach_cases hf with ⟨d, hd, rfl⟩ | ⟨q, hq, rfl⟩
      · rw [hbd d hd] at hm
        exact ⟨d, hd, (mem_rmShapes n M _).2 hm⟩
      · obtain ⟨d', b, h1, h2⟩ := hbq q hq
        rw [h1] at hm
        have := (mem_rmShapes n M _).2 hm
        rw [h2.callees] at this; cases this
    · rintro ⟨d, hd, hm⟩
      refine ⟨d.name, h.reach1.1 d hd, ?_⟩
      rw [hbd d hd]
      refine ((mem_rmShapes n M _).1 hm).resolve_left fun hpp => ?_
      have h1 := (h.rm hd).papNames _ hpp
      rw [papNames_congr (rcB_erase _ _ _ _)] at h1
      obtain ⟨d', h2, h3, -⟩ := h.papSrc hd _ h1
      exact h.src_ne h2 (.inr (.inr (.inl ⟨n, M, rfl⟩))) h3

/-- **No mask is zero.** -/
theorem ProgOK.mask_ne (h : ProgOK Es Ds root Bs K.rrd) : ∀ q ∈ (r3 Es Ds root K).2, q.2 ≠ 0 := by
  rintro ⟨n, M⟩ hq
  obtain ⟨-, d, hd, hm⟩ := (h.mem_masks n M).1 hq
  exact h.rmNe hd hm

/-! ## The functions of reset and reuse -/

/-- The functions of reset and reuse of the program. -/
abbrev sks (Es : List MemCall) (Ds : List (Decl .impure)) (root : Name) (K : Kd) : List Sk :=
  skL K.rrd (shs Es Ds root K.rrd) (r3 Es Ds root K).2

theorem mem_sks {s : Sk} : s ∈ sks Es Ds root K ↔ (∃ q ∈ shs Es Ds root K.rrd, s = shSk K.rrd q) ∨
    ∃ q ∈ (r3 Es Ds root K).2, s = .reset q.1 q.2 := by
  simp only [skL, List.mem_append, List.mem_map, eq_comm]

theorem sks_ok : ∀ s ∈ sks Es Ds root K, okK K.rrd s := by
  intro s hs
  rcases mem_sks.1 hs with ⟨⟨n, _ | t⟩, -, rfl⟩ | ⟨q, -, rfl⟩
  · trivial
  · unfold shSk; cases K.rrd.d <;> rfl
  · trivial

theorem skName_mask {q : Nat × Nat} (h : q.2 ≠ 0) : skName (.reset q.1 q.2) = RCB.resetMName q.1 q.2 := by
  simp [skName, h]

/-- The parameters and the type of a declaration are those of the function `s`. -/
structure SigSk (d : Decl .impure) (s : Sk) : Prop where
  name : d.name = skName s
  size : d.params.size = skArity s
  par : ∀ p ∈ d.params.toList, rtyOf p.type = .ok .obj
  res : rtyOf d.type = .ok .obj

theorem sigSk_sh (q : Nat × Option Nat) (v : DeclValue .impure) :
    SigSk { shD K.rrd q with value := v } (shSk K.rrd q) := by
  refine ⟨(shD_name q).trans (shSk_name q).symm, ?_, shD_par q, ?_⟩
  · obtain ⟨n, _ | t⟩ := q
    · simp [shD, shSk, RCB.rrDecl, skArity]
    · cases hr : K.rrd.d <;> simp [shD, shSk, RCB.rrDecl, RCB.ctorDeclRR, skArity]
  · obtain ⟨n, _ | t⟩ := q
    · rfl
    · cases hr : K.rrd.d <;> rfl

theorem sigSk_rm {q : Nat × Nat} (h : q.2 ≠ 0) (v : DeclValue .impure) :
    SigSk { RCB.rrDecl (RCB.resetMName q.1 q.2) 1 with value := v } (.reset q.1 q.2) := by
  refine ⟨(skName_mask h).symm, by simp [RCB.rrDecl, skArity], fun p hp => ?_, rfl⟩
  simp only [RCB.rrDecl, Array.toList_map, List.mem_map] at hp
  obtain ⟨_, -, rfl⟩ := hp; rfl

theorem markTailD_code {d : Decl .impure} {b : Code .impure} (h : d.value = .code b) :
    RCB.markTailD d = { d with value := .code (RCB.markTail d.name b) } := by
  unfold RCB.markTailD; rw [h]

/-- **A function of reset or reuse is declared**, with its signature and code without calls. -/
theorem ProgOK.p4_sk (h : ProgOK Es Ds root Bs K.rrd) {s : Sk} (hs : s ∈ sks Es Ds root K) :
    ∃ d b, (p4 Es Ds root K).decl? (skName s) = some d ∧ SigSk d s ∧ d.value = .code b ∧ Lin b ∧
      PureVeir.Compiler.hasSelfTail d.name b = false := by
  rcases mem_sks.1 hs with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · obtain ⟨b, h1, h2⟩ := h.r3_rt hq
    refine ⟨_, _, ?_, sigSk_sh q (.code (RCB.markTail (shD K.rrd q).name b)), rfl, h2.markTail _, hasSelfTail_markTail _ _⟩
    rw [shSk_name, p4_decl, h1, Option.map_some, markTailD_code rfl]
  · have hne := h.mask_ne q hq
    refine ⟨_, _, ?_, sigSk_rm hne (.code (RCB.markTail (RCB.resetMName q.1 q.2)
      (.return ⟨.num (RCB.resetMName q.1 q.2 ++ `p) 0⟩))), rfl, (Lin.ret _).markTail _, hasSelfTail_markTail _ _⟩
    · have hn : (p2 Es Ds root K).decl? (RCB.resetMName q.1 q.2) = none := by
        rw [p2_decl, stP_none.1 (h.env.noM _ _)]; rfl
      rw [skName_mask hne, p4_decl, r3_none hn]
      have : ((r3 Es Ds root K).2.map fun q => RCB.rrDecl (RCB.resetMName q.1 q.2) 1).find?
          (·.name == RCB.resetMName q.1 q.2) = some (RCB.rrDecl (RCB.resetMName q.1 q.2) 1) := by
        cases hf : ((r3 Es Ds root K).2.map fun q => RCB.rrDecl (RCB.resetMName q.1 q.2) 1).find?
            (·.name == RCB.resetMName q.1 q.2) with
        | none =>
          have := List.find?_eq_none.1 hf _ (List.mem_map.2 ⟨q, hq, rfl⟩)
          simp [RCB.rrDecl] at this
        | some d =>
          obtain ⟨q', -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hf)
          have := List.find?_some hf
          simp only [RCB.rrDecl, beq_iff_eq] at this
          rw [this]
      rw [this, Option.map_some, markTailD_code rfl]
      rfl

/-- **Other names are not declared** in the output. -/
theorem ProgOK.p4_none (h : ProgOK Es Ds root Bs K.rrd) {f : Name}
    (hf : (pX Es Ds).decl? f = none) (hr : ¬ RtName f) : (p4 Es Ds root K).decl? f = none := by
  have h1 : (p2 Es Ds root K).decl? f = none := by 
    rw [p2_decl, stP_none.1 (h.env.none f (stP_none.2 hf) hr)]; rfl
  rw [p4_decl, r3_none h1]
  cases hd : ((r3 Es Ds root K).2.map fun q => RCB.rrDecl (RCB.resetMName q.1 q.2) 1).find? (·.name == f) with
  | none => rfl
  | some d =>
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hd)
    have := List.find?_some hd
    simp only [RCB.rrDecl, beq_iff_eq] at this
    exact absurd (.inr (.inr (.inl ⟨_, _, this.symm⟩))) hr

/-! ## The calls of the output -/

/-- The bounds of the constructor that a reuse builds, and of the size that a reset expects. -/
def skB : Sk → Prop
  | .reset n _ => n < 256
  | .reuse t n | .reuseD t n => t < 245 ∧ 0 < n ∧ n < 256

theorem callees_oB (h : ProgOK Es Ds root Bs K.rrd) {d : Decl .impure} (hd : d ∈ Ds) :
    RCB.callees (oB Es Ds root K d) = if mkK K then RCB.callees (mB Es Ds root K d)
      else RCB.callees (rrB (pS Es Ds) K.rrd d (bodyD d)) := by
  unfold oB outB
  rw [callees_markTail]
  split
  · rfl
  · exact callees_congr (rcB_erase _ _ _ _)

/-- **The calls of the output**: those of the source, and functions of reset and reuse. -/
theorem ProgOK.outCalled (h : ProgOK Es Ds root Bs K.rrd) {d : Decl .impure} (hd : d ∈ Ds) :
    ∀ f ∈ RCB.callees (oB Es Ds root K d), (f ∈ RCB.callees (bodyD d) ∧ ¬ RtName f) ∨
      ∃ s ∈ sks Es Ds root K, f = skName s ∧ skB s := by
  intro f hf
  have key : f ∈ RCB.callees (rrB (pS Es Ds) K.rrd d (bodyD d)) → (f ∈ RCB.callees (bodyD d) ∧ ¬ RtName f) ∨
      ∃ s ∈ sks Es Ds root K, f = skName s ∧ skB s := fun h1 => by
    refine (h.called hd f h1).imp id fun ⟨q, hq, h2, h4, h3⟩ =>
      ⟨shSk K.rrd q, mem_sks.2 (.inl ⟨q, hq, rfl⟩), h2.trans (shSk_name q).symm, ?_⟩
    obtain ⟨n, _ | t⟩ := q
    · exact h4
    · unfold shSk; cases K.rrd.d <;> exact ⟨(h3 t rfl).1, (h3 t rfl).2, h4⟩
  rw [callees_oB h hd] at hf
  split at hf
  · rename_i hmk
    rcases (h.rm hd).callees _ hf with h1 | ⟨n, M, h0, rfl, h5⟩
    · rw [callees_congr (rcB_erase _ _ _ _)] at h1; exact key h1
    · refine .inr ⟨.reset n M, mem_sks.2 (.inr ⟨(n, M), (h.mem_masks n M).2 ⟨hmk, d, hd, hf⟩, rfl⟩),
        (skName_mask (q := (n, M)) h0).symm, ?_⟩
      rw [callees_congr (rcB_erase _ _ _ _)] at h5
      rcases h.called hd _ h5 with ⟨-, h6⟩ | ⟨⟨n', _ | t⟩, -, h6, h7, -⟩
      · exact absurd (.inl ⟨n, rfl⟩) h6
      · simp only [shNm, RCB.resetName, Name.num.injEq] at h6
        rw [show n = n' from h6.2]; exact h7
      · simp [shNm, RCB.resetName, RCB.reuseName] at h6
  · exact key hf

/-- The output keeps the calls of the source. -/
theorem ProgOK.outKeeps (h : ProgOK Es Ds root Bs K.rrd) {d : Decl .impure} (hd : d ∈ Ds) :
    ∀ f ∈ RCB.callees (bodyD d), f ∈ RCB.callees (oB Es Ds root K d) := by
  intro f hf
  have hr : ¬ RtName f := fun hr => by
    rcases h.srcCalled hd f hf with ⟨d', h1, rfl⟩ | ⟨-, h1⟩ | ⟨e, he, h1⟩
    · exact h.src_ne h1 hr rfl
    · exact h.bsRt h1 hr
    · exact h.exRt hr e he h1.symm
  have h1 := (rr_rrCode (rrd := K.rrd) (RC.declCtx (pS Es Ds) d).isObj (fun _ => []) (bodyD d)).keeps f hf
  rw [callees_oB h hd]
  split
  · exact (h.rm hd).keeps f (by rw [callees_congr (rcB_erase _ _ _ _)]; exact h1) hr
  · exact h1

/-- The output has at most the calls that the reset/reuse pass gives. -/
theorem ProgOK.outLength (h : ProgOK Es Ds root Bs K.rrd) {d : Decl .impure} (hd : d ∈ Ds) :
    (RCB.callees (oB Es Ds root K d)).length ≤ (RCB.callees (rrB (pS Es Ds) K.rrd d (bodyD d))).length := by
  rw [callees_oB h hd]
  split
  · have := (h.rm hd).length
    rwa [callees_congr (rcB_erase _ _ _ _)] at this
  · exact Nat.le_refl _

end PureVeir.Proof.RcMain.Gate
