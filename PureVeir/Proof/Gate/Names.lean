module

public import PureVeir.Proof.Gate.Shape
public import PureVeir.Proof.Gate.Infer
public import PureVeir.Proof.Gate.ResetInc
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The names of the runtime functions, and what the passes keep

* `RtName`: the names that the compiler reserves for the functions of reset and reuse; `rtDecl` their
  declarations, `spN` their meaning for the ownership check, `plusRt P` the program `P` with all of them.
* The called names, the names in closures and the alternatives after the counting pass, the masked resets and
  the marked tail calls.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Bor (pfT)
open PureVeir.Proof.RcMain.Live.Reu (Sp spOf)

variable {Pg : IProg} {io : FVarId → Bool} {Cs Bs : List Name} {sp : Name → Option Sp} {tk : FVarId → Bool}
  {Y Yp : List FVarId} {Γ : TEnv} {T : List (FVarId × Nat)} {rrd : RCB.RMode}

/-! ## The reserved names -/

/-- The variable is a token variable. -/
def tkB (x : FVarId) : Bool :=
  match x.name with
  | .str _ "rcbw" => true
  | _ => false

theorem tkB_tokN (z : FVarId) : tkB (tokN z) = true := rfl

/-- **The names that the compiler reserves** for the functions of reset and reuse. -/
def RtName (f : Name) : Prop :=
  (∃ n, f = RCB.resetName n) ∨ (∃ t n, f = RCB.reuseName t n) ∨ (∃ n M, f = RCB.resetMName n M) ∨
    ∃ n, f = RCB.resetTName n

/-- The meaning of the reserved names for the ownership check; `m`: with the masked resets. -/
def spN (rrd m : Bool) : Name → Option Sp
  | .num `_rcb_reset n => some (.reset n 0)
  | .num (.num `_rcb_reuse t) n => if rrd then none else some (.reuse t n)
  | .num (.num `_rcb_resetm n) M => if m then some (.reset n M) else none
  | _ => none

theorem spN_reset (rrd m : Bool) (n : Nat) : spN rrd m (RCB.resetName n) = some (.reset n 0) := rfl
theorem spN_reuse (rrd m : Bool) (t n : Nat) :
    spN rrd m (RCB.reuseName t n) = if rrd then none else some (.reuse t n) := rfl
theorem spN_resetM (rrd m : Bool) (n M : Nat) :
    spN rrd m (RCB.resetMName n M) = if m then some (.reset n M) else none := rfl

theorem spN_name {rrd m : Bool} {f : Name} {s : Sp} (h : spN rrd m f = some s) : RtName f := by
  unfold spN at h
  split at h
  · exact .inl ⟨_, rfl⟩
  · exact .inr (.inl ⟨_, _, rfl⟩)
  · exact .inr (.inr (.inl ⟨_, _, rfl⟩))
  · cases h

theorem spN_none {rrd m : Bool} {f : Name} (h : ¬ RtName f) : spN rrd m f = none := by
  cases hs : spN rrd m f with
  | none => rfl
  | some s => exact absurd (spN_name hs) h

/-- The declarations of the reserved names (their signatures; the emitter has their bodies). -/
def rtDecl : Name → Option (Decl .impure)
  | .num `_rcb_reset n => some (RCB.rrDecl (RCB.resetName n) 1)
  | .num (.num `_rcb_reuse t) n => some (RCB.rrDecl (RCB.reuseName t n) (n + 1))
  | .num (.num `_rcb_resetm n) M => some (RCB.rrDecl (RCB.resetMName n M) 1)
  | _ => none

theorem rtDecl_none {f : Name} (h : ¬ RtName f) : rtDecl f = none := by
  unfold rtDecl
  split
  · exact absurd (.inl ⟨_, rfl⟩) h
  · exact absurd (.inr (.inl ⟨_, _, rfl⟩)) h
  · exact absurd (.inr (.inr (.inl ⟨_, _, rfl⟩))) h
  · rfl

/-- The program with all functions of reset and reuse. -/
def plusRt (P : IProg) : IProg :=
  { P with decl? := fun f => match P.decl? f with | some d => some d | none => rtDecl f }

theorem plusRt_some {P : IProg} {f : Name} {d : Decl .impure} (h : P.decl? f = some d) :
    (plusRt P).decl? f = some d := by simp only [plusRt, h]

theorem plusRt_none {P : IProg} {f : Name} (h : P.decl? f = none) : (plusRt P).decl? f = rtDecl f := by
  simp only [plusRt, h]

theorem mapM_objs {l : List (Param .impure)} (h : ∀ p ∈ l, rtyOf p.type = .ok .obj) :
    l.mapM (fun p => rtyOf p.type) = .ok (List.replicate l.length .obj) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.mapM_cons, h p List.mem_cons_self, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    rfl

theorem sigT_rrDecl {P : IProg} {f g : Name} {k : Nat} (h : P.decl? f = some (RCB.rrDecl g k)) :
    SigT P f (RCB.rrDecl g k) (List.replicate k .obj) .obj := by
  refine ⟨h, ⟨_, rfl⟩, ?_, rfl⟩
  have := mapM_objs (l := (RCB.rrDecl g k).params.toList) fun p hp => by
    simp only [RCB.rrDecl, Array.toList_map, List.mem_map] at hp
    obtain ⟨_, -, rfl⟩ := hp; rfl
  rw [this]
  simp [RCB.rrDecl]

theorem sigT_ctorDeclRR {P : IProg} {f g : Name} {ci : CtorInfo} {k : Nat}
    (h : P.decl? f = some (RCB.ctorDeclRR g ci k)) :
    SigT P f (RCB.ctorDeclRR g ci k) (List.replicate (k + 1) .obj) .obj := by
  refine ⟨h, ⟨_, rfl⟩, ?_, rfl⟩
  have := mapM_objs (l := (RCB.ctorDeclRR g ci k).params.toList) fun p hp => by
    simp only [RCB.ctorDeclRR, List.toList_toArray, List.mem_map] at hp
    obtain ⟨_, -, rfl⟩ := hp; rfl
  rw [this]
  simp [RCB.ctorDeclRR]

/-- The reset/reuse pass can call the functions of `plusRt P`. -/
theorem rrok_plusRt {P : IProg} (hP : ∀ f, RtName f → P.decl? f = none) {io0 : FVarId → Bool} :
    RROK (plusRt P) (spN rrd false) tkB (fun x => io0 x || tkB x) rrd where
  reset _ n _ := ⟨rfl, _, sigT_rrDecl (k := 1) (plusRt_none (hP _ (.inl ⟨n, rfl⟩)))⟩
  resetI f n h := by
    unfold spN at h
    split at h
    · cases h; rfl
    · split at h <;> cases h
    · simp at h
    · cases h
  reuse t n _ _ _ := ⟨rfl, _, sigT_rrDecl (k := n + 1) (plusRt_none (hP _ (.inr (.inl ⟨t, n, rfl⟩))))⟩
  tk z := tkB_tokN z
  io z := by simp [tkB_tokN]

/-! ## What the counting pass keeps -/

theorem flat_attach {β : Type} (as : Array (Alt .impure)) (g : Code .impure → List β) :
    (as.attach.toList.flatMap fun ⟨a, _⟩ => g a.getCode) = as.toList.flatMap fun a => g a.getCode := by
  have : as.toList = as.attach.toList.map (·.1) := by simp
  conv => rhs; rw [this]
  rw [List.flatMap_map]

theorem flat_mapAlts {β : Type} (G : Alt .impure → Code .impure) (cs : Cases .impure) (g : Code .impure → List β)
    (h : ∀ a ∈ cs.alts, g (G a) = g a.getCode) :
    ((mapAlts G cs).alts.attach.toList.flatMap fun ⟨a, _⟩ => g a.getCode) =
      cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => g a.getCode := by
  rw [flat_attach, flat_attach]
  unfold mapAlts
  rw [RCPass.updateAlts_alts, Array.toList_map, List.flatMap_map]
  simp only [RCPass.altWith_getCode]
  have : ∀ l : List (Alt .impure), (∀ a ∈ l, g (G a) = g a.getCode) →
      (l.flatMap fun a => g (G a)) = l.flatMap fun a => g a.getCode := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro h
      rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
  exact this _ fun a ha => h a (Array.mem_toList_iff.1 ha)

theorem eraseRC_mapAlts (cs : Cases .impure) :
    RC.eraseRC (.cases cs) = .cases (mapAlts (fun a => RC.eraseRC a.getCode) cs) := by
  rw [RCPass.eraseRC_cases_eq, ← mapAlts_attach]

theorem distC_eraseRC : ∀ c : Code .impure, distC (RC.eraseRC c) = true → distC c = true
  | .let d k, h => by rw [RCPass.eraseRC_let, distC] at h; rw [distC]; exact distC_eraseRC k h
  | .jp d k, h => by
    rw [RCPass.eraseRC_jp, distC, RCPass.funWith_value] at h
    rw [distC]
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨distC_eraseRC k h.1, distC_eraseRC d.value h.2⟩
  | .cases cs, h => by
    rw [eraseRC_mapAlts, distC] at h
    rw [distC]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨by rw [← ctorTags_mapAlts]; exact h.1, List.all_eq_true.2 fun a' _ => ?_⟩
    obtain ⟨a, ha⟩ := a'
    have hm : RC.altWith a (RC.eraseRC a.getCode) ∈ (mapAlts (fun a => RC.eraseRC a.getCode) cs).alts :=
      Array.mem_toList_iff.1 (mem_mapAlts.2 ⟨a, Array.mem_toList_iff.2 ha, rfl⟩)
    have := List.all_eq_true.1 h.2 ⟨_, hm⟩ (Array.mem_toList_iff.2 (Array.mem_attach _ _))
    dsimp only at this
    rw [RCPass.altWith_getCode] at this
    exact distC_eraseRC a.getCode this
  | .inc _ _ _ _ k _, h => by rw [RCPass.eraseRC_inc] at h; rw [distC]; exact distC_eraseRC k h
  | .dec _ _ _ _ _ k _, h => by rw [RCPass.eraseRC_dec] at h; rw [distC]; exact distC_eraseRC k h
  | .uset _ _ _ k _, h => by rw [RCPass.eraseRC_uset, distC] at h; rw [distC]; exact distC_eraseRC k h
  | .sset _ _ _ _ _ k _, h => by rw [RCPass.eraseRC_sset, distC] at h; rw [distC]; exact distC_eraseRC k h
  | .jmp _ _, _ => by rw [distC] <;> simp
  | .return _, _ => by rw [distC] <;> simp
  | .unreach _, _ => by rw [distC] <;> simp
  | .oset .., _ => by rw [distC] <;> simp
  | .setTag .., _ => by rw [distC] <;> simp
  | .del .., _ => by rw [distC] <;> simp
  | .fun _ _ h, _ => by cases h
termination_by c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf <;> omega)
    | (have := sizeOf_value_lt d; simp_wf; omega)
    | (have := Array.sizeOf_lt_of_mem ha; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)

theorem papNames_eraseRC : ∀ c : Code .impure, RCB.papNames (RC.eraseRC c) = RCB.papNames c
  | .let d k => by rw [RCPass.eraseRC_let, RCB.papNames, RCB.papNames, papNames_eraseRC k]
  | .jp d k => by
    rw [RCPass.eraseRC_jp, RCB.papNames, RCB.papNames, RCPass.funWith_value, papNames_eraseRC k,
      papNames_eraseRC d.value]
  | .cases cs => by
    rw [eraseRC_mapAlts, RCB.papNames, RCB.papNames]
    exact flat_mapAlts _ _ RCB.papNames fun a ha => papNames_eraseRC a.getCode
  | .inc _ _ _ _ k _ => by rw [RCPass.eraseRC_inc, RCB.papNames, papNames_eraseRC k]
  | .dec _ _ _ _ _ k _ => by rw [RCPass.eraseRC_dec, RCB.papNames, papNames_eraseRC k]
  | .uset _ _ _ k _ => by rw [RCPass.eraseRC_uset, RCB.papNames, RCB.papNames, papNames_eraseRC k]
  | .sset _ _ _ _ _ k _ => by rw [RCPass.eraseRC_sset, RCB.papNames, RCB.papNames, papNames_eraseRC k]
  | .jmp _ _ => by rw [RCPass.eraseRC_jmp]
  | .return _ => by rw [RCPass.eraseRC_return]
  | .unreach _ => by rw [RC.eraseRC] <;> simp
  | .oset .. => by rw [RC.eraseRC] <;> simp
  | .setTag .. => by rw [RC.eraseRC] <;> simp
  | .del .. => by rw [RC.eraseRC] <;> simp
  | .fun _ _ h => by cases h
termination_by c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf <;> omega)
    | (have := sizeOf_value_lt d; simp_wf; omega)
    | (have := Array.sizeOf_lt_of_mem ha; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)

theorem callees_eraseRC : ∀ c : Code .impure, RCB.callees (RC.eraseRC c) = RCB.callees c
  | .let d k => by rw [RCPass.eraseRC_let, RCB.callees, RCB.callees, callees_eraseRC k]
  | .jp d k => by
    rw [RCPass.eraseRC_jp, RCB.callees, RCB.callees, RCPass.funWith_value, callees_eraseRC k,
      callees_eraseRC d.value]
  | .cases cs => by
    rw [eraseRC_mapAlts, RCB.callees, RCB.callees]
    exact flat_mapAlts _ _ RCB.callees fun a ha => callees_eraseRC a.getCode
  | .inc _ _ _ _ k _ => by rw [RCPass.eraseRC_inc, RCB.callees, callees_eraseRC k]
  | .dec _ _ _ _ _ k _ => by rw [RCPass.eraseRC_dec, RCB.callees, callees_eraseRC k]
  | .uset _ _ _ k _ => by rw [RCPass.eraseRC_uset, RCB.callees, RCB.callees, callees_eraseRC k]
  | .sset _ _ _ _ _ k _ => by rw [RCPass.eraseRC_sset, RCB.callees, RCB.callees, callees_eraseRC k]
  | .jmp _ _ => by rw [RCPass.eraseRC_jmp]
  | .return _ => by rw [RCPass.eraseRC_return]
  | .unreach _ => by rw [RC.eraseRC] <;> simp
  | .oset .. => by rw [RC.eraseRC] <;> simp
  | .setTag .. => by rw [RC.eraseRC] <;> simp
  | .del .. => by rw [RC.eraseRC] <;> simp
  | .fun _ _ h => by cases h
termination_by c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf <;> omega)
    | (have := sizeOf_value_lt d; simp_wf; omega)
    | (have := Array.sizeOf_lt_of_mem ha; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)

theorem callees_congr {c c' : Code .impure} (h : RC.eraseRC c' = RC.eraseRC c) : RCB.callees c' = RCB.callees c := by
  rw [← callees_eraseRC, h, callees_eraseRC]

theorem papNames_congr {c c' : Code .impure} (h : RC.eraseRC c' = RC.eraseRC c) :
    RCB.papNames c' = RCB.papNames c := by
  rw [← papNames_eraseRC, h, papNames_eraseRC]

/-! ## What the masked resets and the marked tail calls keep -/

theorem callees_blkI (l : List PB) (k : Code .impure) (h : ∀ e ∈ l, refV e.1.value = []) :
    RCB.callees (blkI l k) = RCB.callees k := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨d, cc, pp⟩ := e
    rw [blkI, callees_let, h _ List.mem_cons_self, RCB.callees, ih fun e he => h e (List.mem_cons_of_mem _ he)]
    rfl

theorem callees_blkP (l : List PB) (k : Code .impure) (h : ∀ e ∈ l, refV e.1.value = []) :
    RCB.callees (blkP l k) = RCB.callees k := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨d, cc, pp⟩ := e
    rw [blkP, callees_let, h _ List.mem_cons_self, ih fun e he => h e (List.mem_cons_of_mem _ he)]
    rfl

theorem PRel.refV {x : FVarId} {l : List PB} {is : List Nat} (h : PRel x l is) : ∀ e ∈ l, refV e.1.value = [] := by
  induction h with
  | nil => intro e he; cases he
  | cons h _ ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · obtain ⟨_, h⟩ := h; rw [h]; rfl
    · exact ih e he

theorem PRel.ne {x : FVarId} {l : List PB} {is : List Nat} (h : PRel x l is) (hl : l ≠ []) : is ≠ [] := by
  cases h with
  | nil => exact absurd rfl hl
  | cons => simp

/-- The called names after the masks: those before, and masked resets with a mask that is not zero, each for a reset of
    the same size. -/
theorem Rm.callees {c c' : Code .impure} (h : Rm Y c c') : ∀ f ∈ RCB.callees c', f ∈ RCB.callees c ∨
    ∃ n M, M ≠ 0 ∧ f = RCB.resetMName n M ∧ RCB.resetName n ∈ RCB.callees c := by
  induction h with
  | refl c => exact fun _ h => .inl h
  | trans _ _ ih1 ih2 =>
    intro f h
    rcases ih2 f h with h | ⟨n, M, h0, h1, h2⟩
    · exact ih1 f h
    · refine .inr ⟨n, M, h0, h1, (ih1 _ h2).resolve_right fun ⟨n', M', _, h3, _⟩ => ?_⟩
      simp [RCB.resetName, RCB.resetMName] at h3
  | «let» d k k' _ _ ih =>
    intro f h
    rw [callees_let] at h ⊢
    rcases List.mem_append.1 h with h | h
    · exact .inl (List.mem_append_left _ h)
    · exact (ih f h).imp (List.mem_append_right _) fun ⟨n, M, h0, h1, h2⟩ => ⟨n, M, h0, h1, List.mem_append_right _ h2⟩
  | letInc d x N cc pp k k' _ _ ih =>
    intro f h
    rw [callees_let, RCB.callees] at h ⊢
    rcases List.mem_append.1 h with h | h
    · exact .inl (List.mem_append_left _ h)
    · exact (ih f h).imp (List.mem_append_right _) fun ⟨n, M, h0, h1, h2⟩ => ⟨n, M, h0, h1, List.mem_append_right _ h2⟩
  | inc x N cc pp k k' _ _ ih | dec x N cc pp o k k' _ _ ih | uset x i y k k' _ _ ih
  | sset x i off y ty k k' _ _ ih => intro f h; rw [RCB.callees] at h ⊢; exact ih f h
  | jp d b' k k' _ _ ihb ihk =>
    intro f h
    rw [RCB.callees, RCPass.funWith_value] at h
    rw [RCB.callees]
    rcases List.mem_append.1 h with h | h
    · exact (ihb f h).imp (List.mem_append_left _) fun ⟨n, M, h0, h1, h2⟩ => ⟨n, M, h0, h1, List.mem_append_left _ h2⟩
    · exact (ihk f h).imp (List.mem_append_right _) fun ⟨n, M, h0, h1, h2⟩ => ⟨n, M, h0, h1, List.mem_append_right _ h2⟩
  | cases cs G _ ih =>
    intro f h
    rw [RCB.callees] at h ⊢
    obtain ⟨a', ha', h⟩ := mem_flatMap_alts.1 h
    obtain ⟨a, ha, rfl⟩ := mem_mapAlts.1 ha'
    rw [RCPass.altWith_getCode] at h
    exact (ih a ha f h).imp (fun h => mem_flatMap_alts.2 ⟨a, ha, h⟩) fun ⟨n, M, h0, h1, h2⟩ =>
      ⟨n, M, h0, h1, mem_flatMap_alts.2 ⟨a, ha, h2⟩⟩
  | mask l is d k n M x args ha hl hr hnd hlt hM hv hY =>
    intro f h
    rw [callees_blkP _ _ hr.refV, callees_let] at h
    rw [callees_blkI _ _ hr.refV, callees_let]
    rcases List.mem_append.1 h with h | h
    · refine .inr ⟨n, M, fun e => ?_, List.mem_singleton.1 h,
        List.mem_append_left _ (by rw [hv]; exact List.mem_singleton.2 rfl)⟩
      subst e
      obtain ⟨i, is', rfl⟩ := List.exists_cons_of_ne_nil (hr.ne hl)
      have := hM i
      simp at this
    · exact .inl (List.mem_append_right _ h)
  | tail d x g args hv =>
    intro f h
    rw [callees_let] at h ⊢
    unfold RC.mkInc at h
    rw [RCB.callees] at h
    exact .inl h

theorem papNames_let {d : LetDecl .impure} {k : Code .impure} :
    ∀ f, f ∈ RCB.papNames (.let d k) ↔ (∃ args h, d.value = .pap f args h) ∨ f ∈ RCB.papNames k := by
  intro f
  rw [RCB.papNames, List.mem_append]
  refine or_congr ?_ Iff.rfl
  cases d.value <;> simp [eq_comm]

theorem papNames_blkI (l : List PB) (k : Code .impure) (h : ∀ e ∈ l, refV e.1.value = []) :
    ∀ f, f ∈ RCB.papNames (blkI l k) ↔ f ∈ RCB.papNames k := by
  induction l with
  | nil => exact fun _ => Iff.rfl
  | cons e l ih =>
    obtain ⟨d, cc, pp⟩ := e
    intro f
    rw [blkI, papNames_let, RCB.papNames, ih (fun e he => h e (List.mem_cons_of_mem _ he)) f]
    refine or_iff_right fun ⟨args, _, hv⟩ => ?_
    have := h _ List.mem_cons_self
    rw [hv] at this; cases this

theorem papNames_blkP (l : List PB) (k : Code .impure) (h : ∀ e ∈ l, refV e.1.value = []) :
    ∀ f, f ∈ RCB.papNames (blkP l k) ↔ f ∈ RCB.papNames k := by
  induction l with
  | nil => exact fun _ => Iff.rfl
  | cons e l ih =>
    obtain ⟨d, cc, pp⟩ := e
    intro f
    rw [blkP, papNames_let, ih (fun e he => h e (List.mem_cons_of_mem _ he)) f]
    refine or_iff_right fun ⟨args, _, hv⟩ => ?_
    have := h _ List.mem_cons_self
    rw [hv] at this; cases this

theorem Rm.papNames {c c' : Code .impure} (h : Rm Y c c') : ∀ f ∈ RCB.papNames c', f ∈ RCB.papNames c := by
  induction h with
  | refl c => exact fun _ h => h
  | trans _ _ ih1 ih2 => exact fun f h => ih1 f (ih2 f h)
  | «let» d k k' _ _ ih =>
    intro f h
    rw [papNames_let] at h ⊢
    exact h.imp_right (ih f)
  | letInc d x N cc pp k k' _ _ ih =>
    intro f h
    rw [papNames_let, RCB.papNames] at h ⊢
    exact h.imp_right (ih f)
  | inc x N cc pp k k' _ _ ih | dec x N cc pp o k k' _ _ ih | uset x i y k k' _ _ ih
  | sset x i off y ty k k' _ _ ih => intro f h; rw [RCB.papNames] at h ⊢; exact ih f h
  | jp d b' k k' _ _ ihb ihk =>
    intro f h
    rw [RCB.papNames, RCPass.funWith_value] at h
    rw [RCB.papNames]
    exact (List.mem_append.1 h).elim (fun h => List.mem_append_left _ (ihb f h))
      fun h => List.mem_append_right _ (ihk f h)
  | cases cs G _ ih =>
    intro f h
    rw [RCB.papNames] at h ⊢
    exact mem_flatMap_mapAlts (fun a ha h => ih a ha f h) h
  | mask l is d k n M x args ha hl hr hnd hlt hM hv hY =>
    intro f h
    rw [papNames_blkP _ _ hr.refV, papNames_let] at h
    rw [papNames_blkI _ _ hr.refV, papNames_let]
    refine .inr (h.resolve_left fun ⟨_, _, e⟩ => ?_)
    cases e
  | tail d x g args hv =>
    intro f h
    rw [papNames_let] at h ⊢
    unfold RC.mkInc at h
    rw [RCB.papNames] at h
    exact h

theorem distC_blkI (l : List PB) (k : Code .impure) : distC (blkI l k) = distC k := by
  induction l with
  | nil => rfl
  | cons e l ih => obtain ⟨d, cc, pp⟩ := e; rw [blkI, distC, distC, ih]

theorem distC_blkP (l : List PB) (k : Code .impure) : distC (blkP l k) = distC k := by
  induction l with
  | nil => rfl
  | cons e l ih => obtain ⟨d, cc, pp⟩ := e; rw [blkP, distC, ih]

theorem Rm.distC {c c' : Code .impure} (h : Rm Y c c') : RcMain.distC c = true → RcMain.distC c' = true := by
  induction h with
  | refl c => exact id
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)
  | «let» d k k' _ _ ih => intro h; rw [RcMain.distC] at h ⊢; exact ih h
  | letInc d x N cc pp k k' _ _ ih => intro h; rw [RcMain.distC, RcMain.distC] at h ⊢; exact ih h
  | inc x N cc pp k k' _ _ ih | dec x N cc pp o k k' _ _ ih | uset x i y k k' _ _ ih
  | sset x i off y ty k k' _ _ ih => intro h; rw [RcMain.distC] at h ⊢; exact ih h
  | jp d b' k k' _ _ ihb ihk =>
    intro h
    rw [RcMain.distC] at h ⊢
    rw [RCPass.funWith_value]
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨ihk h.1, ihb h.2⟩
  | cases cs G _ ih => exact distC_mapAlts ih
  | mask l is d k n M x args ha hl hr hnd hlt hM hv hY =>
    intro h
    rw [distC_blkI, RcMain.distC] at h
    rw [distC_blkP, RcMain.distC]; exact h
  | tail d x g args hv =>
    intro h
    unfold RC.mkInc
    rw [RcMain.distC] at h
    rw [RcMain.distC, RcMain.distC]; exact h

/-- **No self tail call is left** after `markTail`. -/
theorem hasSelfTail_markTail (self : Name) : ∀ c : Code .impure, hasSelfTail self (RCB.markTail self c) = false
  | .let d k => by
    rw [RCB.markTail.eq_def]
    dsimp only
    have ih := hasSelfTail_markTail self k
    by_cases hr : ∃ x, k = .return x
    · obtain ⟨x, rfl⟩ := hr
      have e : RCB.markTail self (.return x) = .return x := by rw [RCB.markTail] <;> simp
      have e1 : ∀ x, hasSelfTail self (.return x) = false := fun x => by simp [hasSelfTail]
      cases hv : d.value with
      | fap f args =>
        dsimp only
        split
        · unfold RC.mkInc
          simp [hasSelfTail]
        · rename_i h
          rw [e, hasSelfTail.eq_def]
          simp only [hv, e1, Bool.or_false]
          simpa using h
      | _ =>
        dsimp only
        rw [if_neg (by simp), e, hasSelfTail.eq_def]
        simp only [hv, e1, Bool.or_false]
    · have hk : ∀ x, RCB.markTail self k ≠ .return x := by
        intro x hx
        cases k with
        | «return» y => exact hr ⟨y, rfl⟩
        | «let» d' k' =>
          rw [RCB.markTail.eq_def] at hx
          dsimp only at hx
          split at hx <;> (split at hx <;> cases hx)
        | cases cs => rw [RCB.markTail] at hx; cases hx
        | jp d' k' => rw [RCB.markTail] at hx; cases hx
        | uset => rw [RCB.markTail] at hx; cases hx
        | sset => rw [RCB.markTail] at hx; cases hx
        | _ => rw [RCB.markTail] at hx <;> first | (cases hx; done) | simp
      rw [if_neg]
      · rw [hasSelfTail.eq_def]
        dsimp only
        rw [ih, Bool.or_false]
        generalize RCB.markTail self k = k' at hk
        cases k' with
        | «return» y => exact absurd rfl (hk y)
        | _ => cases d.value <;> rfl
      · cases k with
        | «return» y => exact absurd ⟨y, rfl⟩ hr
        | _ => cases d.value <;> simp
  | .jp d k => by
    rw [RCB.markTail, hasSelfTail, RCPass.funWith_value, hasSelfTail_markTail self d.value,
      hasSelfTail_markTail self k]
    rfl
  | .cases cs => by
    rw [RCB.markTail, mapAlts_attach fun a => RCB.markTail self a.getCode, hasSelfTail, Bool.eq_false_iff]
    intro h
    obtain ⟨⟨a', ha'⟩, -, h⟩ := Array.any_eq_true'.1 h
    obtain ⟨a, ha, rfl⟩ := mem_mapAlts.1 (Array.mem_toList_iff.2 ha')
    dsimp only at h
    rw [RCPass.altWith_getCode, hasSelfTail_markTail self a.getCode, Bool.and_false] at h
    cases h
  | .uset x i y k h => by rw [RCB.markTail, hasSelfTail, hasSelfTail_markTail self k]
  | .sset x i off y ty k h => by rw [RCB.markTail, hasSelfTail, hasSelfTail_markTail self k]
  | .jmp _ _ => by rw [RCB.markTail] <;> simp [hasSelfTail]
  | .return _ => by rw [RCB.markTail] <;> simp [hasSelfTail]
  | .unreach _ => by rw [RCB.markTail] <;> simp [hasSelfTail]
  | .inc .. => by rw [RCB.markTail] <;> simp [hasSelfTail]
  | .dec .. => by rw [RCB.markTail] <;> simp [hasSelfTail]
  | .oset .. => by rw [RCB.markTail] <;> simp [hasSelfTail]
  | .setTag .. => by rw [RCB.markTail] <;> simp [hasSelfTail]
  | .del .. => by rw [RCB.markTail] <;> simp [hasSelfTail]
  | .fun _ _ h => by cases h
termination_by c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf <;> omega)
    | (have := sizeOf_value_lt d; simp_wf; omega)
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 ha); have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)

/-! ## The object variables and the sizes of typed code -/

/-- An object of the typing is an object variable of the code. -/
theorem vb_obj {JT : JTok} {c : Code .impure} (hd : DSynR Pg io Cs Bs sp tk Y Yp JT Γ T c) :
    ∀ y ∈ vb c, io y = true → y ∈ RC.objVarsCode c := by
  have letc : ∀ {d : LetDecl .impure} {k : Code .impure} {t : RTy}, rtyOf d.type = .ok t →
      io d.fvarId = (t == .obj) → (∀ y ∈ vb k, io y = true → y ∈ RC.objVarsCode k) →
      ∀ y ∈ vb (.let d k), io y = true → y ∈ RC.objVarsCode (.let d k) := by
    intro d k t hty hio ih y hy h
    rw [vb] at hy
    rw [RC.objVarsCode]
    rcases List.mem_cons.1 hy with rfl | hy
    · rw [hio] at h
      obtain rfl : t = .obj := by cases t <;> first | rfl | cases h
      rw [hty]; exact List.mem_append_left _ (List.mem_singleton.2 rfl)
    · exact List.mem_append_right _ (ih y hy h)
  induction hd with
  | ret | jmp => intro y hy; simp [vb] at hy
  | «let» Γ T d k t _ _ hty _ hio _ _ _ _ ih => exact letc hty hio ih
  | reset Γ T d k f x n fd _ _ _ hty _ _ _ hio _ _ _ _ _ ih => exact letc hty (by rw [hio]; rfl) ih
  | reuse Γ T T₁ d k f args w₀ ys t fd ps _ _ _ _ _ _ hty _ _ _ _ hio _ _ _ ih => exact letc hty (by rw [hio]; rfl) ih
  | casesO Γ T cs _ _ _ _ ih | casesS Γ T cs u _ _ _ _ ih =>
    intro y hy h
    obtain ⟨a, ha, hy⟩ := mem_vb_cases.1 hy
    rw [RC.objVarsCode]
    exact mem_flatMap_alts.2 ⟨a, ha, ih a ha y hy h⟩
  | jp Γ T d k ps hps hpo _ _ _ _ _ _ _ _ _ _ _ ihb ihk =>
    intro y hy h
    rw [vb] at hy
    rw [RC.objVarsCode]
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      obtain ⟨t, h2, h1⟩ := mapM_rtyOf_mem _ _ hps p hp
      rw [hpo t h2] at h1
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.2 ⟨p, hp, by rw [h1]⟩))
    · rcases List.mem_append.1 hy with hy | hy
      · exact List.mem_append_left _ (List.mem_append_right _ (ihb y hy h))
      · exact List.mem_append_right _ (ihk y hy h)

/-- The constructors of the fragment have fewer than 256 fields. -/
theorem szs_lt {pf : Name → Option (List Bool)} {c : Code .impure} (hd : DSynP Pg io pf Cs Bs Γ c) :
    ∀ n ∈ szs c, n < 256 := by
  induction hd with
  | ret | jmp => intro n h; simp [szs] at h
  | «let» Γ d k t hv _ _ _ _ ih =>
    intro n h
    rw [szs] at h
    rcases List.mem_append.1 h with h | h
    · generalize d.value = v at hv h
      cases hv <;> first | (cases h; done) | rw [List.mem_singleton.1 h]
      · assumption
      · omega
    · exact ih n h
  | casesO Γ cs _ _ _ ih | casesS Γ cs w _ _ _ ih =>
    intro n h
    rw [szs] at h
    obtain ⟨a, ha, h⟩ := (mem_flatMap_alts (g := szs)).1 h
    exact ih a ha n h
  | jp Γ d k ps _ _ _ _ _ _ _ _ _ ihb ihk =>
    intro n h
    rw [szs] at h
    exact (List.mem_append.1 h).elim (ihb n) (ihk n)

/-- The variables of `projs` and `npB` are those of `vb`. -/
theorem mem_vb {pf : Name → Option (List Bool)} {c : Code .impure} (hd : DSynP Pg io pf Cs Bs Γ c) (y : FVarId) :
    y ∈ vb c → y ∈ binds c := by
  induction hd with
  | ret | jmp => intro h; simp [vb] at h
  | «let» Γ d k t _ _ _ _ _ ih =>
    rw [vb, binds]
    intro h
    exact (List.mem_cons.1 h).elim (fun h => List.mem_cons.2 (.inl h)) fun h => List.mem_cons_of_mem _ (ih h)
  | casesO Γ cs _ _ _ ih | casesS Γ cs w _ _ _ ih =>
    intro h
    obtain ⟨a, ha, h⟩ := mem_vb_cases.1 h
    exact mem_binds_cases.2 ⟨a, ha, ih a ha h⟩
  | jp Γ d k ps _ _ _ _ _ _ _ _ _ ihb ihk =>
    rw [vb, binds]
    intro h
    refine List.mem_cons_of_mem _ ?_
    rcases List.mem_append.1 h with h | h
    · exact List.mem_append_left _ h
    · refine List.mem_append_right _ ?_
      exact (List.mem_append.1 h).elim (fun h => List.mem_append_left _ (ihb h)) fun h => List.mem_append_right _ (ihk h)

end PureVeir.Proof.RcMain.Gate
