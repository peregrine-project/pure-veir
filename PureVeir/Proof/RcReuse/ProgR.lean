module

public import PureVeir.Proof.RcReuse.KnotB
public import PureVeir.Proof.RcReuse.Sem
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The specification of every declaration of a counted program with reuse

`dr` are the declarations that the pass gives to `compileProg` (after the reset/reuse pass, the counting
pass and the masked resets), `ss` the reset and reuse functions they call, `F` the ownership flags of the
parameters and `Yv` the borrowed variables of the declarations. The computed checks are

* `rcFragR dr ss F Yv Cs Bs`: the ownership check `ownB` on every declaration, the signatures and names;
* `compBR dr ss`: the emitter's `compileDecl` succeeds on every declaration (tested by `#guard`).

They are on the output of the pass; nothing about the pass is used. `callSpecCB_of_checkR`: they give
`CallSpecCB` for every declaration at every level of the knot.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Bor (Dom.params)

/-- The arity of a declaration of the counted program. -/
def arR (dr : List (Decl .impure)) (ss : List Sk) (g : Name) : Nat := ((progR dr ss).arity? g).getD 0

/-- The runtime context (as `rtC`). -/
def rtR (dr : List (Decl .impure)) (ss : List Sk) : RtCtx :=
  { width := fun _ _ => 0, cloSym := fun f => sym (mangle (nameStr f) ++ "._clo"), arity := arR dr ss }

/-- The emitted function of a declaration. -/
def compCR (dr : List (Decl .impure)) (ss : List Sk) (d : Decl .impure) : Option MFunc :=
  match Compiler.compileDecl (progR dr ss) {} d false with
  | .ok (fn, _) => some fn
  | .error _ => none

/-- The emitter succeeds on every declaration. -/
def compBR (dr : List (Decl .impure)) (ss : List Sk) : Bool := dr.all fun d => (compCR dr ss d).isSome

/-- The knot's table: the compiled declarations, the companions, `pg_apply_1`, the builtins, the functions
    of reset and reuse. -/
def tableR (dr : List (Decl .impure)) (ss : List Sk) (Cs Bs : List Name) : List (ByteArray × MFunc) :=
  dr.map (fun d => (sym (mangle (nameStr d.name)), (compCR dr ss d).getD default)) ++
  (Cs.map (fun g => (sym (mangle (nameStr g) ++ "._clo"), cloLitN (mangle (nameStr g)) (arR dr ss g))) ++
  ((sym "pg_apply_1", applyRCLit) ::
  (Bs.map (fun f => (sym (mangle (nameStr f)), (primLit f).getD default)) ++
  ss.map (fun s => (sym (mangle (nameStr (skName s))), skFn s)))))

/-- The symbols of the table, without the quotes. -/
def namesR (dr : List (Decl .impure)) (ss : List Sk) (Cs Bs : List Name) : List String :=
  dr.map (fun d => mangle (nameStr d.name)) ++
  (Cs.map (fun g => mangle (nameStr g) ++ "._clo") ++
  ("pg_apply_1" :: (Bs.map (fun f => mangle (nameStr f)) ++ ss.map (fun s => mangle (nameStr (skName s))))))

theorem tableR_fst (dr : List (Decl .impure)) (ss : List Sk) (Cs Bs : List Name) :
    (tableR dr ss Cs Bs).map (·.1) = (namesR dr ss Cs Bs).map sym := by
  simp [tableR, namesR, Function.comp_def]

/-- The check of a declaration. -/
def declR (dr : List (Decl .impure)) (ss : List Sk) (F : Name → List Bool) (Yv : Name → List FVarId)
    (Cs Bs : List Name) (d : Decl .impure) : Bool :=
  match d.value, d.params.toList.mapM (fun p => rtyOf p.type) with
  | .code b, .ok tys =>
    tys.all (fun t => decide (t = .obj)) && isObjTy d.type && nodupB (declParams d) &&
    !hasSelfTail d.name b && decide ((F d.name).length = d.params.size) &&
    (Yv d.name).all (fun y => !(declParams d).contains y || (selF (F d.name) (declParams d)).contains y) &&
    decide (spR ss d.name = none) &&
    ownB (progR dr ss) F Cs Bs (spR ss) (Yv d.name) [] (tParams [] (declParams d))
      (selT (F d.name) (declParams d)) [] [] [] 0 0 b
  | _, _ => false

instance (dr : List (Decl .impure)) (ss : List Sk) : NoKinds (rtR dr ss) := ⟨rfl, rfl⟩

/-- The sizes and tags of a reset or reuse function, and that the parameters of a `reuseD` are owned. A
    reuse has `0 < n` fields: a constructor value without fields is a box, never the heap
    object that a reuse returns (`reuse_empty_unrelated`). -/
def skOK (F : Name → List Bool) : Sk → Bool
  | .reset _ _ => true
  | .reuse t n => decide (t < 245) && decide (n < 256) && decide (0 < n)
  | .reuseD t n => decide (t < 245) && decide (n < 256) && decide (0 < n) &&
    decide (F (RCB.reuseName t n) = List.replicate (n + 1) true)

/-- **The check of a counted program** (a kernel computation). -/
def rcFragR (dr : List (Decl .impure)) (ss : List Sk) (F : Name → List Bool) (Yv : Name → List FVarId)
    (Cs Bs : List Name) : Bool :=
  dr.all (fun d => match (progR dr ss).decl? d.name with
    | some d' => decide (d'.name = d.name) && declR dr ss F Yv Cs Bs d'
    | none => false) &&
  ss.all (fun s => semOK dr ss s && skOK F s) &&
  Cs.all (fun g => decide (g ∈ dr.map (·.name)) && decide (0 < arR dr ss g) && decide (arR dr ss g < 8190) &&
    decide (F g = List.replicate (arR dr ss g) true)) &&
  Bs.all (fun f => decide (f ∈ natPrimsC)) &&
  nodupS (namesR dr ss Cs Bs) &&
  (namesR dr ss Cs Bs).all (fun s => decide (s ∉ rcNames) && decide (s ∉ rtNames))

variable {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
  {Cs Bs : List Name}

/-- The facts of the check of a declaration. -/
structure DeclR (dr : List (Decl .impure)) (ss : List Sk) (F : Name → List Bool) (Yv : Name → List FVarId)
    (Cs Bs : List Name) (d : Decl .impure) (b : Code .impure) (ts : List RTy) : Prop where
  val : d.value = .code b
  htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok ts
  obj : ∀ t ∈ ts, t = .obj
  res : rtyOf d.type = .ok .obj
  nodup : (declParams d).Nodup
  self : hasSelfTail d.name b = false
  fl : (F d.name).length = d.params.size
  bor : ∀ y ∈ Yv d.name, y ∈ declParams d → y ∈ selF (F d.name) (declParams d)
  sp : spR ss d.name = none
  own : OSyn (progR dr ss) F Cs Bs (spR ss) (Yv d.name) [] (tParams [] (declParams d))
    (selT (F d.name) (declParams d)) [] [] [] 0 0 b

theorem declR_sound {d : Decl .impure} (h : declR dr ss F Yv Cs Bs d = true) :
    ∃ b tys, DeclR dr ss F Yv Cs Bs d b tys := by
  unfold declR at h
  split at h
  · rename_i b tys hb htys
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    refine ⟨b, tys, hb, htys, h1, isObjTy_sound h2, nodupB_sound h3, h4, h5, fun y hy hyp => ?_, h7,
      ownB_sound _ _ _ _ _ _ _ _ _ h8⟩
    have := h6 y hy
    simpa [hyp] using this
  · cases h

/-- The facts of the check of a program. -/
structure FragR (dr : List (Decl .impure)) (ss : List Sk) (F : Name → List Bool) (Yv : Name → List FVarId)
    (Cs Bs : List Name) : Prop where
  decl : ∀ d ∈ dr, ∃ d' ∈ dr, (progR dr ss).decl? d.name = some d' ∧ d'.name = d.name ∧
    ∃ b tys, DeclR dr ss F Yv Cs Bs d' b tys
  sem : ∀ s ∈ ss, semOK dr ss s = true ∧ skOK F s = true
  clo : ∀ g ∈ Cs, g ∈ dr.map (·.name) ∧ 0 < arR dr ss g ∧ arR dr ss g < 8190 ∧
    F g = List.replicate (arR dr ss g) true
  prim : ∀ f ∈ Bs, f ∈ natPrimsC
  nodup : (namesR dr ss Cs Bs).Nodup
  names : ∀ s ∈ namesR dr ss Cs Bs, s ∉ rcNames ∧ s ∉ rtNames

/-- The declaration of a function of `ss` is not in `dr`. -/
theorem decl_not_sem {s : Sk} (h : semOK dr ss s = true) {d : Decl .impure} (hd : d ∈ dr) :
    d.name ≠ skName s := by
  simp only [semOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
  exact (h.1.1.1.1 d hd).1

theorem rcFragR_sound (h : rcFragR dr ss F Yv Cs Bs = true) : FragR dr ss F Yv Cs Bs := by
  simp only [rcFragR, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hds, hss⟩, hCs⟩, hBs⟩, hnd⟩, hnm⟩ := h
  refine ⟨fun d hd => ?_, hss, fun g hg => ?_, hBs, nodupS_sound hnd, hnm⟩
  · have h1 := hds d hd
    split at h1
    · rename_i d' hd'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      rcases progR_decl hd' with ⟨hm, -⟩ | ⟨s, hs, -, he⟩
      · exact ⟨d', hm, hd', h1.1, declR_sound h1.2⟩
      · exact absurd he (decl_not_sem (hss s hs).1 hd)
    · cases h1
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hCs g hg
    exact ⟨h1, h2, h3, h4⟩

/-- A function of `ss` that is no runtime function of the rules for tokens is a `reuseD`. -/
theorem spR_none {s : Sk} (h : semOK dr ss s = true) (hs : spR ss (skName s) = none) :
    ∃ t n, s = .reuseD t n := by
  simp only [semOK, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold spR at hs
  rw [h.1.1.2] at hs
  cases s with
  | reset n M => cases hs
  | reuse t n => cases hs
  | reuseD t n => exact ⟨t, n, rfl⟩

/-- **The typing premises for the values of a checked counted program.** -/
theorem typR_of_check (h : FragR dr ss F Yv Cs Bs) : TypR (progR dr ss) F Cs Bs (spR ss) (arR dr ss) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f fd ps hs hsp
    rcases progR_decl hs.1 with ⟨hm, rfl⟩ | ⟨s, hsm, rfl, rfl⟩
    · obtain ⟨d', -, hd', hn, b, tys, hd⟩ := h.decl fd hm
      rw [hs.1] at hd'; cases hd'
      exact .inl ⟨b, hd.val, _, _, _, _, _, _, _, _, hd.own⟩
    · obtain ⟨t, n, rfl⟩ := spR_none (h.sem s hsm).1 hsp
      refine .inr fun k vs w hvs hc => ?_
      obtain ⟨-, hw⟩ := callDecl_sem_inv (h.sem _ hsm).1 hc
      have hok := (h.sem _ hsm).2
      simp only [skOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      simp only [semF] at hw
      split at hw
      · split at hw
        · cases hw
          exact .ctor _ _ hok.1.1.1 rfl rfl fun o ho => hvs o (List.mem_cons_of_mem _ ho)
        · cases hw
      · cases hw
  · intro g hg
    obtain ⟨h1, h2, -, -⟩ := h.clo g hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h1
    obtain ⟨d', -, hd', hn, b, tys, hdr⟩ := h.decl d hd
    have hs : SigT (progR dr ss) d.name d' tys .obj := ⟨hd', ⟨b, hdr.val⟩, hdr.htys, hdr.res⟩
    have har : (progR dr ss).arity? d.name = some (arR dr ss d.name) := by
      simp [arR, IProg.arity?, hd']
    refine ⟨by rw [← hn]; exact hdr.sp, ⟨d', tys, hs⟩, har, fun fd ps hs' => ?_⟩
    obtain rfl := sigT_unique hs hs'
    have := mapM_rtyOf_length _ _ hdr.htys
    simp only [Array.length_toList] at this
    simp [arR, IProg.arity?, hd', this]
  · intro f hf ps rt hs n vs w hw
    have hfn := h.prim f hf
    exact primRes_num hfn (callDecl_prim hs.1 (by simp [progR, hfn]) hw)
  · refine ⟨fun f n M hsp k vs w hw => ?_, fun f t n hsp => ?_⟩
    · obtain ⟨hm, rfl⟩ := spR_reset hsp
      obtain ⟨-, hw⟩ := callDecl_sem_inv (h.sem _ hm).1 hw
      simp only [semF] at hw
      split at hw
      · split at hw
        · rename_i ci os sc _ hn; cases hw; exact ⟨rfl, ci, os, sc, rfl, hn⟩
        · cases hw
      · cases hw
    · obtain ⟨hm, rfl⟩ := spR_reuse hsp
      have hok := (h.sem _ hm).2
      simp only [skOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      refine ⟨hok.1.1, fun k v us w hw => ?_⟩
      obtain ⟨-, hw⟩ := callDecl_sem_inv (h.sem _ hm).1 hw
      simp only [semF] at hw
      cases hw; rfl

end PureVeir.Proof.RcMain.Live.Reu
