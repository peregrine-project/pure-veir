module

public import PureVeir.Proof.Gate.StrFns
public import PureVeir.Proof.Gate.TextOk
public import PureVeir.Proof.Gate.EndStr
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all PureVeir.Compiler.StrSrc
import all PureVeir.Compiler.ArrUSize
import all PureVeir.Compiler.Uniq
import all PureVeir.Compiler.ArrMain
import all Lean.Compiler.LCNF.Basic
import all Lean.Expr
import all Init.Prelude
import all Init.Core
import all Init.Meta.Defs

/-!
# The class of source programs with strings, words, arrays and closures

`classT root ds` is a check of the source `ds`, before all passes: typed code (`declT`), names (`symT`), a main function without
parameters, and a size. **`classT_sound`**: for such a program all conditions of `class_str_start_text` hold for the program
after the passes. **`source_start_text`**: the end theorem for a program of the class; its only conditions on the program are
those of the source.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.Uniq
open PureVeir.Proof.RcMain.ArrF (arrMem)
open PureVeir.Proof.ArrFront (namesO)
open PureVeir.Proof.RcMain.Live.Reu

/-! ## The signatures of the source -/

/-- The number of parameters of a name that the source calls: a function of the program, a comparison, or a builtin whose operation
    after the passes is in `sgN`. -/
def sgT (ds : List (Decl .impure)) (f : Name) : Option Nat :=
  match ds.find? (·.name == f) with
  | some d => some d.params.size
  | none => if isCmpN f then some 2 else (sgN (uszRen (strRen false f))).bind fun q => if q.2 then none else some q.1

/-- The number of parameters of a name in a closure: a function of the program, or a builtin that the passes make a function. -/
def psT (ds : List (Decl .impure)) (f : Name) : Option Nat :=
  match ds.find? (·.name == f) with
  | some d => some d.params.size
  | none => (addT.find? (·.1 == uszRen (strRen true f))).map (·.2)

/-- **A typed declaration of the source**: parameters and result are objects or words, the code is typed, the alternatives of a
    `match` are distinct, a jump goes to a join point in scope with the right number of arguments, no constructor is `Array.mk` or
    `ByteArray.mk`, and no alternative has the tag 250. -/
def declT (ds : List (Decl .impure)) (d : Decl .impure) : Bool :=
  match d.value with
  | .code b => d.params.toList.all (fun p => wTy p.type) && wTy d.type && tyT (sgT ds) (psT ds) (tParams [] (declParams d)) b &&
      distC b && lblC [] b && sqB true b && arC .nil b && decide (d.params.size < 8190)
  | .extern _ => false

/-! ## The names -/

/-- The names of the program after the passes: those of the source, of the added functions and of the literals. -/
def namesT (K : List (Decl .impure)) (L : List String) : List Name :=
  K.map (·.name) ++ (strFns.map (·.1) ++ (L.map litN ++ uszFns.map (·.name)))

/-- The names of the builtins and of the array functions. -/
def fixN : List Name := (natPrimsC ++ arrMem.map (·.name)).eraseDups

/-- **The condition on the names**: the symbols of all functions differ from each other and from those of the runtime. -/
def symT (N : List Name) : Bool :=
  let L := N ++ fixN
  let S := L.map sy
  nodupS S && N.all (fun f => !rtSym (sy f)) && S.all (fun s => !fixSyms.contains s) &&
  N.all (fun g => let s := sy g ++ "._clo"; S.all fun t => decide (s ≠ t)) &&
  N.all (fun f => arrMem.all fun e => decide (f ≠ .str e.name "sem")) &&
  S.all (fun s => decide (s ≠ "pg_arr_excl") && decide (s ≠ "pg_bytes_excl")) &&
  N.all (fun f => !ArrF.opN f) && N.all fun f => natTagPrims.all fun g => decide (sy g ≠ sy f)

/-- **The size**: calls and closures, two for each constructor application, one for each string literal, two for each byte of
    a string literal, and a constant for the added functions. -/
def sizeT (K : List (Decl .impure)) (L : List String) : Nat :=
  (K.map fun d => szC (bodyD d)).sum + ((strFns.map fun e => e.2.2.cnt).sum +
    ((L.map fun s => 2 * s.toByteArray.data.toList.length + 2).sum + 100))

/-- The declarations of the source that `root` reaches. The functions that the passes supply, such as `Nat.repr`, are not
    followed: their code in the source is not used. -/
def srcKeep (root : Name) (ds : List (Decl .impure)) : List (Decl .impure) := keep (reachD root (strKeep ds)) (strKeep ds)

/-- **The class of source programs with strings.** A declaration that `root` does not reach needs only a name. -/
def classT (root : Name) (ds : List (Decl .impure)) : Bool :=
  let K := srcKeep root ds
  let L := litsD (strKeep ds)
  strOK ds && uszOK (strDs ds) && K.all (declT K) && symT (namesT (strKeep ds) L) &&
  K.any (fun d => decide (d.name = root) && decide (d.params.size = 0)) && decide (sizeT K L < 500000000000)

/-! ## The called names of typed code -/

theorem valTy_refs {P : IProg} {Bs : List Name} {Γ : TEnv} {v : LetValue .impure} {t : RTy} (h : valTy P Bs Γ v = some t) :
    ∀ f ∈ refV v, P.decl? f ≠ none ∨ f ∈ Bs := by
  intro f hf
  cases v with
  | fap g as _ =>
    obtain rfl := List.mem_singleton.1 hf
    by_cases hd : P.decl? f = none
    · right
      unfold valTy at h
      simp only [hd] at h
      split at h
      · split at h
        · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.2
        · cases h
      · cases h
    · exact .inl hd
  | pap g as _ =>
    obtain rfl := List.mem_singleton.1 hf
    left
    intro hd
    unfold valTy sigO at h
    simp only [hd] at h
    cases h
  | _ => cases hf

theorem tyB_refs {P : IProg} {Bs : List Name} : ∀ (c : Code .impure) (Γ : TEnv), tyB P Bs Γ c = true →
    ∀ f ∈ RCB.callees c, P.decl? f ≠ none ∨ f ∈ Bs := by
  refine code_ind (fun d k ih => ?_) (fun d k ih1 ih2 => ?_) (fun cs ih => ?_) (fun x i y k h ih => ?_)
    (fun x i off y ty k h ih => ?_) (fun x n cc pp k h ih => ?_) (fun x n cc pp o k h ih => ?_) fun c h => ?_
  · intro Γ h f hf
    rw [tyB] at h
    split at h
    · rename_i hv _
      rw [callees_let, List.mem_append] at hf
      rw [Bool.and_eq_true] at h
      exact hf.elim (valTy_refs hv f) (ih _ h.2 f)
    · cases h
  · obtain ⟨j, b, qs, t, v⟩ := d
    intro Γ h f hf
    rw [tyB] at h
    simp only [Bool.and_eq_true] at h
    rw [RCB.callees, List.mem_append] at hf
    exact hf.elim (ih1 _ h.1.2 f) (ih2 _ h.2 f)
  · obtain ⟨tn, t, x, ⟨l⟩⟩ := cs
    intro Γ h f hf
    rw [tyB, Bool.and_eq_true, tyAs] at h
    rw [callees_cases] at hf
    obtain ⟨a, ha, hf⟩ := List.mem_flatMap.1 hf
    exact ih a ha Γ ((tyAl_iff l).1 h.2 a ha) f hf
  · intro Γ h; simp [tyB] at h
  · intro Γ h; simp [tyB] at h
  · intro Γ h; simp [tyB] at h
  · intro Γ h; simp [tyB] at h
  · intro Γ _ f hf; rw [h.callees] at hf; cases hf

/-! ## Conditions on all declarations give the class -/

/-- What the class asks of the names of a program. -/
structure NamesFit (N : List Name) : Prop where
  nd : ((N ++ fixN).map sy).Nodup
  rt : ∀ f ∈ N, rtSym (sy f) = false
  fx : ∀ f ∈ N ++ fixN, fixSyms.contains (sy f) = false
  clo : ∀ g ∈ N, ∀ f ∈ N ++ fixN, sy g ++ "._clo" ≠ sy f
  sem : ∀ f ∈ N, ∀ e ∈ arrMem, f ≠ .str e.name "sem"
  ex : ∀ f ∈ N ++ fixN, sy f ≠ "pg_arr_excl" ∧ sy f ≠ "pg_bytes_excl"
  opq : ∀ f ∈ N, ArrF.opN f = false
  tag : ∀ f ∈ N, ∀ g ∈ natTagPrims, sy g ≠ sy f

theorem symT_ok {N : List Name} (h : symT N = true) : NamesFit N := by
  unfold symT at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.forall_mem_map] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨nodupS_sound h1, h2, h3, h4, h5, h6, h7, h8⟩

variable {D : List (Decl .impure)} {root : Name} {N : List Name}

theorem fix_prim {f : Name} (h : f ∈ natPrimsC) : f ∈ fixN := List.mem_eraseDups.2 (List.mem_append_left _ h)
theorem fix_arr {e : MemCall} (h : e ∈ arrMem) : e.name ∈ fixN :=
  List.mem_eraseDups.2 (List.mem_append_right _ (List.mem_map.2 ⟨e, h, rfl⟩))

theorem NamesFit.nodup (h : NamesFit N) : N.Nodup := (List.nodup_append.1 (nodup_of_map h.nd)).1
theorem NamesFit.disj (h : NamesFit N) {f : Name} (h1 : f ∈ N) (h2 : f ∈ fixN) : False :=
  (List.nodup_append.1 (nodup_of_map h.nd)).2.2 f h1 f h2 rfl

/-- The declarations of the program for the typing rules. -/
theorem tP_some (hn : (D.map (·.name)).Nodup) {d : Decl .impure} (hd : d ∈ D) : (tP arrMem D).decl? d.name = some d := by
  unfold tP; dsimp only; rw [progC_mem hn hd]
theorem tP_none {f : Name} (h : f ∉ D.map (·.name)) : (tP arrMem D).decl? f = (arrMem.find? (·.name == f)).map fun e => stD (exDecl e) := by
  unfold tP; dsimp only
  have : (progC D).decl? f = none := List.find?_eq_none.2 fun d hd e => h (List.mem_map.2 ⟨d, hd, beq_iff_eq.1 e⟩)
  rw [this]

/-- A larger program with other functions types the same code. -/
theorem valTy_mono {P P' : IProg} {Bs : List Name} (h1 : ∀ f d, P.decl? f = some d → P'.decl? f = some d)
    (h2 : ∀ f ∈ Bs, P.decl? f = none → P'.decl? f = none) {Γ : TEnv} {v : LetValue .impure} {t : RTy}
    (h : valTy P Bs Γ v = some t) : valTy P' Bs Γ v = some t := by
  have hs : ∀ f d, P.decl? f = some d → sigO P' f = sigO P f := fun f d hd => by unfold sigO; rw [hd, h1 f d hd]
  cases v with
  | fap f as _ =>
    cases hd : P.decl? f with
    | some d =>
      unfold valTy at h ⊢
      simp only [hd, h1 f d hd, hs f d hd] at h ⊢
      exact h
    | none =>
      have hB : f ∈ Bs := by
        unfold valTy at h
        simp only [hd] at h
        split at h
        · split at h
          · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.2
          · cases h
        · cases h
      unfold valTy at h ⊢
      simp only [hd, h2 f hB hd] at h ⊢
      exact h
  | pap f as _ =>
    cases hd : P.decl? f with
    | some d =>
      unfold valTy at h ⊢
      simp only [hs f d hd] at h ⊢
      exact h
    | none =>
      unfold valTy sigO at h
      simp only [hd] at h
      cases h
  | _ => exact h

theorem tyB_mono {P P' : IProg} {Bs : List Name} (h1 : ∀ f d, P.decl? f = some d → P'.decl? f = some d)
    (h2 : ∀ f ∈ Bs, P.decl? f = none → P'.decl? f = none) :
    ∀ (c : Code .impure) (Γ : TEnv), tyB P Bs Γ c = true → tyB P' Bs Γ c = true := by
  refine code_ind' (fun d k ih => ?_) (fun d k ih1 ih2 => ?_) (fun cs ih => ?_) (fun x n cc pp k h ih => ?_)
    (fun x n cc pp o k h ih => ?_) (fun j as Γ h => ?_) (fun x Γ h => ?_) fun c h => ?_
  · intro Γ h
    rw [tyB] at h ⊢
    split at h
    · rename_i hv ht
      rw [Bool.and_eq_true] at h
      rw [valTy_mono h1 h2 hv, ht]
      dsimp only
      rw [h.1, ih _ h.2]; rfl
    · cases h
  · obtain ⟨j, b, qs, t, v⟩ := d
    intro Γ h
    rw [tyB] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, ih1 _ h.1.2⟩, ih2 _ h.2⟩
  · obtain ⟨tn, t, x, ⟨l⟩⟩ := cs
    intro Γ h
    rw [tyB, Bool.and_eq_true, tyAs] at h ⊢
    exact ⟨h.1, (tyAl_iff l).2 fun a ha => ih a ha Γ ((tyAl_iff l).1 h.2 a ha)⟩
  · intro Γ h; simp [tyB] at h
  · intro Γ h; simp [tyB] at h
  · rw [tyB] at h ⊢; exact h
  · rw [tyB] at h ⊢; exact h
  · intro Γ h'
    cases c with
    | unreach t => rw [tyB]
    | _ => first | (cases h; done) | (simp [tyB] at h'; done)

/-- The sum over a part of a list. -/
theorem sum_sub {α : Type} {f : α → Nat} : ∀ {l l' : List α}, l.Nodup → (∀ a ∈ l, a ∈ l') → (l.map f).sum ≤ (l'.map f).sum
  | [], _, _, _ => Nat.zero_le _
  | a :: l, l', hn, h => by
    obtain ⟨s, t, rfl⟩ := List.append_of_mem (h a List.mem_cons_self)
    have := sum_sub (f := f) (l := l) (l' := s ++ t) (List.nodup_cons.1 hn).2 fun b hb => by
      rcases List.mem_append.1 (h b (List.mem_cons_of_mem _ hb)) with h1 | h1
      · exact List.mem_append_left _ h1
      · rcases List.mem_cons.1 h1 with rfl | h1
        · exact absurd hb (List.nodup_cons.1 hn).1
        · exact List.mem_append_right _ h1
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at this ⊢
    omega

/-- **The class from conditions on a part `D'` of the declarations** that has the main function and whose code calls only
    functions of the part. -/
theorem classA_of {D' : List (Decl .impure)} (hN : D.map (·.name) = N) (hs : NamesFit N) (hsub : ∀ d ∈ D', d ∈ D)
    (hn' : (D'.map (·.name)).Nodup)
    (hD : ∀ d ∈ D', ∃ n, DGd (tP arrMem D') (· ∈ D'.map (·.name)) n d) (hp : ∀ d ∈ D', d.params.size < 8190)
    (hr : ∃ d ∈ D', d.name = root ∧ d.params.size = 0) (hk : sizeP D' < 500000000000) :
    classA root D = true ∧ jarS root D = true := by
  have hn : (D.map (·.name)).Nodup := by rw [hN]; exact hs.nodup
  obtain ⟨c1, c2, c3⟩ := reachD_closed root hn
  have hnm : ∀ d ∈ D, d.name ∈ N := fun d hd => by rw [← hN]; exact List.mem_map.2 ⟨d, hd, rfl⟩
  have hnm' : ∀ f ∈ D'.map (·.name), f ∈ N := fun f hf => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hf; exact hnm d (hsub d hd)
  have hm1 : ∀ f d, (tP arrMem D').decl? f = some d → (tP arrMem D).decl? f = some d := fun f d hd => by
    by_cases hf : f ∈ D'.map (·.name)
    · obtain ⟨d', h', rfl⟩ := List.mem_map.1 hf
      rw [tP_some hn' h'] at hd
      rw [tP_some hn (hsub d' h')]; exact hd
    · rw [tP_none hf] at hd
      by_cases hf2 : f ∈ D.map (·.name)
      · obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.1 hd
        have h3 : e.name = f := beq_iff_eq.1 (List.find?_some (p := fun e : MemCall => e.name == f) he)
        exact (hs.disj (by rw [← hN]; exact hf2) (by rw [← h3]; exact fix_arr (List.mem_of_find?_eq_some he))).elim
      · rw [tP_none hf2]; exact hd
  have hm2 : ∀ f ∈ natPrimsC, (tP arrMem D').decl? f = none → (tP arrMem D).decl? f = none := fun f hf hd => by
    have h3 : f ∉ D.map (·.name) := fun h => hs.disj (by rw [← hN]; exact h) (fix_prim hf)
    have h4 : f ∉ D'.map (·.name) := fun h => hs.disj (hnm' f h) (fix_prim hf)
    rw [tP_none h4] at hd
    rw [tP_none h3]; exact hd
  have hcal : ∀ d ∈ D', ∀ f ∈ RCB.callees (bodyD d),
      f ∈ D'.map (·.name) ∨ f ∈ natPrimsC ∨ f ∈ arrMem.map (·.name) := fun d hd f hf => by
    obtain ⟨n, h⟩ := hD d hd
    obtain ⟨b, hv, hb⟩ := h.code
    unfold bodyD at hf; rw [hv] at hf
    rcases tyB_refs b _ hb.ty f hf with h1 | h1
    · by_cases hf' : f ∈ D'.map (·.name)
      · exact .inl hf'
      · rw [tP_none hf'] at h1
        cases h2 : arrMem.find? (·.name == f) with
        | none => rw [h2] at h1; exact absurd rfl h1
        | some e => exact .inr (.inr (List.mem_map.2 ⟨e, List.mem_of_find?_eq_some h2,
            beq_iff_eq.1 (List.find?_some (p := fun e : MemCall => e.name == f) h2)⟩))
    · exact .inr (.inl h1)
  have href : ∀ d ∈ D', ∀ f, f ∈ RCB.callees (bodyD d) → f ∈ refsN D d.name := fun d hd f hf => by
    obtain ⟨n, h⟩ := hD d hd
    obtain ⟨b, hv, -⟩ := h.code
    rw [refsN_of_nodup hn d (hsub d hd)]
    refine (mem_refsD_callees hv).2 ?_
    unfold bodyD at hf; rwa [hv] at hf
  -- A declaration with the name of a function of the part is one of the part.
  have hmem : ∀ d ∈ D, d.name ∈ D'.map (·.name) ∨ d.name ∈ natPrimsC ∨ d.name ∈ arrMem.map (·.name) → d ∈ D' := fun d hd h => by
    rcases h with h | h | h
    · obtain ⟨d', h', he⟩ := List.mem_map.1 h
      have h3 := progC_mem hn (hsub d' h')
      rw [he, progC_mem hn hd] at h3
      rw [Option.some.inj h3]; exact h'
    · exact (hs.disj (hnm d hd) (fix_prim h)).elim
    · obtain ⟨e, he, h3⟩ := List.mem_map.1 h
      exact (hs.disj (hnm d hd) (by rw [← h3]; exact fix_arr he)).elim
  have hreach : ∀ f ∈ reachD root D, f ∈ D'.map (·.name) ∨ f ∈ natPrimsC ∨ f ∈ arrMem.map (·.name) := by
    refine reachD_sound ?_ fun f hf g hg => ?_
    · obtain ⟨d, hd, rfl, -⟩ := hr; exact .inl (List.mem_map.2 ⟨d, hd, rfl⟩)
    · unfold refsN at hg
      split at hg
      · rename_i d hd
        obtain ⟨hd, he⟩ := progC_some hd
        have hd := hmem d hd (by rw [he]; exact hf)
        obtain ⟨n, h⟩ := hD d hd
        obtain ⟨b, hv, -⟩ := h.code
        refine hcal d hd g ?_
        unfold bodyD; rw [hv]
        exact (mem_refsD_callees hv).1 hg
      · cases hg
  have hkm : ∀ d ∈ keep (reachD root D) D, d ∈ D' ∧ d.name ∈ reachD root D := fun d hd => by
    have h1 := List.contains_iff_mem.1 (List.mem_filter.1 hd).2
    exact ⟨hmem d (List.mem_filter.1 hd).1 (hreach _ h1), h1⟩
  have hkN : ∀ d ∈ keep (reachD root D) D, d.name ∈ N := fun d hd => hnm d (List.mem_filter.1 hd).1
  have hbs : ∀ f ∈ bsX arrMem root D, f ∈ natPrimsC := fun f hf => by
    obtain ⟨h1, h2⟩ := mem_bsX.1 hf
    obtain ⟨h1, h3⟩ := List.mem_filter.1 h1
    rcases hreach f h1 with h | h | h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      rw [progC_mem hn (hsub d hd)] at h3; cases h3
    · exact h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      exact absurd rfl (h2 e he)
  have hL : ∀ f ∈ (keep (reachD root D) D).map (·.name) ++ (bsX arrMem root D ++ arrMem.map (·.name)), f ∈ N ++ fixN := fun f hf => by
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hf
      exact List.mem_append_left _ (hkN d hd)
    · refine List.mem_append_right _ ?_
      rcases List.mem_append.1 hf with hf | hf
      · exact fix_prim (hbs f hf)
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hf; exact fix_arr he
  have hLn : ((keep (reachD root D) D).map (·.name) ++ (bsX arrMem root D ++ arrMem.map (·.name))).Nodup := by
    refine List.nodup_append.2 ⟨(List.filter_sublist.map _).nodup hn, List.nodup_append.2 ⟨(c2.filter _).filter _, arrMem_nodup, ?_⟩, ?_⟩
    · intro a ha b hb e
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
      exact (mem_bsX.1 ha).2 x hx e
    · intro a ha b hb e
      subst e
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
      refine hs.disj (hkN d hd) ?_
      rcases List.mem_append.1 hb with hb | hb
      · exact fix_prim (hbs _ hb)
      · obtain ⟨x, hx, h⟩ := List.mem_map.1 hb
        rw [← h]; exact fix_arr hx
  have hinj := inj_of_nodup hs.nd
  have hclo : ∀ g ∈ cloN (keep (reachD root D) D), g ∈ N ∧ g ∈ reachD root D := fun g hg => by
    obtain ⟨d, hd, hg⟩ := List.mem_flatMap.1 hg
    obtain ⟨h1, h2⟩ := hkm d hd
    obtain ⟨n, h⟩ := hD d h1
    obtain ⟨b, hv, hb⟩ := h.code
    have hg' := hg
    unfold bodyD at hg'; rw [hv] at hg'
    exact ⟨hnm' g (hb.pap g hg'), c3 _ h2 g (href d h1 g (pap_callees g _ hg))⟩
  have hcode : ∀ d ∈ D', ∃ n b, d.value = .code b ∧ bodyD d = b ∧ DGd (tP arrMem D') (· ∈ D'.map (·.name)) n d ∧
      Gd (tP arrMem D') (· ∈ D'.map (·.name)) (tParams [] (declParams d)) [] .nil n b := fun d hd => by
    obtain ⟨n, h⟩ := hD d hd
    obtain ⟨b, hv, hb⟩ := h.code
    exact ⟨n, b, hv, by unfold bodyD; rw [hv], h, hb⟩
  constructor
  · unfold classA classX
    dsimp only
    rw [show ((bsOf (reachD root D) D).filter fun f => !(arrMem.any fun e => e.name == f)) = bsX arrMem root D from rfl]
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hbs⟩, fun d hd => ⟨⟨?_, ?_⟩, .inr (hp d (hkm d hd).1)⟩⟩, ?_⟩, ?_⟩, fun f hf => hs.fx f (hL f hf)⟩,
      fun g hg f hf => hs.clo g (hclo g hg).1 f (hL f hf)⟩, ?_⟩, fun g hg => ?_⟩, fun d hd => ?_⟩, fun d hd => ?_⟩, fun d hd e he => ?_⟩,
      fun f hf => hs.ex f (hL f hf)⟩
    · obtain ⟨n, b, hv, -, h, hb⟩ := hcode d (hkm d hd).1
      unfold tyD; rw [hv]
      dsimp only
      rw [h.par, h.res, tyB_mono hm1 hm2 _ _ hb.ty, hb.dist]; rfl
    · exact hs.rt _ (hkN d hd)
    · obtain ⟨d, hd, h1, h2⟩ := hr
      exact ⟨d, List.mem_filter.2 ⟨hsub d hd,List.contains_iff_mem.2 (by rw [h1]; exact c1)⟩, h1, h2⟩
    · exact nodupS_complete (nodup_map_on hLn fun a ha b hb => hinj a (hL a ha) b (hL b hb))
    · exact Nat.lt_of_le_of_lt (sum_sub (List.filter_sublist.nodup (nodup_of_map hn)) fun d hd => (hkm d hd).1) hk
    · obtain ⟨h1, h2⟩ := hclo g hg
      rw [← hN] at h1
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h1
      exact List.contains_iff_mem.2 (List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hd, List.contains_iff_mem.2 h2⟩, rfl⟩)
    · obtain ⟨n, b, -, hv, -, hb⟩ := hcode d (hkm d hd).1
      unfold lblD; rw [hv]; exact hb.lbl
    · obtain ⟨n, b, -, hv, -, hb⟩ := hcode d (hkm d hd).1
      rw [hv]; exact hb.sq
    · exact hs.sem _ (hkN d hd) e he
  · unfold jarS
    refine List.all_eq_true.2 fun d hd => ?_
    obtain ⟨n, b, -, hv, -, hb⟩ := hcode d (hkm d hd).1
    rw [hv]; exact hb.ar

/-! ## The program after the passes -/

variable {ds : List (Decl .impure)}

/-- A declaration of the source after the passes. -/
def outT (d : Decl .impure) : Decl .impure := apD (uszD (strD litCall d))

theorem outT_name (d : Decl .impure) : (outT d).name = d.name := by unfold outT; rw [apD_name]; rfl
theorem outT_size (d : Decl .impure) : (outT d).params.size = d.params.size := by
  unfold outT; rw [apD_params]; simp [uszD, strD]
theorem outT_ids (d : Decl .impure) : declParams (outT d) = declParams d := by
  unfold outT declParams; rw [apD_params]; simp [uszD, strD, uszP, strP, Function.comp_def]
theorem outT_val {d : Decl .impure} {b : Code .impure} (h : d.value = .code b) : (outT d).value = .code (cK b) := by
  have h1 : (uszD (strD litCall d)).value = .code (uszK (strK litCall b)) := by unfold uszD strD; dsimp only; rw [h]
  unfold outT apD; rw [h1]; rfl
theorem outT_type (d : Decl .impure) : (outT d).type = strT d.type := by
  have : (outT d).type = uszT (strT d.type) := by unfold outT apD; split <;> rfl
  rw [this, uszT_strT]
theorem outT_par {d : Decl .impure} (h : d.params.toList.all (fun p => wTy p.type) = true) :
    (outT d).params.toList.all (fun p => isObjTy p.type) = true := by
  rw [List.all_eq_true] at h ⊢
  intro p hp
  unfold outT at hp
  rw [apD_params] at hp
  simp only [uszD, strD, Array.toList_map, List.mem_map] at hp
  obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hp
  show isObjTy (uszT (strT p.type)) = true
  rw [uszT_strT]; exact h p hp

/-- The added function `e` after the passes. -/
def bdT (e : Name × Nat × Bd) : Decl .impure := apD (uszD (bdDecl e.1 e.2.1 e.2.2))
theorem bdT_name (e : Name × Nat × Bd) : (bdT e).name = e.1 := by unfold bdT; rw [apD_name]; rfl
theorem bdT_size (e : Name × Nat × Bd) : (bdT e).params.size = e.2.1 := by unfold bdT; rw [apD_params]; simp [uszD, bdDecl]

/-- The literal `s` as an added function. -/
def litE (s : String) : Name × Nat × Bd := (litN s, 0, .ret (Bd.lit (s.toByteArray.data.toList.map (·.toNat))))

/-- The program after the passes for the functions `K` of the source and the literals `L`. -/
def progT (K : List (Decl .impure)) (L : List String) : List (Decl .impure) :=
  K.map outT ++ (strFns.map bdT ++ (L.map (fun s => bdT (litE s)) ++ uszFns.map apD))

/-- **The program after the passes** has four parts. -/
theorem prog_parts (h1 : strOK ds = true) : apP (uszDs (strDs ds)) = progT (strKeep ds) (litsD (strKeep ds)) := by
  have hf : (strDs ds).filter (fun d => (srcPrims d.name).isNone) = strDs ds := by
    refine List.filter_eq_self.2 fun d hd => ?_
    have key : srcPrimsS d.name = none → (srcPrims d.name).isNone = true := fun h => by rw [(StrFront.srcS_none h).2]; rfl
    unfold strDs at hd
    rcases List.mem_append.1 hd with hd | hd
    · rcases List.mem_append.1 hd with hd | hd
      · obtain ⟨d', hm, rfl⟩ := List.mem_map.1 hd
        exact key (Option.isNone_iff_eq_none.1 (List.mem_filter.1 hm).2)
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
        exact key (StrFront.ok_name h1 (List.mem_append_left _ (List.mem_map.2 ⟨e, he, rfl⟩))).1
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hd
      exact key (StrFront.ok_name h1 (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩))).1
  unfold uszDs
  rw [hf]
  unfold apP strDs
  simp only [List.map_append, List.map_map, List.append_assoc]
  rfl

variable {K : List (Decl .impure)} {L : List String}

theorem prog_names : (progT K L).map (·.name) = namesT K L := by
  unfold namesT progT
  simp only [List.map_append, List.map_map]
  exact congr (congrArg _ (List.map_congr_left fun d _ => outT_name d))
    (congr (congrArg _ (List.map_congr_left fun e _ => bdT_name e))
      (congr (congrArg _ (List.map_congr_left fun s _ => bdT_name (litE s))) (List.map_congr_left fun d _ => apD_name d)))

/-! ## The signatures of the program -/

/-- A declaration with object parameters, an object result and code. -/
structure Sgd (d : Decl .impure) : Prop where
  par : d.params.toList.all (fun p => isObjTy p.type) = true
  res : isObjTy d.type = true
  code : ∃ b, d.value = .code b

theorem DGd.sgd {P : IProg} {Pp : Name → Prop} {n : Nat} {d : Decl .impure} (h : DGd P Pp n d) : Sgd d :=
  ⟨h.par, h.res, by obtain ⟨b, h, -⟩ := h.code; exact ⟨b, h⟩⟩

theorem mapM_obj : ∀ {ps : List (Param .impure)}, (∀ p ∈ ps, rtyOf p.type = .ok .obj) →
    ps.mapM (fun p => rtyOf p.type) = .ok (List.replicate ps.length .obj)
  | [], _ => rfl
  | p :: ps, h => by
    rw [List.mapM_cons, h p List.mem_cons_self, mapM_obj fun q hq => h q (List.mem_cons_of_mem _ hq)]; rfl

theorem Sgd.sig {P : IProg} {f : Name} {d : Decl .impure} (h : Sgd d) (hd : P.decl? f = some d) : sigO P f = some d.params.size := by
  obtain ⟨b, hv⟩ := h.code
  have h1 := mapM_obj fun p hp => isObjTy_sound (List.all_eq_true.1 h.par p hp)
  unfold sigO
  rw [hd]
  dsimp only
  rw [hv, h1, isObjTy_sound h.res]
  simp

theorem sgd_bd (e : Name × Nat × Bd) : Sgd (bdT e) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.all_eq_true]
    intro p hp
    unfold bdT at hp
    rw [apD_params] at hp
    simp only [uszD, bdDecl, List.map_toArray, List.mem_map, List.map_map] at hp
    obtain ⟨i, -, rfl⟩ := hp
    show isObjTy (uszT strTy) = true
    rw [uszT_tobj]; rfl
  · have : (bdT e).type = uszT strTy := by unfold bdT apD; split <;> rfl
    rw [this, uszT_tobj]; rfl
  · exact ⟨_, by unfold bdT apD uszD bdDecl; rfl⟩

theorem sgd_usz : ∀ d ∈ uszFns, Sgd (apD d) := by
  simp only [uszFns, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> exact ⟨rfl, rfl, _, rfl⟩

theorem declT_code {d : Decl .impure} (h : declT ds d = true) : ∃ b, d.value = .code b ∧
    d.params.toList.all (fun p => wTy p.type) = true ∧ wTy d.type = true ∧
    tyT (sgT ds) (psT ds) (tParams [] (declParams d)) b = true ∧ distC b = true ∧ lblC [] b = true ∧ sqB true b = true ∧
    arC .nil b = true ∧ d.params.size < 8190 := by
  unfold declT at h
  split at h
  · rename_i b hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    exact ⟨b, hv, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · cases h

theorem sgd_out {d : Decl .impure} (h : declT ds d = true) : Sgd (outT d) := by
  obtain ⟨b, hv, h1, h2, -⟩ := declT_code h
  exact ⟨outT_par h1, by rw [outT_type]; exact h2, _, outT_val hv⟩

/-- **The conditions on the part `K` of the source and the literals `L`**; `N`: the names of the whole program. -/
structure PartT (K : List (Decl .impure)) (L : List String) (N : List Name) : Prop where
  prim : ∀ d ∈ K, srcPrimsS d.name = none
  typ : ∀ d ∈ K, declT K d = true
  lits : ∀ s ∈ litsD K, s ∈ L
  nms : NamesFit N
  sub : (namesT K L).Sublist N
  size : sizeT K L < 500000000000

theorem outP_mem {d : Decl .impure} : d ∈ progT K L ↔ (∃ d0 ∈ K, outT d0 = d) ∨ (∃ e ∈ strFns, bdT e = d) ∨
    (∃ s ∈ L, bdT (litE s) = d) ∨ ∃ d0 ∈ uszFns, apD d0 = d := by
  unfold progT
  rw [List.mem_append, List.mem_append, List.mem_append, List.mem_map, List.mem_map, List.mem_map, List.mem_map]

section
variable (hC : PartT K L N)
include hC

theorem outP_nodup : ((progT K L).map (·.name)).Nodup := by rw [prog_names]; exact hC.sub.nodup hC.nms.nodup

theorem outP_sgd : ∀ d ∈ progT K L, Sgd d := fun d hd => by
  rcases outP_mem.1 hd with ⟨d, h, rfl⟩ | ⟨e, h, rfl⟩ | ⟨s, h, rfl⟩ | ⟨d, h, rfl⟩
  · exact sgd_out (hC.typ d h)
  · exact sgd_bd e
  · exact sgd_bd _
  · exact sgd_usz d h

/-- A declaration of the program has its signature. -/
theorem outP_sig {d : Decl .impure} (hd : d ∈ progT K L) :
    sigO (tP arrMem (progT K L)) d.name = some d.params.size := (outP_sgd hC d hd).sig (tP_some (outP_nodup hC) hd)

omit hC in
theorem addT_mem {e : Name × Nat} (he : e ∈ addT) : ∃ d ∈ progT K L, d.name = e.1 ∧ d.params.size = e.2 := by
  unfold addT at he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    exact ⟨bdT a, outP_mem.2 (.inr (.inl ⟨a, ha, rfl⟩)), bdT_name a, bdT_size a⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    exact ⟨apD d, outP_mem.2 (.inr (.inr (.inr ⟨d, hd, rfl⟩))), apD_name d, by rw [apD_params]⟩

/-- **The program has the names that the passes and the emitter supply.** -/
theorem outP_tgs : TgS (tP arrMem (progT K L)) := by
  have h4 := hC.nms
  have hN : ∀ f ∈ (progT K L).map (·.name), f ∈ N := fun f h => hC.sub.subset (by rw [← prog_names]; exact h)
  intro g n b hg
  unfold sgN at hg
  cases ha : addT.find? (·.1 == g) with
  | some e =>
    rw [ha] at hg
    cases hg
    obtain ⟨d, hd, h5, h6⟩ := addT_mem (K := K) (L := L) (List.mem_of_find?_eq_some ha)
    have h7 : e.1 = g := beq_iff_eq.1 (List.find?_some (p := fun e : Name × Nat => e.1 == g) ha)
    refine .inl ⟨rfl, ?_⟩
    rw [← h7, ← h5, ← h6]; exact outP_sig hC hd
  | none =>
    rw [ha] at hg
    dsimp only at hg
    cases he : arrMem.find? (·.name == g) with
    | some e =>
      rw [he] at hg
      cases hg
      have h7 : e.name = g := beq_iff_eq.1 (List.find?_some (p := fun e : MemCall => e.name == g) he)
      have h8 : g ∉ (progT K L).map (·.name) := fun h => by
        exact h4.disj (hN _ h) (by rw [← h7]; exact fix_arr (List.mem_of_find?_eq_some he))
      refine .inl ⟨rfl, ?_⟩
      have h9 := tP_none h8
      rw [he] at h9
      have hS : Sgd (stD (exDecl e)) := ⟨by
          rw [stD_params, List.all_eq_true]
          intro p hp; unfold isObjTy; rw [exDecl_par e p hp], by rw [stD_type]; rfl, stD_val _⟩
      rw [hS.sig h9, stD_params, exDecl_size]
    | none =>
      rw [he] at hg
      dsimp only at hg
      split at hg
      · rename_i hc
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        split at hg
        · rename_i ps rt hsg
          split at hg
          · rename_i hq
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
            have h8 : g ∉ (progT K L).map (·.name) := fun h => h4.disj (hN _ h) (fix_prim hc.1)
            have h9 := tP_none h8
            rw [he] at h9
            split at hg <;> cases hg <;> exact .inr ⟨h9, by rw [hsg, ← hq.1]; rfl, hq.2, hc.1, hc.2⟩
          · cases hg
        · cases hg
      · cases hg

/-- A function of the source keeps its name. -/
theorem keep_ren {f : Name} {d : Decl .impure} (h : K.find? (·.name == f) = some d) :
    isCmpN f = false ∧ ∀ box, uszRen (strRen box f) = f := by
  have h1 : srcPrimsS f = none := by
    have h2 := hC.prim d (List.mem_of_find?_eq_some h)
    rwa [beq_iff_eq.1 (List.find?_some (p := fun d : Decl .impure => d.name == f) h)] at h2
  letI := StrFront.bCtor
  letI := StrFront.kCtor
  have h2 := StrFront.srcT_none h1
  refine ⟨?_, fun box => ?_⟩
  · unfold isCmpN
    cases hc : cmpTab.find? (·.1 == f) with
    | none => rfl
    | some e =>
      obtain ⟨-, g, hg, -⟩ := StrFront.cmpTab_ok e (List.mem_of_find?_eq_some hc)
      rw [beq_iff_eq.1 (List.find?_some (p := fun e : Name × Name => e.1 == f) hc), h2] at hg; cases hg
  · rw [StrFront.strRen_self h2 box, ArrFront.USz.ren_self (StrFront.srcS_none h1).2]

omit hC in
theorem cmp_sg : ∀ f ∈ cmpNs, sgN (uszRen f) = some (2, true) ∧ sgN (uszRen (boxN f)) = some (2, false) := by decide +kernel

omit hC in
theorem lit_ren (s : String) : uszRen (litN s) = litN s := by
  unfold litN
  cases s.toByteArray.data.toList.map (·.toNat) with
  | nil => rfl
  | cons b bs => rfl

/-- **The names of the source are right after the passes.** -/
theorem outP_tg : Tg (tP arrMem (progT K L)) (· ∈ (progT K L).map (·.name)) (sgT K) (psT K) (· ∈ L) := by
  have hP := outP_tgs hC
  have decl : ∀ f d, K.find? (·.name == f) = some d →
      sigO (tP arrMem (progT K L)) f = some d.params.size ∧ f ∈ (progT K L).map (·.name) := fun f d hd => by
    have h5 := List.mem_of_find?_eq_some hd
    have h6 : d.name = f := beq_iff_eq.1 (List.find?_some (p := fun d : Decl .impure => d.name == f) hd)
    have h7 := (outP_mem (L := L)).2 (.inl ⟨d, h5, rfl⟩)
    have h8 := outP_sig hC h7
    rw [outT_name, outT_size, h6] at h8
    exact ⟨h8, List.mem_map.2 ⟨_, h7, by rw [outT_name]; exact h6⟩⟩
  refine ⟨fun f k hk box => ?_, fun f k hk => ?_, fun s hs => ?_⟩
  · unfold sgT at hk
    cases hd : K.find? (·.name == f) with
    | some d =>
      rw [hd] at hk; cases hk
      obtain ⟨h5, h6⟩ := keep_ren hC hd
      rw [h5, h6 box]
      exact .inl ⟨rfl, (decl f d hd).1⟩
    | none =>
      rw [hd] at hk
      dsimp only at hk
      by_cases hc : isCmpN f = true
      · rw [if_pos hc] at hk; cases hk
        rw [hc]
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hc
        have hr : ∀ box, strRen box f = if box then boxN e.2 else e.2 := fun box => by unfold strRen; rw [he]
        have hm : e.2 ∈ cmpNs := by
          letI := StrFront.bCtor
          letI := StrFront.kCtor
          exact (StrFront.cmpTab_ok e (List.mem_of_find?_eq_some he)).1
        obtain ⟨h5, h6⟩ := cmp_sg _ hm
        rw [hr]
        cases box with
        | true => exact hP _ _ _ h6
        | false => exact hP _ _ _ h5
      · rw [if_neg hc] at hk
        have hc := Bool.eq_false_iff.2 hc
        have hr : strRen box f = strRen false f := by
          unfold strRen
          have : cmpTab.find? (·.1 == f) = none := by simpa [isCmpN] using hc
          rw [this]
        rw [hc, hr]
        obtain ⟨⟨n, b⟩, h5, h6⟩ := Option.bind_eq_some_iff.1 hk
        cases b with
        | true => cases h6
        | false => cases h6; exact hP _ _ _ h5
  · unfold psT at hk
    cases hd : K.find? (·.name == f) with
    | some d =>
      rw [hd] at hk; cases hk
      rw [(keep_ren hC hd).2 true]
      exact decl f d hd
    | none =>
      rw [hd] at hk
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hk
      obtain ⟨d, h5, h6, h7⟩ := addT_mem (K := K) (L := L) (List.mem_of_find?_eq_some he)
      have h8 : e.1 = uszRen (strRen true f) := beq_iff_eq.1 (List.find?_some (p := fun e : Name × Nat => e.1 == uszRen (strRen true f)) he)
      rw [← h8, ← h6, ← h7]
      exact ⟨outP_sig hC h5, List.mem_map.2 ⟨d, h5, rfl⟩⟩
  · rw [lit_ren]
    refine .inl ⟨rfl, ?_⟩
    have h5 := outP_sig hC (outP_mem.2 (.inr (.inr (.inl ⟨s, hs, rfl⟩))))
    rw [bdT_name, bdT_size] at h5
    exact h5

/-! ## The declarations of the program -/

theorem user_gd {d : Decl .impure} (hd : d ∈ K) :
    DGd (tP arrMem (progT K L)) (· ∈ (progT K L).map (·.name)) (szC (bodyD d)) (outT d) := by
  obtain ⟨b, hv, h1, h2, a1, a2, a3, a4, a5, -⟩ := declT_code (hC.typ d hd)
  refine ⟨outT_par h1, by rw [outT_type]; exact h2, _, outT_val hv, ?_⟩
  rw [outT_ids, show bodyD d = b by unfold bodyD; rw [hv]]
  refine gd_cK (outP_tg hC) b (tParams [] (declParams d)) _ [] .nil (fun x t hx => .inl ?_) ⟨a1, a2, a3, a4, a5, fun s hs => ?_⟩
  · rw [tParams_find] at hx ⊢
    split at hx
    · rename_i hm; rw [if_pos hm]
    · cases hx
  · refine hC.lits s ?_
    unfold litsD
    rw [List.mem_eraseDups, List.mem_flatMap]
    exact ⟨d, hd, by rw [hv]; exact hs⟩

theorem lit_gd {s : String} (hs : s ∈ L) :
    DGd (tP arrMem (progT K L)) (· ∈ (progT K L).map (·.name)) (2 * s.toByteArray.data.toList.length + 2) (bdT (litE s)) := by
  have h6 := hC.size
  have hl : 2 * s.toByteArray.data.toList.length + 2 ≤ sizeT K L := by
    unfold sizeT
    have := nat_le_sum_of_mem (List.mem_map.2 ⟨s, hs, rfl⟩ :
      2 * s.toByteArray.data.toList.length + 2 ∈ L.map fun s => 2 * s.toByteArray.data.toList.length + 2)
    omega
  have hb : bdOK 0 (.ret (Bd.lit (s.toByteArray.data.toList.map (·.toNat)))) = true := by
    refine lit_bdOK _ (fun b hb => ?_) (by rw [List.length_map]; omega)
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hb
    exact u.toNat_lt
  have := gd_bdDecl (Pp := (· ∈ (progT K L).map (·.name))) (outP_tgs hC) (f := litN s) hb
  rw [lit_cnt, List.length_map] at this
  exact this

omit hC in
theorem sizeP_part {α : Type} {P : IProg} {Pp : Name → Prop} {F : α → Decl .impure} {g : α → Nat} {l : List α}
    (h : ∀ a ∈ l, DGd P Pp (g a) (F a)) : sizeP (l.map F) ≤ (l.map g).sum := by
  unfold sizeP
  rw [List.map_map]
  refine sum_map_le fun a ha => ?_
  obtain ⟨b, hv, hb⟩ := (h a ha).code
  show (workC (bodyD (F a))).length ≤ _
  unfold bodyD; rw [hv]; exact hb.work

end

theorem litsD_sub {A B : List (Decl .impure)} (h : ∀ d ∈ A, d ∈ B) : ∀ s ∈ litsD A, s ∈ litsD B := fun s hs => by
  unfold litsD at hs ⊢
  rw [List.mem_eraseDups, List.mem_flatMap] at hs ⊢
  obtain ⟨d, hd, hs⟩ := hs
  exact ⟨d, h d hd, hs⟩

/-- **A program of the class meets all conditions of the end theorem after the passes.** -/
theorem classT_sound (h : classT root ds = true) (on : Bool) : classA root (apP (uszDs (strDs ds))) = true ∧
    namesO (uszDs (strDs ds)) = true ∧ jarS root (apP (uszDs (strDs ds))) = true ∧
    natS on root (apP (uszDs (strDs ds))) = true ∧ strOK ds = true ∧ uszOK (strDs ds) = true ∧ srcPrimsS root = none := by
  unfold classT at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have h4 := symT_ok h4
  have hsK : (srcKeep root ds).Sublist (strKeep ds) := List.filter_sublist
  have hpK : ∀ d ∈ srcKeep root ds, srcPrimsS d.name = none := fun d hd =>
    Option.isNone_iff_eq_none.1 (List.mem_filter.1 (hsK.subset hd)).2
  have hC : PartT (srcKeep root ds) (litsD (strKeep ds)) (namesT (strKeep ds) (litsD (strKeep ds))) :=
    ⟨hpK, h3, litsD_sub fun d hd => hsK.subset hd, h4, (hsK.map _).append (.refl _), h6⟩
  have hN : (apP (uszDs (strDs ds))).map (·.name) = namesT (strKeep ds) (litsD (strKeep ds)) := by rw [prog_parts h1, prog_names]
  have hsD : (progT (srcKeep root ds) (litsD (strKeep ds))).Sublist (apP (uszDs (strDs ds))) := by
    rw [prog_parts h1]; exact (hsK.map _).append (.refl _)
  have hP := outP_tgs hC
  have hfn := fun e (he : e ∈ strFns) => gd_bdDecl (Pp := (· ∈ (progT (srcKeep root ds) (litsD (strKeep ds))).map (·.name)))
    hP (f := e.1) (fns_bdOK e he)
  have hus := gd_usz (Pp := (· ∈ (progT (srcKeep root ds) (litsD (strKeep ds))).map (·.name))) hP
  have ar : ∀ e ∈ addT, e.2 < 8190 := by decide +kernel
  have hA := classA_of (root := root) hN h4 (fun d hd => hsD.subset hd) (outP_nodup hC) (fun d hd => ?_) (fun d hd => ?_) ?_ ?_
  · refine ⟨hA.1, ?_, hA.2, ?_, h1, h2, ?_⟩
    · have : namesO (apP (uszDs (strDs ds))) = true := by
        unfold namesO
        refine List.all_eq_true.2 fun d hd => ?_
        rw [h4.opq _ (by rw [← hN]; exact List.mem_map.2 ⟨d, hd, rfl⟩)]; rfl
      unfold namesO apP at this
      rw [List.all_map] at this
      unfold namesO
      simpa [Function.comp_def, apD_name] using this
    · unfold natS
      rw [Bool.or_eq_true]
      refine .inr (List.all_eq_true.2 fun d hd => List.all_eq_true.2 fun g hg => decide_eq_true ?_)
      exact h4.tag _ (by rw [← hN]; exact List.mem_map.2 ⟨d, (List.mem_filter.1 hd).1, rfl⟩) g hg
    · obtain ⟨d, hd, rfl, -⟩ := h5
      exact hpK d hd
  · rcases outP_mem.1 hd with ⟨d, h, rfl⟩ | ⟨e, h, rfl⟩ | ⟨s, h, rfl⟩ | ⟨d, h, rfl⟩
    · exact ⟨_, user_gd hC h⟩
    · exact ⟨_, hfn e h⟩
    · exact ⟨_, lit_gd hC h⟩
    · exact ⟨_, hus d h⟩
  · rcases outP_mem.1 hd with ⟨d, h, rfl⟩ | ⟨e, h, rfl⟩ | ⟨s, h, rfl⟩ | ⟨d, h, rfl⟩
    · obtain ⟨_, -, -, -, -, -, -, -, -, h⟩ := declT_code (h3 d h)
      rw [outT_size]; exact h
    · rw [bdT_size]
      exact ar (e.1, e.2.1) (List.mem_append_left _ (List.mem_map.2 ⟨e, h, rfl⟩))
    · rw [bdT_size]; exact (by decide : (0 : Nat) < 8190)
    · rw [apD_params]
      exact ar (d.name, d.params.size) (List.mem_append_right _ (List.mem_map.2 ⟨d, h, rfl⟩))
  · obtain ⟨d, hd, h7, h8⟩ := h5
    exact ⟨outT d, outP_mem.2 (.inl ⟨d, hd, rfl⟩), by rw [outT_name]; exact h7, by rw [outT_size]; exact h8⟩
  · refine Nat.lt_of_le_of_lt ?_ h6
    have app : ∀ A B : List (Decl .impure), sizeP (A ++ B) = sizeP A + sizeP B := fun A B => by
      unfold sizeP; rw [List.map_append, List.sum_append]
    have e1 := sizeP_part fun d hd => user_gd hC (d := d) hd
    have e2 := sizeP_part (F := bdT) (g := fun e => e.2.2.cnt) hfn
    have e3 := sizeP_part (F := fun s => bdT (litE s)) fun s hs => lit_gd hC (s := s) hs
    have e4 := Nat.le_trans (sizeP_part hus) (by decide : (uszFns.map fun _ => 20).sum ≤ 100)
    unfold progT
    rw [app, app, app]
    exact Nat.add_le_add e1 (Nat.add_le_add e2 (Nat.add_le_add e3 e4))

end PureVeir.Proof.RcMain.Gate
