module

public import PureVeir.Proof.Gate.TextDir
public import PureVeir.Proof.DirApply.FrontS
public import PureVeir.Proof.Gate.TextProg
public import PureVeir.Proof.RcRet.Knot
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all PureVeir.Compiler.ArrMain
import all Lean.Compiler.LCNF.Basic

/-!
# The tables of the two routes pass the checks of the text

`tableR_text`: the table of the route without arrays, `tableA_text`: the one with arrays. The premises are the check of the
counted program, the success of the emitter, a jump for every join point (`JU`) and, with tagged words, that no declaration
has the symbol of a builtin with a form on them (`natN`). `natS` is the last condition on the source.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.Uniq PureVeir.Proof
open PureVeir.Proof.Loop
open PureVeir.Proof.RcLink (fnTyB sgRt)
open PureVeir.Proof.RcMain.Live.Reu (Sk skName skFn skArity semDecl sigT_sem progR progR_decl FragR tableR tableR_fst namesR compCR
  compBR arR DeclR OSyn)
open PureVeir.Proof.RcMain.ArrF (arrMem progO progG xsA progX_mem sigT_x)
open PureVeir.Proof.RcMain.Free.Reu.ArrS (FragA tableA tableA_fst namesA compCA compBA DeclA xsA_cases)

variable {on lp : Bool} {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
  {Cs Bs : List Name} {t : List (ByteArray × MFunc)} {ap : MFunc}

/-! ## The names -/

theorem natN_clo (s : String) : natN on (s ++ "._clo") := fun _ g hg e => by
  have h1 := List.all_eq_true.1 tagPrims_ok g hg
  have h2 : "._clo".toList.isSuffixOf (s ++ "._clo").toList = true := by
    rw [String.toList_append, List.isSuffixOf_iff_suffix]; exact List.suffix_append _ _
  rw [e, h2] at h1; simp at h1

theorem natN_sk (s : Sk) : natN on (skFn s).name := fun _ g hg e => by
  have h1 := List.all_eq_true.1 tagPrims_ok g hg
  have h2 : rtSym (skFn s).name = true := by rw [skFn_name]; exact rtSym_rt (rtName_sk s)
  rw [e, h2] at h1; simp at h1

theorem skFn_sig (s : Sk) : (skFn s).params = List.replicate (skArity s) .ptr ∧ (skFn s).ret = .ptr := by
  cases s <;> exact ⟨rfl, rfl⟩

theorem prim_fin {f : Name} (hf : f ∈ natPrimsC) : ∃ fn, primLit f = some fn ∧
    finB ⟨sgE false, false, fun _ => false⟩ fn = true ∧ oneB fn = true ∧ fn.name = mangle (nameStr f) := by
  have h := List.all_eq_true.1 prims_fin f hf
  split at h
  · rename_i fn he
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨fn, he, h.1.1, h.1.2, h.2⟩
  · cases h

theorem arr_fin {fn : MFunc} (hf : fn ∈ ArrFn.exclFn :: BytFn.exclFn :: arrMem.map (·.code)) :
    finB ⟨sgE true, false, fun _ => false⟩ fn = true ∧ oneB fn = true := by
  have h := List.all_eq_true.1 arrs_fin fn hf
  rwa [Bool.and_eq_true] at h

theorem arr_sig {e : MemCall} (he : e ∈ arrMem) : e.code.name = mangle (nameStr e.name) ∧
    e.code.params = List.replicate e.ps.length .ptr ∧ e.code.ret = .ptr := by
  have h := List.all_eq_true.1 arrs_name e he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem objs_mty : ∀ {ts : List RTy}, (∀ t ∈ ts, t = .obj) → ts.map RTy.mty = List.replicate ts.length .ptr
  | [], _ => rfl
  | t :: ts, h => by
    rw [List.map_cons, objs_mty fun u hu => h u (List.mem_cons_of_mem _ hu), h t List.mem_cons_self]; rfl

theorem reps_mty (n : Nat) : (List.replicate n RTy.obj).map RTy.mty = List.replicate n .ptr := by
  rw [List.map_replicate]; rfl

/-! ## The parts that the routes share -/

/-- The signature of a builtin on numbers. -/
theorem TabS.prim (h : TabS ap on lp t) {Pg : IProg} {f : Name} (hf : f ∈ natPrimsC)
    (ht : (sym (mangle (nameStr f)), (primLit f).getD default) ∈ t) {ps : List RTy} {rt : RTy} (hs : PrimSig Pg f ps rt) :
    mangle (nameStr f) ≠ "pg_dec" ∧ tS on lp t (mangle (nameStr f)) = some (ps.map RTy.mty, rt.mty) := by
  obtain ⟨fn, h1, -, -, h2⟩ := prim_fin hf
  rw [h1] at ht
  obtain ⟨h3, h4⟩ := RcRet.natPrim_sig hf hs.2.2 h1
  have h5 := h.look ht
  have h6 := (h.names _ ht).1
  dsimp only [Option.getD_some] at h5 h6
  rw [h2] at h5 h6
  exact ⟨fun e => h6 (by rw [e]; decide), by rw [h5, h3, h4]⟩

/-- The signatures of the runtime functions. -/
theorem TabS.sok (h : TabS ap on lp t) {Pg : IProg}
    (hsig : ∀ f fd ps rt, SigT Pg f fd ps rt → mangle (nameStr f) ≠ "pg_dec" ∧
      tS on lp t (mangle (nameStr f)) = some (ps.map RTy.mty, rt.mty))
    (hB : ∀ f ∈ Bs, f ∈ natPrimsC ∧ (sym (mangle (nameStr f)), (primLit f).getD default) ∈ t) : SOK (tS on lp t) Pg Bs where
  alloc := tS_rt sgRt_vals.2.2
  app := by have h1 := h.look h.app; dsimp only at h1; rwa [h.apN, h.apS.1, h.apS.2] at h1
  inc := tS_rt sgRt_vals.1
  dec := tS_rt sgRt_vals.2.1
  sig := hsig
  prim f hf _ _ hs := h.prim (hB f hf).1 (hB f hf).2 hs

/-- A compiled declaration has the types of its signature. -/
theorem comp_sig {Q : IProg} {d : Decl .impure} {ts : List RTy} {fn : MFunc} {ms : ModState}
    (hts : d.params.toList.mapM (fun p => rtyOf p.type) = .ok ts) (ho : ∀ t ∈ ts, t = .obj) (hr : rtyOf d.type = .ok .obj)
    (hc : Compiler.compileDecl Q {} d false = .ok (fn, ms)) :
    fn.name = mangle (nameStr d.name) ∧ fn.params = List.replicate d.params.size .ptr ∧ fn.ret = .ptr ∧
      fn.params = ts.map RTy.mty := by
  have h1 := compileDecl_params hts hc
  have hlt : ts.length = d.params.size := by have := mapM_rtyOf_length _ _ hts; simpa using this
  exact ⟨compileDecl_name hc, by rw [h1, objs_mty ho, hlt], compileDecl_ret hr hc, h1⟩

/-- A text `cl s n` for the function of a closure of `s` with `n` parameters. -/
structure CloOK (cl : String → Nat → MFunc) : Prop where
  name : ∀ s n, (cl s n).name = s ++ "._clo"
  ty : ∀ {S : String → Option (List MTy × MTy)} {s : String} {n : Nat}, s ≠ "pg_dec" → s ++ "._clo" ≠ "pg_dec" →
    S s = some (List.replicate n .ptr, .ptr) → TyF S (cl s n) ∧ InlF (cl s n)
  self : ∀ s n, NoSelf (cl s n)
  sig : ∀ s n, ∃ m, (cl s n).params = List.replicate m .ptr ∧ (cl s n).ret = .ptr

theorem cloLit_ok : CloOK cloLitN := ⟨fun _ _ => rfl, clo_ok, fun _ _ => clo_noSelf, fun _ _ => ⟨1, rfl, rfl⟩⟩

theorem cloD_ok {p : Nat → Nat} (hp : ∀ k, p3 k ≤ p k) : CloOK (Dir.cloD p) := by
  have hl : ∀ n, (cloArgs n).length = n := fun n => by rw [cloArgs_eq]; simp
  refine ⟨Dir.cloD_name p, fun h1 h2 h3 => ?_, fun s n => ?_, fun s n => ?_⟩ <;> unfold Dir.cloD <;> split
  · exact dirClo_ok h1 h2 h3
  · exact clo_ok h1 h2 h3
  · exact dirClo_noSelf
  · exact clo_noSelf
  · refine ⟨p n, dirPs_ptr (fun a ha => ?_) ?_, rfl⟩
    · rw [cloArgs_eq] at ha
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha; rfl
    · rw [hl]; exact Nat.le_trans (Nat.le_max_right 3 n) (hp n)
  · exact ⟨1, rfl, rfl⟩

/-- The function of a closure. -/
theorem TabS.clo (h : TabS ap on lp t) {cl : String → Nat → MFunc} (hc : CloOK cl) {s : String} {n : Nat} (hn : s ∉ rcNames)
    (hS : tS on lp t s = some (List.replicate n .ptr, .ptr)) : EntK ap (tS on lp t) on t (cl s n) := by
  obtain ⟨h1, h2⟩ := hc.ty (fun e => hn (by rw [e]; decide)) (fun e => clo_fix s (by rw [e]; decide)) hS
  obtain ⟨m, h3, h4⟩ := hc.sig s n
  exact .lit h1 h2 (hc.self s n) (by rw [hc.name]; exact natN_clo s) (.of_ptrs h3 h4)

/-- A function of reset or reuse. -/
theorem TabS.sk (h : TabS ap on lp t) {s : Sk} (hs : (skFn s).name ∉ rcNames) : EntK ap (tS on lp t) on t (skFn s) := by
  obtain ⟨h1, h2⟩ := sk_ok (S := tS on lp t) s (tS_rt sgRt_vals.1) (tS_rt sgRt_vals.2.1) (tS_rt sgRt_vals.2.2)
    fun e => hs (by rw [e]; decide)
  refine .lit h1 h2 (sk_noSelf s ?_) (natN_sk s) (.of_ptrs (skFn_sig s).1 (skFn_sig s).2)
  have h3 : ∀ x ∈ rcNames, (skFn s).name ≠ x := fun x hx e => hs (e ▸ hx)
  unfold sRt
  rw [ite_eq_right (h3 _ (by decide)), ite_eq_right (h3 _ (by decide)), ite_eq_right (h3 _ (by decide))]

theorem fin_keep {x : Bool} {fn : MFunc} (h : finB ⟨sgE x, false, fun _ => false⟩ fn = true ∧ oneB fn = true) :
    Keep on lp fn := (ent_fin (on := on) (lp := lp) h.1 h.2).2.1

theorem app_keep : Keep on lp applyRCLit := (ent_fin (on := on) (lp := lp) apply_fin rfl).2.1

/-- A text for `pg_apply_1`. -/
structure AppOK (on lp : Bool) (ap : MFunc) : Prop where
  ent : EntF on lp ap
  keep : Keep on lp ap
  sig : ap.name = "pg_apply_1" ∧ ap.params = [.ptr, .ptr] ∧ ap.ret = .ptr
  ty : ∀ cn : Nat → Bool, (∀ n, 3 ≤ n → cn n = true) → fnTyB ⟨sgRt, true, cn⟩ (finF on lp ap) = true

theorem appLit_ok : AppOK on lp applyRCLit := by
  obtain ⟨h1, h2, h3⟩ := ent_fin (on := on) (lp := lp) apply_fin rfl
  exact ⟨h1, h2, ⟨rfl, rfl, rfl⟩, fun cn _ => fnTyB_mono h3 (fun _ _ h => h) (fun h => h) fun _ h => by cases h⟩

theorem appDir_ok {p : Nat → Nat} (hp : ∀ k, p3 k ≤ p k) : AppOK on lp (applyDir p applyRCLit) := by
  obtain ⟨h1, h2, h3⟩ := applyDir_ok (on := on) (lp := lp) hp
  exact ⟨h1, h2, ⟨rfl, rfl, rfl⟩, h3⟩

/-- A builtin on numbers with three parameters or more has only pointers. -/
theorem prims_p3 : natPrimsC.all (fun f => match primLit f with
    | some fn => decide (fn.params.length < 3) || (decide (fn.params = List.replicate fn.params.length .ptr) && decide (fn.ret = .ptr))
    | none => false) = true := by decide +kernel

/-! ## The route without arrays -/

theorem compCR_some {d : Decl .impure} {fn : MFunc} (h : compCR dr ss d = some fn) :
    ∃ ms, Compiler.compileDecl (progR dr ss) {} d false = .ok (fn, ms) := by
  unfold compCR at h
  split at h
  · rename_i ms hc; cases h; exact ⟨ms, hc⟩
  · cases h

/-- The table of the route without arrays with the texts `cl` for the closures and `ap` for `pg_apply_1`. -/
def tableG (cl : String → Nat → MFunc) (ap : MFunc) (dr : List (Decl .impure)) (ss : List Sk) (Cs Bs : List Name) :
    List (ByteArray × MFunc) :=
  dr.map (fun d => (sym (mangle (nameStr d.name)), (compCR dr ss d).getD default)) ++
  (Cs.map (fun g => (sym (mangle (nameStr g) ++ "._clo"), cl (mangle (nameStr g)) (arR dr ss g))) ++
  ((sym "pg_apply_1", ap) ::
  (Bs.map (fun f => (sym (mangle (nameStr f)), (primLit f).getD default)) ++
  ss.map (fun s => (sym (mangle (nameStr (skName s))), skFn s)))))

theorem tableG_fst (cl : String → Nat → MFunc) (ap : MFunc) (dr : List (Decl .impure)) (ss : List Sk) (Cs Bs : List Name) :
    (tableG cl ap dr ss Cs Bs).map (·.1) = (namesR dr ss Cs Bs).map sym := by
  simp [tableG, namesR, Function.comp_def]

variable {cl : String → Nat → MFunc}

/-- **The table of the route without arrays passes the checks of the text**, for all texts of the closures and of
    `pg_apply_1` with the conditions `CloOK` and `AppOK`. -/
theorem tableG_text (hcl : CloOK cl) (hap : AppOK on lp ap) (h : FragR dr ss F Yv Cs Bs) (hn : (dr.map (·.name)).Nodup)
    (hC : compBR dr ss = true) (hJ : ∀ d ∈ dr, JU (bodyD d)) (hN : ∀ d ∈ dr, natN on (mangle (nameStr d.name))) :
    loopChk lp (tableG cl ap dr ss Cs Bs) = true ∧ rcOutL false on lp (tableG cl ap dr ss Cs Bs) = true := by
  have hD : ∀ d ∈ dr, (∃ b tys, DeclR dr ss F Yv Cs Bs d b tys) ∧ (progR dr ss).decl? d.name = some d ∧
      ∃ fn ms, compCR dr ss d = some fn ∧ Compiler.compileDecl (progR dr ss) {} d false = .ok (fn, ms) := by
    intro d hd
    obtain ⟨d', hd', h1, he, h2⟩ := h.decl d hd
    obtain rfl := RcBlink.inj_of_nodup_map hn hd' hd he
    obtain ⟨fn, hf⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hC d' hd)
    obtain ⟨ms, hc⟩ := compCR_some hf
    exact ⟨h2, h1, fn, ms, hf, hc⟩
  have mD : ∀ d ∈ dr, (sym (mangle (nameStr d.name)), (compCR dr ss d).getD default) ∈ tableG cl ap dr ss Cs Bs := fun d hd =>
    List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)
  have mA : (sym "pg_apply_1", ap) ∈ tableG cl ap dr ss Cs Bs :=
    List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
  have mB : ∀ f ∈ Bs, (sym (mangle (nameStr f)), (primLit f).getD default) ∈ tableG cl ap dr ss Cs Bs := fun f hf =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, rfl⟩))))
  have mS : ∀ s ∈ ss, (sym (mangle (nameStr (skName s))), skFn s) ∈ tableG cl ap dr ss Cs Bs := fun s hs =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩))))
  have cases : ∀ {P : ByteArray × MFunc → Prop},
      (∀ d ∈ dr, P (sym (mangle (nameStr d.name)), (compCR dr ss d).getD default)) →
      (∀ g ∈ Cs, P (sym (mangle (nameStr g) ++ "._clo"), cl (mangle (nameStr g)) (arR dr ss g))) →
      P (sym "pg_apply_1", ap) → (∀ f ∈ Bs, P (sym (mangle (nameStr f)), (primLit f).getD default)) →
      (∀ s ∈ ss, P (sym (mangle (nameStr (skName s))), skFn s)) → ∀ q ∈ tableG cl ap dr ss Cs Bs, P q := by
    intro P h1 h2 h3 h4 h5 q hq
    simp only [tableG, List.mem_append, List.mem_cons, List.mem_map] at hq
    rcases hq with ⟨d, hd, rfl⟩ | ⟨g, hg, rfl⟩ | rfl | ⟨f, hf, rfl⟩ | ⟨s, hs, rfl⟩
    · exact h1 d hd
    · exact h2 g hg
    · exact h3
    · exact h4 f hf
    · exact h5 s hs
  have hkey : ∀ q ∈ tableG cl ap dr ss Cs Bs, q.1 = sym q.2.name := by
    refine cases (fun d hd => ?_) (fun g _ => congrArg sym (hcl.name _ _).symm) (congrArg sym hap.sig.1.symm) (fun f hf => ?_)
      fun s _ => ?_
    · obtain ⟨-, -, fn, ms, h1, h2⟩ := hD d hd
      rw [h1]; exact congrArg sym (compileDecl_name h2).symm
    · obtain ⟨fn, h1, -, -, h2⟩ := prim_fin (h.prim f hf)
      rw [h1]; exact congrArg sym h2.symm
    · exact congrArg sym (skFn_name s).symm
  have hT : TabS ap on lp (tableG cl ap dr ss Cs Bs) := by
    refine ⟨?_, hkey, fun q hq => ?_, ?_, mA, hap.sig.2⟩
    · rw [tableG_fst]
      exact List.pairwise_map.2 (h.nodup.imp fun h1 h2 => h1 (sym_inj h2))
    · have h1 : q.1 ∈ (namesR dr ss Cs Bs).map sym := by rw [← tableG_fst cl ap]; exact List.mem_map_of_mem hq
      obtain ⟨s, hs, h2⟩ := List.mem_map.1 h1
      rw [hkey q hq] at h2
      exact sym_inj h2 ▸ h.names s hs
    · refine cases (fun d hd => ?_) (fun g _ => keep_id (by rw [hcl.name]; exact natN_clo _)) hap.keep (fun f hf => ?_)
        fun s _ => keep_id (natN_sk s)
      · obtain ⟨-, -, fn, ms, h1, h2⟩ := hD d hd
        rw [h1]; exact keep_id (by rw [show ((some fn).getD default).name = _ from compileDecl_name h2]; exact hN d hd)
      · obtain ⟨fn, h1, h2, h3, -⟩ := prim_fin (h.prim f hf)
        rw [h1]; exact fin_keep ⟨h2, h3⟩
  have lD : ∀ d ∈ dr, mangle (nameStr d.name) ∉ rcNames ∧
      tS on lp (tableG cl ap dr ss Cs Bs) (mangle (nameStr d.name)) = some (List.replicate d.params.size .ptr, .ptr) := by
    intro d hd
    obtain ⟨⟨b, tys, h0⟩, -, fn, ms, h1, h2⟩ := hD d hd
    obtain ⟨h3, h4, h5, -⟩ := comp_sig h0.htys h0.obj h0.res h2
    have h6 := mD d hd
    rw [h1] at h6
    have h7 := hT.look h6
    have h8 := (hT.names _ h6).1
    dsimp only [Option.getD_some] at h7 h8
    rw [h3] at h7 h8
    exact ⟨h8, by rw [h7, h4, h5]⟩
  have lS : ∀ s ∈ ss, (skFn s).name ∉ rcNames := fun s hs => (hT.names _ (mS s hs)).1
  have nd : ∀ {x : String}, x ∉ rcNames → x ≠ "pg_dec" := fun h e => h (by rw [e]; decide)
  have hK : SOK (tS on lp (tableG cl ap dr ss Cs Bs)) (progR dr ss) Bs := by
    refine hT.sok (fun f fd ps rt hs => ?_) fun f hf => ⟨h.prim f hf, mB f hf⟩
    rcases progR_decl hs.1 with ⟨hm, rfl⟩ | ⟨s, hsm, rfl, rfl⟩
    · obtain ⟨⟨b, tys, h0⟩, -, -⟩ := hD fd hm
      obtain ⟨-, -, h1, h2⟩ := hs
      rw [h0.htys] at h1; cases h1
      rw [h0.res] at h2; cases h2
      have hlt : ps.length = fd.params.size := by have := mapM_rtyOf_length _ _ h0.htys; simpa using this
      obtain ⟨h3, h4⟩ := lD fd hm
      exact ⟨nd h3, by rw [h4, objs_mty h0.obj, hlt]; rfl⟩
    · have h1 := sigT_sem (h.sem s hsm).1
      obtain rfl := sigT_unique hs h1
      have h2 := hs.2.2.2.symm.trans h1.2.2.2
      cases h2
      have h3 := hT.look (mS s hsm)
      dsimp only at h3
      rw [skFn_name, (skFn_sig s).1, (skFn_sig s).2] at h3
      have h4 := lS s hsm
      rw [skFn_name] at h4
      exact ⟨nd h4, by rw [h3, reps_mty]; rfl⟩
  have rp : ∀ {fn : MFunc} {n : Nat}, fn.params = List.replicate n .ptr → fn.ret = .ptr → 3 ≤ fn.params.length →
      fn.params = List.replicate fn.params.length .ptr ∧ fn.ret = .ptr := fun h1 h2 _ => by
    rw [h1, List.length_replicate]; exact ⟨rfl, h2⟩
  have hP : ∀ q ∈ tableG cl ap dr ss Cs Bs, 3 ≤ q.2.params.length →
      q.2.params = List.replicate q.2.params.length .ptr ∧ q.2.ret = .ptr := by
    refine cases (fun d hd => ?_) (fun g _ => ?_) (rp (n := 2) hap.sig.2.1 hap.sig.2.2) (fun f hf h3 => ?_)
      fun s _ => rp (skFn_sig s).1 (skFn_sig s).2
    · obtain ⟨⟨b, tys, h0⟩, -, fn, ms, h1, h2⟩ := hD d hd
      obtain ⟨-, h4, h5, -⟩ := comp_sig h0.htys h0.obj h0.res h2
      rw [h1]; exact rp h4 h5
    · obtain ⟨m, h1, h2⟩ := hcl.sig (mangle (nameStr g)) (arR dr ss g)
      exact rp h1 h2
    · have h1 := List.all_eq_true.1 prims_p3 f (h.prim f hf)
      split at h1
      · rename_i fn he
        dsimp only at h3 ⊢
        rw [he] at h3 ⊢
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
        exact h1.resolve_left (Nat.not_lt.2 h3)
      · cases h1
  refine hT.checks ⟨hap.ent, hap.ty _ (hT.ptrs hP)⟩
    (cases (fun d hd => ?_) (fun g hg => ?_) (.app rfl) (fun f hf => ?_) fun s hs => hT.sk (lS s hs))
  · obtain ⟨⟨b, tys, h0⟩, -, fn, ms, h1, h2⟩ := hD d hd
    have h3 := hJ d hd
    unfold bodyD at h3
    rw [h0.val] at h3
    obtain ⟨h4, h5, h6, M, h7⟩ := compileDecl_text hK (fun _ => rfl) h0.val h0.htys h0.obj h0.res h0.self h0.own h3 h2
    rw [h1]
    exact .gen M h7 (by rw [show ((some fn).getD default).name = _ from h4]; exact hN d hd) (.of_ptrs h5 h6)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (h.clo g hg).1
    obtain ⟨-, h1, -⟩ := hD d hd
    obtain ⟨h2, h3⟩ := lD d hd
    refine hT.clo hcl h2 ?_
    rw [h3]; simp [arR, IProg.arity?, h1]
  · obtain ⟨fn, h1, h2, h3, -⟩ := prim_fin (h.prim f hf)
    rw [h1]; exact .fin false h2 h3 fun h => by cases h

/-- **The table with closures in stack arrays.** -/
theorem tableR_text (h : FragR dr ss F Yv Cs Bs) (hn : (dr.map (·.name)).Nodup) (hC : compBR dr ss = true)
    (hJ : ∀ d ∈ dr, JU (bodyD d)) (hN : ∀ d ∈ dr, natN on (mangle (nameStr d.name))) :
    loopChk lp (tableR dr ss Cs Bs) = true ∧ rcOutL false on lp (tableR dr ss Cs Bs) = true :=
  tableG_text cloLit_ok appLit_ok h hn hC hJ hN

/-- **The table with calls of closures on registers.** -/
theorem tableRD_text {pd : Nat → Nat} (hp : ∀ k, p3 k ≤ pd k) (h : FragR dr ss F Yv Cs Bs) (hn : (dr.map (·.name)).Nodup)
    (hC : compBR dr ss = true) (hJ : ∀ d ∈ dr, JU (bodyD d)) (hN : ∀ d ∈ dr, natN on (mangle (nameStr d.name))) :
    loopChk lp (Free.Reu.tableRD pd dr ss Cs Bs) = true ∧ rcOutL false on lp (Free.Reu.tableRD pd dr ss Cs Bs) = true :=
  tableG_text (cloD_ok hp) (appDir_ok hp) h hn hC hJ hN

/-! ## The route with arrays -/

theorem compCA_some {d : Decl .impure} {fn : MFunc} (h : compCA dr ss d = some fn) :
    ∃ ms, Compiler.compileDecl (progG dr ss) {} d false = .ok (fn, ms) := by
  unfold compCA at h
  split at h
  · rename_i ms hc; cases h; exact ⟨ms, hc⟩
  · cases h

/-- **The table of the route with arrays passes the checks of the text.** -/
theorem tableA_text (h : FragA dr ss F Yv Cs Bs) (hn : (dr.map (·.name)).Nodup) (hC : compBA dr ss = true)
    (hJ : ∀ d ∈ dr, JU (bodyD d)) (hN : ∀ d ∈ dr, natN on (mangle (nameStr d.name))) :
    loopChk lp (tableA dr ss Cs Bs) = true ∧ rcOutL false on lp (tableA dr ss Cs Bs) = true := by
  have hD : ∀ d ∈ dr, (∃ b tys, DeclA dr ss F Yv Cs Bs d b tys) ∧ (progO dr ss).decl? d.name = some d ∧
      ∃ fn ms, compCA dr ss d = some fn ∧ Compiler.compileDecl (progG dr ss) {} d false = .ok (fn, ms) := by
    intro d hd
    obtain ⟨d', hd', h1, he, h2⟩ := h.decl d hd
    obtain rfl := RcBlink.inj_of_nodup_map hn hd' hd he
    obtain ⟨fn, hf⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hC d' hd)
    obtain ⟨ms, hc⟩ := compCA_some hf
    exact ⟨h2, h1, fn, ms, hf, hc⟩
  have cases : ∀ {P : ByteArray × MFunc → Prop},
      P (sym "pg_apply_1", applyRCLit) → P (sym "pg_arr_excl", ArrFn.exclFn) → P (sym "pg_bytes_excl", BytFn.exclFn) →
      (∀ d ∈ dr, P (sym (mangle (nameStr d.name)), (compCA dr ss d).getD default)) →
      (∀ g ∈ Cs, P (sym (mangle (nameStr g) ++ "._clo"), cloLitN (mangle (nameStr g)) (Free.Reu.ArrS.arA dr ss g))) →
      (∀ f ∈ Bs, P (sym (mangle (nameStr f)), (primLit f).getD default)) →
      (∀ s ∈ ss, P (sym (mangle (nameStr (skName s))), skFn s)) →
      (∀ e ∈ arrMem, P (sym (mangle (nameStr e.name)), e.code)) → ∀ q ∈ tableA dr ss Cs Bs, P q := by
    intro P h1 h2 h3 h4 h5 h6 h7 h8 q hq
    simp only [tableA, List.mem_append, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | rfl | rfl | ⟨d, hd, rfl⟩ | ⟨g, hg, rfl⟩ | ⟨f, hf, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨e, he, rfl⟩
    · exact h1
    · exact h2
    · exact h3
    · exact h4 d hd
    · exact h5 g hg
    · exact h6 f hf
    · exact h7 s hs
    · exact h8 e he
  have mem : ∀ {q : ByteArray × MFunc}, (q = (sym "pg_apply_1", applyRCLit) ∨ q = (sym "pg_arr_excl", ArrFn.exclFn) ∨
      q = (sym "pg_bytes_excl", BytFn.exclFn) ∨
      (∃ d ∈ dr, (sym (mangle (nameStr d.name)), (compCA dr ss d).getD default) = q) ∨
      (∃ g ∈ Cs, (sym (mangle (nameStr g) ++ "._clo"), cloLitN (mangle (nameStr g)) (Free.Reu.ArrS.arA dr ss g)) = q) ∨
      (∃ f ∈ Bs, (sym (mangle (nameStr f)), (primLit f).getD default) = q) ∨
      (∃ s ∈ ss, (sym (mangle (nameStr (skName s))), skFn s) = q) ∨
      ∃ e ∈ arrMem, (sym (mangle (nameStr e.name)), e.code) = q) → q ∈ tableA dr ss Cs Bs := fun hq => by
    simp only [tableA, List.mem_append, List.mem_cons, List.mem_map]; exact hq
  have mD : ∀ d ∈ dr, (sym (mangle (nameStr d.name)), (compCA dr ss d).getD default) ∈ tableA dr ss Cs Bs := fun d hd =>
    mem (.inr (.inr (.inr (.inl ⟨d, hd, rfl⟩))))
  have mA : (sym "pg_apply_1", applyRCLit) ∈ tableA dr ss Cs Bs := mem (.inl rfl)
  have mX : (sym "pg_arr_excl", ArrFn.exclFn) ∈ tableA dr ss Cs Bs ∧ (sym "pg_bytes_excl", BytFn.exclFn) ∈ tableA dr ss Cs Bs :=
    ⟨mem (.inr (.inl rfl)), mem (.inr (.inr (.inl rfl)))⟩
  have mB : ∀ f ∈ Bs, (sym (mangle (nameStr f)), (primLit f).getD default) ∈ tableA dr ss Cs Bs := fun f hf =>
    mem (.inr (.inr (.inr (.inr (.inr (.inl ⟨f, hf, rfl⟩))))))
  have mS : ∀ s ∈ ss, (sym (mangle (nameStr (skName s))), skFn s) ∈ tableA dr ss Cs Bs := fun s hs =>
    mem (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, hs, rfl⟩)))))))
  have mM : ∀ e ∈ arrMem, (sym (mangle (nameStr e.name)), e.code) ∈ tableA dr ss Cs Bs := fun e he =>
    mem (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨e, he, rfl⟩)))))))
  have f1 := arr_fin (fn := ArrFn.exclFn) List.mem_cons_self
  have f2 := arr_fin (fn := BytFn.exclFn) (List.mem_cons_of_mem _ List.mem_cons_self)
  have f3 : ∀ e ∈ arrMem, finB ⟨sgE true, false, fun _ => false⟩ e.code = true ∧ oneB e.code = true := fun e he =>
    arr_fin (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, he, rfl⟩)))
  have hkey : ∀ q ∈ tableA dr ss Cs Bs, q.1 = sym q.2.name := by
    refine cases rfl (by rw [excl_sig.1]) (by rw [excl_sig.2.1]) (fun d hd => ?_) (fun g _ => rfl) (fun f hf => ?_)
      (fun s _ => ?_) fun e he => ?_
    · obtain ⟨-, -, fn, ms, h1, h2⟩ := hD d hd
      rw [h1]; exact congrArg sym (compileDecl_name h2).symm
    · obtain ⟨fn, h1, -, -, h2⟩ := prim_fin (h.prim f hf)
      rw [h1]; exact congrArg sym h2.symm
    · exact congrArg sym (skFn_name s).symm
    · exact congrArg sym (arr_sig he).1.symm
  have hT : TabS applyRCLit on lp (tableA dr ss Cs Bs) := by
    refine ⟨?_, hkey, fun q hq => ?_, ?_, mA, rfl, rfl⟩
    · rw [tableA_fst]
      exact List.pairwise_map.2 (h.nodup.imp fun h1 h2 => h1 (sym_inj h2))
    · have h1 : q.1 ∈ (namesA dr ss Cs Bs).map sym := by rw [← tableA_fst]; exact List.mem_map_of_mem hq
      obtain ⟨s, hs, h2⟩ := List.mem_map.1 h1
      rw [hkey q hq] at h2
      exact sym_inj h2 ▸ h.names s hs
    · refine cases app_keep (fin_keep f1) (fin_keep f2) (fun d hd => ?_) (fun g _ => keep_id (natN_clo _)) (fun f hf => ?_)
        (fun s _ => keep_id (natN_sk s)) fun e he => fin_keep (f3 e he)
      · obtain ⟨-, -, fn, ms, h1, h2⟩ := hD d hd
        rw [h1]; exact keep_id (by rw [show ((some fn).getD default).name = _ from compileDecl_name h2]; exact hN d hd)
      · obtain ⟨fn, h1, h2, h3, -⟩ := prim_fin (h.prim f hf)
        rw [h1]; exact fin_keep ⟨h2, h3⟩
  have lD : ∀ d ∈ dr, mangle (nameStr d.name) ∉ rcNames ∧
      tS on lp (tableA dr ss Cs Bs) (mangle (nameStr d.name)) = some (List.replicate d.params.size .ptr, .ptr) := by
    intro d hd
    obtain ⟨⟨b, tys, h0⟩, -, fn, ms, h1, h2⟩ := hD d hd
    obtain ⟨h3, h4, h5, -⟩ := comp_sig h0.htys h0.obj h0.res h2
    have h6 := mD d hd
    rw [h1] at h6
    have h7 := hT.look h6
    have h8 := (hT.names _ h6).1
    dsimp only [Option.getD_some] at h7 h8
    rw [h3] at h7 h8
    exact ⟨h8, by rw [h7, h4, h5]⟩
  have lS : ∀ s ∈ ss, (skFn s).name ∉ rcNames := fun s hs => (hT.names _ (mS s hs)).1
  have nd : ∀ {x : String}, x ∉ rcNames → x ≠ "pg_dec" := fun h e => h (by rw [e]; decide)
  have hK : SOK (tS on lp (tableA dr ss Cs Bs)) (progO dr ss) Bs := by
    refine hT.sok (fun f fd ps rt hs => ?_) fun f hf => ⟨h.prim f hf, mB f hf⟩
    rcases progX_mem hs.1 with ⟨hm, rfl⟩ | ⟨x, hx, rfl, rfl⟩
    · obtain ⟨⟨b, tys, h0⟩, -, -⟩ := hD fd hm
      obtain ⟨-, -, h1, h2⟩ := hs
      rw [h0.htys] at h1; cases h1
      rw [h0.res] at h2; cases h2
      have hlt : ps.length = fd.params.size := by have := mapM_rtyOf_length _ _ h0.htys; simpa using this
      obtain ⟨h3, h4⟩ := lD fd hm
      exact ⟨nd h3, by rw [h4, objs_mty h0.obj, hlt]; rfl⟩
    · rcases xsA_cases hx with ⟨s, hsm, rfl⟩ | ⟨e, he, rfl⟩
      · have h1 := sigT_x ((h.sk s hsm).1 ArrF.arrO)
        obtain rfl := sigT_unique hs h1
        have h2 := hs.2.2.2.symm.trans h1.2.2.2
        cases h2
        have h3 := hT.look (mS s hsm)
        dsimp only at h3
        rw [skFn_name, (skFn_sig s).1, (skFn_sig s).2] at h3
        have h4 := lS s hsm
        rw [skFn_name] at h4
        exact ⟨nd h4, by rw [reps_mty]; exact h3⟩
      · have h1 := sigT_x ((h.mem e he).1 ArrF.arrO)
        obtain rfl := sigT_unique hs h1
        have h2 := hs.2.2.2.symm.trans h1.2.2.2
        cases h2
        have h3 := hT.look (mM e he)
        have h4 := (hT.names _ (mM e he)).1
        dsimp only at h3 h4
        rw [(arr_sig he).1] at h4
        rw [(arr_sig he).1, (arr_sig he).2.1, (arr_sig he).2.2] at h3
        exact ⟨nd h4, by rw [reps_mty]; exact h3⟩
  obtain ⟨a1, -, a2⟩ := ent_fin (on := on) (lp := lp) apply_fin rfl
  refine hT.checks ⟨a1, fnTyB_mono a2 (fun _ _ h => h) (fun h => h) fun _ h => by cases h⟩ (cases (.app rfl) (.fin true f1.1 f1.2 fun _ => mX) (.fin true f2.1 f2.2 fun _ => mX) (fun d hd => ?_)
    (fun g hg => ?_) (fun f hf => ?_) (fun s hs => hT.sk (lS s hs)) fun e he => .fin true (f3 e he).1 (f3 e he).2 fun _ => mX)
  · obtain ⟨⟨b, tys, h0⟩, -, fn, ms, h1, h2⟩ := hD d hd
    have h3 := hJ d hd
    unfold bodyD at h3
    rw [h0.val] at h3
    obtain ⟨h4, h5, h6, M, h7⟩ := compileDecl_text hK h.phi.decl h0.val h0.htys h0.obj h0.res h0.self h0.own h3 h2
    rw [h1]
    exact .gen M h7 (by rw [show ((some fn).getD default).name = _ from h4]; exact hN d hd) (.of_ptrs h5 h6)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (h.clo g hg).1
    obtain ⟨-, h1, -⟩ := hD d hd
    obtain ⟨h2, h3⟩ := lD d hd
    refine hT.clo cloLit_ok h2 ?_
    rw [h3]; simp [Free.Reu.ArrS.arA, IProg.arity?, h1]
  · obtain ⟨fn, h1, h2, h3, -⟩ := prim_fin (h.prim f hf)
    rw [h1]; exact .fin false h2 h3 fun h => by cases h

/-! ## For a program of the class -/

open PureVeir.Proof.RcRlink (Kd cntOf cntGate_sound)
open PureVeir.Proof.ArrFront (cntOfA csA bsA)

variable {e : FVarId} {root : Name} {ds : List (Decl .impure)} {K : Kd} {Es : List MemCall}

/-- **The condition of the tagged words**: with the flag, the program has no declaration of its own with the symbol of
    one of the nine builtins `natTagPrims` (`Nat.add`, `Nat.sub`, `Nat.decEq`, …). Such a declaration would be replaced by the
    builtin. -/
def natS (on : Bool) (root : Name) (ds : List (Decl .impure)) : Bool :=
  !on || (keep (reachD root ds) ds).all fun d => natTagPrims.all fun g => decide (sy g ≠ sy d.name)

theorem natS_src (hS : classX Es root ds = true) (h : natS on root ds = true) :
    ∀ d ∈ RcRlink.srcD e root (uqP ds), natN on (mangle (nameStr d.name)) := by
  intro d' hd' hon g hg
  subst hon
  unfold classX at hS
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hS
  have hn : (ds.map (·.name)).Nodup := hS.1.1.1.1.1.1.1.1
  rw [srcD_uq] at hd'
  obtain ⟨d, h2, rfl⟩ := List.mem_map.1 hd'
  obtain ⟨h3, h4⟩ := List.mem_filter.1 h2
  have hm : d ∈ keep (reachD root ds) ds :=
    List.mem_filter.2 ⟨h3, List.contains_iff_mem.2 (reachD_uq hn _ (List.contains_iff_mem.1 h4))⟩
  have h5 := List.all_eq_true.1 (List.all_eq_true.1 h d hm) g hg
  rw [outD_name]; exact of_decide_eq_true h5

theorem natN_names {dr Ds : List (Decl .impure)} (h : dr.map (·.name) = Ds.map (·.name))
    (hN : ∀ d ∈ Ds, natN on (mangle (nameStr d.name))) : ∀ d ∈ dr, natN on (mangle (nameStr d.name)) := by
  intro d hd
  have h1 : d.name ∈ Ds.map (·.name) := by rw [← h]; exact List.mem_map_of_mem hd
  obtain ⟨d', hd', h2⟩ := List.mem_map.1 h1
  rw [← h2]; exact hN d' hd'

/-- **The checks of the text hold for every program of the class** (the route without arrays), with closures in stack
    arrays or, by the flag `d`, on registers. -/
theorem classR_text (hp : K.projB = true) (hf : freshE e = true) (h : classR root ds = true) (hj : jarS root ds = true)
    (hN : natS on root ds = true) (d : Bool) (C : Compiled) :
    loopChk lp (tableSD d C root (cntOf e root (uqP ds) K)) = true ∧
      rcOutL false on lp (tableSD d C root (cntOf e root (uqP ds) K)) = true := by
  have hS : classS root ds = true := by unfold classR at h; exact (Bool.and_eq_true _ _ ▸ h).1
  have hC := classR_comp (e := e) hp hf h hj
  obtain ⟨-, h1, h2, h3⟩ := classS_sound (rrd := K.rrd) hf hS
  have hg := cntGate_sound (infer_accepts h1 hp h2 rfl h3)
  rw [cntOf_eq] at hC ⊢
  unfold tableSD
  split
  · exact tableRD_text (fun k => dirPad_le (dirBad C) k) (Live.Reu.rcFragR_sound hg.frag)
      (by rw [dr_names hp h1]; exact h1.nd) hC (h1.ju hp (classR_jumps h)) (natN_names (dr_names hp h1) (natS_src hS hN))
  · exact tableR_text (Live.Reu.rcFragR_sound hg.frag) (by rw [dr_names hp h1]; exact h1.nd) hC (h1.ju hp (classR_jumps h))
      (natN_names (dr_names hp h1) (natS_src hS hN))

/-- **The same for a program with arrays.** -/
theorem classA_text (hp : K.projB = true) (hf : freshE e = true) (h : classA root ds = true) (hj : jarS root ds = true)
    (hN : natS on root ds = true) :
    loopChk lp (tableA (cntOfA e root (uqP ds) K).dr (cntOfA e root (uqP ds) K).ss (csA root (uqP ds)) (bsA root (uqP ds))) = true ∧
      rcOutL false on lp (tableA (cntOfA e root (uqP ds) K).dr (cntOfA e root (uqP ds) K).ss (csA root (uqP ds))
        (bsA root (uqP ds))) = true := by
  have hC := classA_comp (e := e) hp hf h hj
  have hg := classA_frag (e := e) hp hf h
  obtain ⟨-, h1, -, -, h4, -⟩ := classA_sound (rrd := K.rrd) hf h
  have hX : classX arrMem root ds = true := by
    unfold classA at h; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1
  rw [cntOfA_eq] at hC hg ⊢
  exact tableA_text (Free.Reu.ArrS.rcFragA_sound hg) (by rw [dr_names hp h1]; exact h1.nd) hC (h1.ju hp h4)
    (natN_names (dr_names hp h1) (natS_src hX hN))

end PureVeir.Proof.RcMain.Gate
