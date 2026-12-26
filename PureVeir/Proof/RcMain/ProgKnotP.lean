module

public import PureVeir.Proof.RcMain.SrcP
public import PureVeir.Proof.RcMain.PrimKnot
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# The counted knot of a program with builtins, join points and closures, from its evaluation

* `letT`, `dsynB`: the fragment `DSynP` as a computed check, with soundness (`dsynB_sound`).
* `callDecl_rcProg_linkP`, `applyVal_rcProg_linkP`: calls and applications in the pass's output
  return what they return before the pass.
* `callSpecC_knot_evalP`: **every declaration of a program of the fragment satisfies `CallSpecC` at
  every level of the counted knot**, with the budget `costF P` of its evaluation and the
  precondition "the call returns, on values of the fragment". No derivation is a hypothesis.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

variable {Cs Bs : List Name} {ar : Name → Nat} {Pg : IProg} {io : FVarId → Bool}
  {pf : Name → Option (List Bool)}

/-! ## The computed check -/

/-- The variables of an argument list without erased arguments. -/
def argsF : List (Arg .impure) → Option (List FVarId)
  | [] => some []
  | .fvar x :: as => (argsF as).map (x :: ·)
  | _ :: _ => none

theorem argsF_sound : ∀ {as : List (Arg .impure)} {xs : List FVarId}, argsF as = some xs →
    as = xs.map Arg.fvar
  | [], xs, h => by simp only [argsF, Option.some.injEq] at h; subst h; rfl
  | .fvar x :: as, xs, h => by
    simp only [argsF, Option.map_eq_some_iff] at h
    obtain ⟨ys, hy, rfl⟩ := h
    rw [argsF_sound hy]; rfl
  | .erased :: _, _, h => by simp [argsF] at h
  | .type .. :: _, _, h => by simp [argsF] at h

/-- A declaration with code, object parameters and an object result: its number of parameters. -/
def sigO (Pg : IProg) (f : Name) : Option Nat :=
  match Pg.decl? f with
  | some fd =>
    match fd.value, fd.params.toList.mapM (fun p => rtyOf p.type), rtyOf fd.type with
    | .code _, .ok ps, .ok .obj => if ps.all (fun t => decide (t = .obj)) then some ps.length else none
    | _, _, _ => none
  | none => none

theorem sigO_sound {f : Name} {n : Nat} (h : sigO Pg f = some n) :
    ∃ fd ps, SigT Pg f fd ps .obj ∧ (∀ t ∈ ps, t = .obj) ∧ ps.length = n := by
  unfold sigO at h
  split at h
  · rename_i fd hd
    split at h
    · rename_i b ps hv hps hr
      split at h
      · rename_i hall
        cases h
        exact ⟨fd, ps, ⟨hd, ⟨b, hv⟩, hps, hr⟩, by simpa using hall, rfl⟩
      · cases h
    · cases h
  · cases h

/-- The type of a `let` value of the fragment (`LetOK`), if it is one. -/
def letT (Pg : IProg) (pf : Name → Option (List Bool)) (Cs Bs : List Name) (Γ : TEnv) :
    LetValue .impure → Option RTy
  | .oproj _ x _ => if Γ.find x = some .obj then some .obj else none
  | .ctor ci args _ =>
    match argsF args.toList with
    | some xs =>
      if xs.all (fun x => decide (Γ.find x = some .obj)) && xs.length == ci.size &&
          decide (ci.cidx < 245) && decide (ci.size < 256) && ci.usize == 0 && ci.ssize == 0
      then some .obj else none
    | none => none
  | .erased => some .obj
  | .lit l =>
    match l with
    | .nat n => if n < 2 ^ 63 then some .obj else none
    | l => (litUInt l).map fun p => .u p.2
  | .fap f args _ =>
    match argsF args.toList with
    | some xs =>
      match Pg.decl? f with
      | some _ =>
        match sigO Pg f, pf f with
        | some n, some fl =>
          if xs.all (fun x => decide (Γ.find x = some .obj)) && xs.length == n && fl.all id
          then some .obj else none
        | _, _ => none
      | none =>
        match builtinSig f, pf f with
        | some (ps, rt), none =>
          if decide (0 < args.size) && decide (xs.map Γ.find = ps.map some) && decide (f ∈ Bs) &&
              decide (f ∈ specPrims)
          then some rt else none
        | _, _ => none
    | none => none
  | .pap g args _ =>
    match argsF args.toList, sigO Pg g with
    | some xs, some n =>
      if xs.all (fun x => decide (Γ.find x = some .obj)) && decide (g ∈ Cs) && decide (xs.length < n)
      then some .obj else none
    | _, _ => none
  | .fvar h args =>
    match args.toList with
    | [.fvar x] => if Γ.find h = some .obj ∧ Γ.find x = some .obj then some .obj else none
    | _ => none
  | _ => none

theorem all_find {Γ : TEnv} {xs : List FVarId}
    (h : (xs.all fun x => decide (Γ.find x = some .obj)) = true) : ∀ x ∈ xs, Γ.find x = some .obj := by
  simpa using h

theorem letT_sound {Γ : TEnv} {v : LetValue .impure} {t : RTy}
    (h : letT Pg pf Cs Bs Γ v = some t) : LetOK Pg pf Cs Bs Γ v t := by
  cases v with
  | oproj i x =>
    simp only [letT] at h
    split at h
    · cases h; exact .oproj i x ‹_›
    · cases h
  | ctor ci args =>
    simp only [letT] at h
    split at h
    · rename_i xs hxs
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
        have ha := argsF_sound hxs
        by_cases h0 : ci.size = 0
        · have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst this
          exact .ctor0 ci args ha h0 h5 h6 h3
        · exact .ctor ci args xs ha (all_find h1) h2 h3 h4 (by omega) h5 h6
      · cases h
    · cases h
  | erased => simp only [letT] at h; cases h; exact .erased
  | lit l =>
    simp only [letT] at h
    split at h
    · split at h
      · cases h; exact .lit _ ‹_›
      · cases h
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
      exact .slit _ p.1 p.2 hp
  | fap f args =>
    simp only [letT] at h
    split at h
    · rename_i xs hxs
      have ha := argsF_sound hxs
      split at h
      · split at h
        · rename_i n fl hs hf
          split at h
          · rename_i hc
            cases h
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨fd, ps, hsig, hps, hn⟩ := sigO_sound hs
            exact .call f args xs fd ps fl ha (all_find hc.1.1) hsig hps (by omega) hf (by simpa using hc.2)
          · cases h
        · cases h
      · rename_i hd
        split at h
        · rename_i ps rt hb hf
          split at h
          · rename_i hc
            cases h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            exact .prim f args xs ps _ ha hc.1.1.1 hc.1.1.2 hc.1.2 ⟨hd, hc.2, hb⟩ hf
          · cases h
        · cases h
    · cases h
  | pap g args =>
    simp only [letT] at h
    split at h
    · rename_i xs n hxs hs
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨fd, ps, hsig, hps, hn⟩ := sigO_sound hs
        exact .pap g args xs fd ps (argsF_sound hxs) (all_find hc.1.1) hc.1.2 hsig (by omega)
      · cases h
    · cases h
  | fvar g args =>
    simp only [letT] at h
    split at h
    · rename_i x hx
      split at h
      · rename_i hc
        cases h
        have : args = #[.fvar x] := by
          apply Array.toList_inj.1; rw [hx]
        subst this
        exact .app g x hc.1 hc.2
      · cases h
    · cases h
  | _ => simp [letT] at h

/-- The tags of the alternatives are below `m`. -/
def tagsB (m : Nat) (as : List (Alt .impure)) : Bool :=
  as.all fun a => match ctorTag? a with
    | some k => decide (k < m)
    | none => true

theorem tagsB_sound {m : Nat} {as : Array (Alt .impure)} (h : tagsB m as.toList = true) :
    ∀ (j k : Nat), (as[j]?.bind ctorTag?) = some k → k < m := by
  intro j k hj
  obtain ⟨a, ha, hk⟩ := Option.bind_eq_some_iff.1 hj
  have := List.all_eq_true.1 h a (by simpa using Array.mem_of_getElem? ha)
  rw [hk] at this
  simpa using this

/-- The variables are distinct. -/
def nodupB : List FVarId → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs

theorem nodupB_sound : ∀ {xs : List FVarId}, nodupB xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.2 ⟨by simpa using h.1, nodupB_sound h.2⟩

/-- **The fragment `DSynP` as a computed check.** -/
def dsynB (Pg : IProg) (io : FVarId → Bool) (pf : Name → Option (List Bool)) (Cs Bs : List Name) :
    TEnv → Code .impure → Bool
  | Γ, .return x => decide (Γ.find x = some .obj)
  | Γ, .let d k =>
    match letT Pg pf Cs Bs Γ d.value, rtyOf d.type with
    | some t, .ok t' => decide (t = t') && decide (Γ.find d.fvarId = none) && (io d.fvarId == (t == .obj)) &&
        dsynB Pg io pf Cs Bs ((d.fvarId, t) :: Γ) k
    | _, _ => false
  | Γ, .cases cs =>
    (match Γ.find cs.discr with
      | some .obj => tagsB (2 ^ 64) cs.alts.toList
      | some (.u w) => tagsB (2 ^ w) cs.alts.toList
      | none => false) &&
    cs.alts.attach.toList.all fun ⟨a, _⟩ => dsynB Pg io pf Cs Bs Γ a.getCode
  | Γ, .jp d k =>
    (match d.params.toList.mapM (fun p => rtyOf p.type) with
      | .ok ps => ps.all (fun t => decide (t = .obj))
      | .error _ => false) &&
    nodupB (jpParams d) && (jpParams d).all io &&
    (jpParams d).all (fun p => decide (Γ.find p = none)) && decide (Γ.find d.fvarId = none) &&
    usesJ d.fvarId k && dsynB Pg io pf Cs Bs (tParams Γ (jpParams d)) d.value &&
    dsynB Pg io pf Cs Bs Γ k
  | Γ, .jmp _ args =>
    match argsF args.toList with
    | some xs => xs.all fun x => decide (Γ.find x = some .obj)
    | none => false
  | _, .unreach _ => false
  | _, _ => false
termination_by _ c => sizeOf c
decreasing_by
  · simp_wf; omega
  · rename_i hm
    have := Array.sizeOf_lt_of_mem hm; have := Alt.sizeOf_getCode_lt a
    have := Cases.sizeOf_alts_lt cs; simp_wf; omega
  · simp_wf; cases d; simp [FunDecl.value]; omega
  · simp_wf; omega

theorem dsynB_sound : ∀ (Γ : TEnv) (c : Code .impure), dsynB Pg io pf Cs Bs Γ c = true →
    DSynP Pg io pf Cs Bs Γ c
  | Γ, .return x, h => by rw [dsynB] at h; exact .ret Γ x (by simpa using h)
  | Γ, .let d k, h => by
    rw [dsynB] at h
    split at h
    · rename_i t t' ht ht'
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      subst h1
      exact .let Γ d k t (letT_sound ht) ht' h2 h3 (dsynB_sound _ k h4)
    · cases h
  | Γ, .cases cs, h => by
    rw [dsynB] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hall : ∀ a ∈ cs.alts.toList, DSynP Pg io pf Cs Bs Γ a.getCode := fun a ha =>
      dsynB_sound Γ a.getCode (List.all_eq_true.1 h2 ⟨a, by simpa using ha⟩ (by simpa using ha))
    split at h1
    · exact .casesO Γ cs ‹_› (tagsB_sound h1) hall
    · exact .casesS Γ cs _ ‹_› (tagsB_sound h1) hall
    · cases h1
  | Γ, .jp d k, h => by
    rw [dsynB] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    split at h1
    · rename_i ps hps
      exact .jp Γ d k ps hps (by simpa using h1) (nodupB_sound h2) (by simpa using h3) (by simpa using h4) h5 h6
        (dsynB_sound _ d.value h7) (dsynB_sound Γ k h8)
    · cases h1
  | Γ, .jmp j args, h => by
    rw [dsynB] at h
    split at h
    · rename_i xs hxs; exact .jmp Γ j args xs (argsF_sound hxs) (all_find h)
    · cases h
  | Γ, .unreach _, h => by rw [dsynB] at h; cases h
  | Γ, .uset .., h => by simp [dsynB] at h
  | Γ, .sset .., h => by simp [dsynB] at h
  | Γ, .inc .., h => by simp [dsynB] at h
  | Γ, .dec .., h => by simp [dsynB] at h
  | Γ, .oset .., h => by simp [dsynB] at h
  | Γ, .setTag .., h => by simp [dsynB] at h
  | Γ, .del .., h => by simp [dsynB] at h
  | Γ, .fun .., h => by simp [dsynB] at h
termination_by _ c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf; omega)
    | (simp_wf; cases d; simp [FunDecl.value]; omega)
    | (have hm : a ∈ cs.alts := by simpa using ha
       have := Array.sizeOf_lt_of_mem hm; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)

/-! ## Code of the fragment has no `inc` and `dec` -/

theorem eraseRC_dsynP {Γ : TEnv} {c : Code .impure} (h : DSynP Pg io pf Cs Bs Γ c) :
    RC.eraseRC c = c := by
  induction h with
  | ret Γ x => exact RCPass.eraseRC_return x
  | «let» Γ d k t _ _ _ _ _ ih => rw [RCPass.eraseRC_let, ih]
  | casesO Γ cs _ _ _ ih | casesS Γ cs w _ _ _ ih =>
    rw [RCPass.eraseRC_cases_eq]
    have e : (cs.alts.attach.map fun ⟨a, _⟩ => RC.altWith a (RC.eraseRC a.getCode)) = cs.alts := by
      apply Array.ext
      · simp
      · intro i h1 h2
        have hm : cs.alts[i] ∈ cs.alts.toList := by simp
        simp only [Array.getElem_map, Array.getElem_attach]
        rw [ih _ hm]
        cases cs.alts[i] <;> rfl
    rw [e]; cases cs; rfl
  | jp Γ d k ps _ _ _ _ _ _ _ _ _ ihb ihk =>
    rw [RCPass.eraseRC_jp, ihb, ihk]; cases d; rfl
  | jmp Γ j args => exact RCPass.eraseRC_jmp j args

/-! ## Through the pass -/

theorem eraseVal_cvalP {v : IVal} (h : CValP Cs ar v) : RCPass.eraseVal v = v := by
  induction h with
  | ctor ci objs sc _ _ ih => simp only [RCPass.eraseVal, eraseVals_id ih]
  | num n => rfl
  | pap f us _ _ _ ih => simp only [RCPass.eraseVal, eraseVals_id ih]
  | erased => rfl

theorem eq_of_eraseVal_cvalP {u : IVal} (h : CValP Cs ar u) :
    ∀ {w : IVal}, RCPass.eraseVal w = u → w = u := by
  induction h with
  | ctor ci objs sc _ _ ih =>
    intro w hw
    cases w with
    | ctor i os sc' =>
      simp only [RCPass.eraseVal, IVal.ctor.injEq] at hw
      obtain ⟨rfl, hos, rfl⟩ := hw
      rw [eqs_of_eraseVals ih hos]
    | _ => simp [RCPass.eraseVal] at hw
  | num n => intro w hw; cases w <;> simp [RCPass.eraseVal] at hw ⊢; exact hw
  | pap f us _ _ _ ih =>
    intro w hw
    cases w with
    | pap g vs =>
      simp only [RCPass.eraseVal, IVal.pap.injEq] at hw
      obtain ⟨rfl, hvs⟩ := hw
      rw [eqs_of_eraseVals ih hvs]
    | _ => simp [RCPass.eraseVal] at hw
  | erased => intro w hw; cases w <;> simp [RCPass.eraseVal] at hw ⊢

theorem callDecl_rcProg_linkP {P : IProg} (hP : RCPass.PrimErase P) (hno : RCPass.NoRC P)
    {n : Nat} {f : Name} {vs : List IVal} {w : IVal} (hvs : ∀ v ∈ vs, CValP Cs ar v)
    (hres : ∀ n w, callDecl P n f vs = .ok w → CValP Cs ar w)
    (h : callDecl (RC.rcProg P true) n f vs = .ok w) : callDecl P n f vs = .ok w := by
  have hE := (RCPass.erase_aux (RC.rcProg P true) ⟨hP.prims⟩ n).2.2.1 f vs w h
  rw [eraseProg_rcProg_init, RCPass.eraseProg_of_noRC hno,
    eraseVals_id fun v hv => eraseVal_cvalP (hvs v hv)] at hE
  have e : w = RCPass.eraseVal w := eq_of_eraseVal_cvalP (hres _ _ hE) rfl
  rw [← e] at hE
  exact hE

theorem applyVal_rcProg_linkP {P : IProg} (hP : RCPass.PrimErase P) (hno : RCPass.NoRC P)
    {n : Nat} {v x w : IVal} (hv : CValP Cs ar v) (hx : CValP Cs ar x)
    (hres : ∀ n w, applyVal P n v [x] = .ok w → CValP Cs ar w)
    (h : applyVal (RC.rcProg P true) n v [x] = .ok w) : applyVal P n v [x] = .ok w := by
  have hE := (RCPass.erase_aux (RC.rcProg P true) ⟨hP.prims⟩ n).2.2.2 v [x] w h
  rw [eraseProg_rcProg_init, RCPass.eraseProg_of_noRC hno, eraseVal_cvalP hv,
    eraseVals_id fun u hu => by simp only [List.mem_singleton] at hu; subst hu; exact eraseVal_cvalP hx]
    at hE
  have e : w = RCPass.eraseVal w := eq_of_eraseVal_cvalP (hres _ _ hE) rfl
  rw [← e] at hE
  exact hE

/-! ## The knot of the program -/

/-- The facts of a declaration `g` of the source program `P` for the knot: its signature and body
    (computed: `dsynB`), its compilation run and its entry in the knot's table. -/
def EvalDeclP (P : IProg) (Cs Bs : List Name) (N : Bool) (fns : List (ByteArray × Nat × MFunc))
    (ar : Name → Nat) (g : Name) : Prop :=
  ∃ (d : Decl .impure) (b : Code .impure) (tys : List RTy) (fn : MFunc) (ms ms' : ModState)
    (fuel : Nat),
    P.decl? g = some d ∧ d.value = .code b ∧
    d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys ∧ (∀ t ∈ tys, t = .obj) ∧
    rtyOf d.type = .ok .obj ∧ (declParams d).Nodup ∧
    (∀ z ∈ declParams d, (RC.declCtx P d true).isObj z = true) ∧
    hasSelfTail d.name (altTail (RC.declCtx P d true) (declParams d) b) = false ∧
    dsynB (RC.rcProg P true) (RC.declCtx P d true).isObj (RC.paramFlags P) Cs Bs
      (tParams [] (declParams d)) b = true ∧
    Compiler.compileDecl (RC.rcProg P true) ms (RC.rcDecl P d true) N = .ok (fn, ms') ∧
    fns.find? (fun q => q.1 == sym (mangle (nameStr g))) = some (sym (mangle (nameStr g)), fuel, fn) ∧
    sym (mangle (nameStr g)) ≠ sym "pg_inc" ∧ sym (mangle (nameStr g)) ≠ sym "pg_dec" ∧
    sym (mangle (nameStr g)) ≠ sym "pg_free" ∧ sym (mangle (nameStr g)) ≠ sym "pg_alloc" ∧
    d.params.size = ar g

theorem EvalDeclP.sig {P : IProg} {N : Bool} {fns : List (ByteArray × Nat × MFunc)} {g : Name}
    (h : EvalDeclP P Cs Bs N fns ar g) :
    ∃ fd ps, SigT (RC.rcProg P true) g fd ps .obj ∧ (∀ t ∈ ps, t = .obj) ∧ ps.length = ar g := by
  obtain ⟨d, b, tys, fn, ms, ms', fuel, hdP, hb, htys, hobj, hr, -, -, -, -, -, -, -, -, -, -, har⟩ := h
  have hd : (RC.rcProg P true).decl? g = some (RC.rcDecl P d true) := by
    show (P.decl? g).map _ = _
    rw [hdP]; rfl
  have e1 : (RC.rcDecl P d true).params = d.params := by unfold RC.rcDecl; rw [hb]
  have e2 : (RC.rcDecl P d true).type = d.type := by unfold RC.rcDecl; rw [hb]
  refine ⟨_, tys, ⟨hd, ?_, by rw [e1]; exact htys, by rw [e2]; exact hr⟩, hobj, ?_⟩
  · unfold RC.rcDecl; rw [hb]; exact ⟨_, rfl⟩
  · have := mapM_rtyOf_length _ _ htys
    simp only [Array.length_toList] at this
    omega

theorem sigT_unique {f : Name} {fd fd' : Decl .impure} {ps ps' : List RTy} {rt rt' : RTy}
    (h : SigT Pg f fd ps rt) (h' : SigT Pg f fd' ps' rt') : ps = ps' := by
  obtain ⟨h1, -, h2, -⟩ := h
  obtain ⟨h1', -, h2', -⟩ := h'
  rw [h1] at h1'; cases h1'
  rw [h2] at h2'; cases h2'; rfl

/-- The invariant at the start of a declaration's body. -/
theorem invP_decl {Pe : IProg} {C : RC.Ctx} (hC : C.jps = []) {d : Decl .impure} {tys : List RTy}
    {k : Nat} {vs : List IVal} (htl : tys.length = d.params.size) (hobj : ∀ t ∈ tys, t = .obj)
    (hnd : (declParams d).Nodup) (hlen : vs.length = d.params.size) (hvs : ∀ v ∈ vs, CValP Cs ar v) :
    InvP Pe Cs ar C [] (tParams [] (declParams d)) (paramEnv d tys k)
      (bindParams [] (declParams d) vs) (bindParams [] (declParams d) vs) := by
  have h0 : InvP Pe Cs ar C [] ([] : TEnv) ({} : Compiler.Env) [] [] :=
    ⟨fun x => (by simp [TEnv.find]), fun _ _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ _ h => (by cases h), fun _ _ _ _ h => (by cases h),
      fun j z h => (by simp [RC.Ctx.jpFV, hC] at h)⟩
  exact InvP.params d.params.toList ((List.range' k d.params.size).map (nm "x")) tys vs h0 (by simp)
    (by simpa using htl) (by simpa using hlen) hnd (fun _ _ => by simp [TEnv.find]) hobj hvs

open Veir Veir.Data in
/-- **The counted knot of a program with builtins, join points and closures, from its
    evaluation.** `P` is the program before the pass, `gs` its declarations (every one with an
    object signature), each with the facts `EvalDeclP`; `Cs` the declarations whose closures it
    builds, with their companions and `pg_apply_1` in the table; `Bs` its builtins, among
    `natPrimsC`, with their emitted functions in the table. Every number is a box
    (`R.nat = NatRep.none`) and the table has no runtime entry point, so a run that needs a number
    of `2^63` or more, `Nat.pow` or `Nat.shiftLeft` fails in this model (`OkOrFail`). -/
theorem callSpecC_knot_evalP [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} (hN : N = false) {R : RtCtx} [NoKinds R] (hnat : R.nat = NatRep.none) {P : IProg}
    (hP : RCPass.PrimErase P) (hno : RCPass.NoRC P)
    (fns : List (ByteArray × Nat × MFunc)) (gs Cs Bs : List Name) (ar : Name → Nat)
    (hgs : ∀ f fd ps, SigT (RC.rcProg P true) f fd ps .obj → f ∈ gs)
    (hK : ∀ g ∈ gs, EvalDeclP P Cs Bs N fns ar g)
    (hCs : ∀ g ∈ Cs, g ∈ gs)
    (hclo : ∀ g ∈ Cs, R.cloSym g = sym (mangle (nameStr g) ++ "._clo") ∧ R.arity g = ar g ∧
      0 < ar g ∧ ar g < 8190 ∧
      (R.cloSym g ≠ sym "pg_inc" ∧ R.cloSym g ≠ sym "pg_dec" ∧ R.cloSym g ≠ sym "pg_free" ∧
        R.cloSym g ≠ sym "pg_alloc") ∧
      ∃ s' Fw, fns.find? (fun q => q.1 == R.cloSym g) = some (s', Fw, cloLitN (mangle (nameStr g)) (ar g)))
    (hfa : Cs ≠ [] → ∃ s F, fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit))
    (hBs : ∀ f ∈ Bs, f ∈ natPrimsC ∧ P.prim? f = impurePrims false f ∧
      mangle (nameStr f) ∉ ["pg_inc", "pg_dec", "pg_free", "pg_alloc"] ∧
      ∃ fuel, ∀ fn, primLit f = some fn → fns.find? (fun q => q.1 == sym (mangle (nameStr f))) =
        some (sym (mangle (nameStr f)), fuel, fn))
    (hrt : ∀ s ∈ rtNames, fns.find? (fun q => q.1 == sym s) = none) :
    ∀ n, ∀ g ∈ gs, CallSpecC R (RC.rcProg P true) (knotRC T fi fns n) g (ar g) (costF P g)
      (PreE P Cs ar g) := by
  have hprog : ProgP P (RC.rcProg P true) (RC.paramFlags P) Cs Bs ar := by
    refine ⟨?_, ?_, ?_⟩
    · intro f fd ps hs
      obtain ⟨d, b, tys, -, -, -, -, hd, hb, -, -, -, -, -, -, hds, -⟩ := hK f (hgs f fd ps hs)
      exact ⟨d, b, _, hd, hb, dsynB_sound _ _ hds⟩
    · intro g hg
      have hKg := hK g (hCs g hg)
      obtain ⟨fd, ps, hs, hps, hl⟩ := hKg.sig
      refine ⟨⟨fd, ps, hs⟩, ?_, fun fd' ps' hs' => ?_⟩
      · obtain ⟨d, b, tys, -, -, -, -, hd, -, -, -, -, -, -, -, -, -, -, -, -, -, -, har⟩ := hKg
        simp [IProg.arity?, hd, har]
      · obtain rfl := sigT_unique hs hs'; exact ⟨hps, hl.symm⟩
    · intro f hf ps rt hs n vs w h
      obtain ⟨hfn, hpp, -⟩ := hBs f hf
      have hd0 : P.decl? f = none := by
        have : (P.decl? f).map _ = none := hs.1
        simpa using this
      have hpr := callDecl_prim hd0 hpp h
      refine ⟨⟨n, ?_⟩, primRes_num hfn hpr⟩
      cases n with
      | zero => simp [callDecl] at h
      | succ n =>
        have hp' : (RC.rcProg P true).prim? f = P.prim? f := rfl
        simp only [callDecl, hd0, hs.1, hp'] at h ⊢
        exact h
  have hval := cval_evalP hprog
  refine (callSpecC_knot_progS hT8 hT hT16 hT64 hTp fi hnat fns gs Cs Bs ar (costF P) (PreE P Cs ar) hN
    ?_ hCs ?_ hfa ?_ (fun g hg => (hclo g hg).2.2.2.2.1) (fun g hg => (hclo g hg).2.1)
    (fun g hg => (hclo g hg).2.2.2.1)).1
  · intro g hg
    have hKg := hK g hg
    obtain ⟨d, b, tys, fn, ms, ms', fuel, hdP, hb, htys, hobj, hr, hnd, hC, hself, hds, hc, hf, hn1, hn2,
      hn3, hn4, har⟩ := hKg
    have hdr : (RC.rcProg P true).decl? g = some (RC.rcDecl P d true) := by
      show (P.decl? g).map _ = _
      rw [hdP]; rfl
    have hdsyn := dsynB_sound _ _ hds
    have hfv : ∀ z ∈ RC.live (RC.declCtx P d true) b, z ∈ declParams d := by
      intro z hz
      have := fv_sub hdsyn (RC.declCtx P d true).jpFV
        (fun j u hu => by simp [RC.Ctx.jpFV, RC.declCtx] at hu) z hz
      rw [tParams_find] at this
      by_cases hzp : z ∈ declParams d
      · exact hzp
      · simp [hzp, TEnv.find] at this
    refine knotDeclJA_of_src hdr hb htys hobj hr hnd hC hfv hself hc hf hn1 hn2 hn3 hn4 har ?_
    intro c hspecs hax vs hlen _ hpre k
    obtain ⟨⟨n, w, hcall⟩, hvs⟩ := hpre
    have htl : tys.length = d.params.size := by simpa using mapM_rtyOf_length _ _ htys
    cases n with
    | zero => simp [callDecl] at hcall
    | succ n =>
      have hcall' := hcall
      simp only [callDecl, hdP, hb, hlen, beq_self_eq_true, ite_true] at hcall'
      have hcost : costF P g vs = costCode P n (bindParams [] (declParams d) vs) b := by
        rw [← costCall_eq_costF P (n := n + 1) (by rw [hcall]; simp)]
        simp only [costCall, hdP, hb, hlen, beq_self_eq_true, ite_true]
      have hS : SpecP R P (RC.rcProg P true) c Cs Bs ar := by
        refine ⟨?_, ?_, ?_, hax.1, hax.2, ?_⟩
        · intro n f fd ps vs w hs hv h
          exact ⟨n, callDecl_rcProg_linkP hP hno hv (fun n w h => (hval n).2.1 f fd ps vs w hs hv h) h⟩
        · intro n v x w hv hx h
          exact ⟨n, applyVal_rcProg_linkP hP hno hv hx (fun n w h => (hval n).2.2 v x w hv hx h) h⟩
        · intro f fd ps hs
          obtain ⟨fd', ps', hs', -, hl⟩ := (hK f (hgs f fd ps hs)).sig
          obtain rfl := sigT_unique hs hs'
          rw [hl]; exact hspecs f (hgs f fd ps hs)
        · intro g hg
          obtain ⟨h1, h2, -, h4, -⟩ := hclo g hg
          exact ⟨h1, h2, by omega⟩
      exact srcLJ_of_evalP hprog hS hdsyn n w _ _ _ _ _ _ rfl rfl
        (invP_decl rfl htl hobj hnd hlen hvs) hcall' (Nat.le_of_eq hcost.symm)
  · intro n f hf ps rt hs
    obtain ⟨hfn, hpp, hsy, fuel, hff⟩ := hBs f hf
    exact primSpecC_knot (Pg := RC.rcProg P true) hnat hrt hfn hpp hff hsy hs n
  · exact cloStep_lit hTp (fun g hg => (hclo g hg).2.2.2.2.2) (fun g hg => (hclo g hg).2.2.2.2.1)
      (fun g hg => (hclo g hg).2.2.1)

end PureVeir.Proof.RcMain
