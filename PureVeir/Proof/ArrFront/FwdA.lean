module

public import PureVeir.Proof.ArrFront.FlowA
public import PureVeir.Proof.RcRlink.FwdB
import all PureVeir.Compiler.ArrMain
import all PureVeir.Semantics.Builtins
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The counted program with arrays returns when the source does

The text of `RcRlink/Fwd.lean` for programs with arrays and without budgets: `ret_of_sourceA` takes a run of the source over
opaque arrays by the evaluator with a budget to a run of the counted program `progO dr ss` with the same number.

The relations are those of `RcRlink/FwdRel.lean` over the declarations `dsA ds`: these are `ds`, one declaration for the name
of an opaque array, so that an opaque array is related to an opaque array by its elements, and one for each array function,
so that a call of it is allowed (`NameOK`). `fwdBA` is the check.
-/

@[expose] public section

namespace PureVeir.Proof.ArrFront

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.RcMain.Live.Reu PureVeir.Proof.ArrFront.Fl
open PureVeir.Proof.RcRlink (Szs LF CF GOK ES VSl vsl_of altOf altOf_code altOf_sim altSz altKS evalCodeS evalLetS
  callDeclS applyValS callDeclS_sound cfB cfB_sound mapM_len Crd noC mem_argsVars)

/-! ## The array functions respect relations -/

/-- A relation of values that relates opaque arrays by their elements and a number to itself only. -/
structure RelO (R : IVal → IVal → Prop) : Prop where
  num : ∀ {n : Nat} {v : IVal}, R (.num n) v → v = .num n
  numI : ∀ n : Nat, R (.num n) (.num n)
  arr : ∀ {v v' : IVal} {xs : List IVal}, R v v' → opqOf? v = some xs → ∃ xs', opqOf? v' = some xs' ∧ ListRel R xs xs'
  arrI : ∀ {xs xs' : List IVal}, ListRel R xs xs' → R (.pap arrN xs) (.pap arrN xs')
  byt : ∀ {v v' : IVal} {bs : List Nat}, R v v' → opqB? v = some bs → opqB? v' = some bs
  bytI : ∀ bs : List Nat, R (bytO bs) (bytO bs)

/-- **An array function on related arguments** returns related results. -/
theorem arrO_rel {R : IVal → IVal → Prop} (hR : RelO R) {f : Name} {vs vs' : List IVal} {w : IVal} (hv : ListRel R vs vs')
    (h : arrO f vs = some w) : ∃ w', arrO f vs' = some w' ∧ R w w' := by
  unfold arrO at h
  split at h
  -- `size`
  · split at h
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | nil =>
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨xs', h3, h4⟩ := hR.arr h2 hx
      simp only [arrO, h3, Option.map_some]
      exact ⟨_, rfl, by rw [relL_len h4]; exact hR.numI _⟩
    · cases h
  -- `getInternal`
  · split at h
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with
      | cons h4 hv => cases hv with | nil =>
      cases hR.num h3
      obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨xs', h5, h6⟩ := hR.arr h2 hx
      simp only [arrO, h5, Option.bind_some]
      rcases relL_at h6 ‹Nat› with ⟨h7, -⟩ | ⟨v, v', h7, h8, h9⟩
      · rw [h7] at h; cases h
      · rw [h7] at h; cases h
        exact ⟨v', h8, h9⟩
    · cases h
  -- `get!Internal`
  · split at h
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with
      | cons h4 hv => cases hv with | nil =>
      cases hR.num h4
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨xs', h5, h6⟩ := hR.arr h3 hx
      simp only [arrO, h5, Option.map_some]
      refine ⟨_, rfl, ?_⟩
      rcases relL_at h6 ‹Nat› with ⟨h7, h8⟩ | ⟨v, v', h7, h8, h9⟩
      · rw [h7, h8]; exact h2
      · rw [h7, h8]; exact h9
    · cases h
  -- `set`
  · split at h
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with
      | cons h4 hv => cases hv with | cons h5 hv => cases hv with | nil =>
      cases hR.num h3
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨xs', h6, h7⟩ := hR.arr h2 hx
      simp only [arrO, h6, Option.map_some]
      exact ⟨_, rfl, hR.arrI (relL_set h7 h4 _)⟩
    · cases h
  -- `set!`
  · split at h
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with
      | cons h4 hv => cases hv with | nil =>
      cases hR.num h3
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨xs', h6, h7⟩ := hR.arr h2 hx
      simp only [arrO, h6, Option.map_some]
      exact ⟨_, rfl, hR.arrI (relL_set h7 h4 _)⟩
    · cases h
  -- `push`
  · split at h
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with | nil =>
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨xs', h6, h7⟩ := hR.arr h2 hx
      simp only [arrO, h6, Option.map_some]
      exact ⟨_, rfl, hR.arrI (relL_app h7 (.cons h3 .nil))⟩
    · cases h
  -- `pop`
  · split at h
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | nil =>
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨xs', h6, h7⟩ := hR.arr h2 hx
      simp only [arrO, h6, Option.map_some]
      exact ⟨_, rfl, hR.arrI (relL_dropLast h7)⟩
    · cases h
  -- `replicate`
  · split at h
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with | nil =>
      cases hR.num h2
      cases h
      simp only [arrO]
      exact ⟨_, rfl, hR.arrI (relL_replicate h3 _)⟩
    · cases h
  -- `mkEmpty`
  · split at h
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | nil =>
      cases h
      simp only [arrO]
      exact ⟨_, rfl, hR.arrI .nil⟩
    · cases h
  -- `emptyWithCapacity`
  · split at h
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | nil =>
      cases h
      simp only [arrO]
      exact ⟨_, rfl, hR.arrI .nil⟩
    · cases h
  -- the operations on byte arrays
  · rename_i g vs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    obtain ⟨⟨ar, g⟩, hs, hw⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g', h11, h12⟩ := bytSem_rel (R := R) ⟨hR.num, hR.numI, hR.byt, hR.bytI⟩ hs
    obtain ⟨w', h13, h14⟩ := h12 hv hw
    refine ⟨w', ?_, h14⟩
    unfold arrO
    split
    case h_11 => rw [h11]; exact h13
    all_goals contradiction

/-- The number of parameters of an array function. -/
theorem arrMem_arity {e : MemCall} (he : e ∈ arrMem) {ar : Nat} {g : List IVal → Option IVal}
    (hp : impurePrims false e.name = some (ar, g)) : ar = e.ps.length := by
  rcases arrMem_cases he with he | he
  case inr => exact bytCalls_arity e he ((impurePrims_byt (bytCalls_names e he)).symm.trans hp)
  simp only [arrMemA, arrMCalls, List.filter_cons, List.filter_nil, List.all_cons, List.all_nil] at he
  simp only [decide_true, Bool.and_self, ite_true, reduceCtorEq, decide_false, Bool.false_and, Bool.and_false, ite_false,
    Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [impurePrims, arrayPrimsI, Option.orElse, Option.some.injEq, Prod.mk.injEq] at hp <;>
    exact hp.1.symm

/-! ## The relations -/

/-- A declaration that is only a name. -/
def nmD (n : Name) : Decl .impure :=
  { name := n, levelParams := [], type := RCB.objTy, params := #[], safe := true, inlineAttr? := none, value := .code (.unreach RCB.objTy) }

/-- The names of the opaque arrays and byte arrays and of the array functions. -/
def nmsA : List Name := arrN :: bytN :: arrMem.map (·.name)

/-- The declarations of the relations: the source, the name of an opaque array, the array functions. -/
def dsA (ds : List (Decl .impure)) : List (Decl .impure) := ds ++ nmsA.map nmD

variable {ds dr : List (Decl .impure)} {ss : List Sk}

theorem dsA_names : (dsA ds).map (·.name) = ds.map (·.name) ++ nmsA := by
  simp only [dsA, List.map_append, List.map_map]
  exact congrArg _ (List.map_id _)

/-- What the simulation takes from the source and the counted program. -/
structure FSimA (ds dr : List (Decl .impure)) (ss : List Sk) : Prop where
  decl : ∀ f ∈ ds.map (·.name), ∃ d d' b b', (progS ds).decl? f = some d ∧ (progO dr ss).decl? f = some d' ∧
    d.value = .code b ∧ d'.value = .code b' ∧ declParams d' = declParams d ∧ d'.params.size = d.params.size ∧
    CF (dsA ds) dr ss noC [] [] 0 b b'
  sk : ∀ s, semOK dr ss s = true → XOK dr (xsA arrO ss) (xSk s)
  mem : ∀ e ∈ arrMem, XOK dr (xsA arrO ss) (xMem arrO e)
  noA : ∀ f, isA f = true → (progS ds).decl? f = none
  noN : ∀ g, opN g = true → (progS ds).arity? g = none
  prim : ∀ f ∈ natPrimsC, isA f = false → (progR dr ss).decl? f = none → (progO dr ss).decl? f = none

/-- A name of `dsA ds` with a number of parameters is that of a declaration or of an array function. -/
theorem names_cases {f : Name} (hf : f ∈ (dsA ds).map (·.name)) :
    f ∈ ds.map (·.name) ∨ isA f = true ∨ opN f = true := by
  rw [dsA_names] at hf
  rcases List.mem_append.1 hf with hf | hf
  · exact .inl hf
  · rcases List.mem_cons.1 hf with rfl | hf
    · exact .inr (.inr opN_arr)
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact .inr (.inr opN_byt)
      · exact .inr (.inl (by simpa [isA] using hf))

theorem isA_names {f : Name} (h : isA f = true) : f ∈ (dsA ds).map (·.name) := by
  rw [dsA_names]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (of_decide_eq_true h)))

/-- The numbers of parameters of the two programs. -/
theorem arity_eq (hP : FSimA ds dr ss) {f : Name} (hf : f ∈ (dsA ds).map (·.name)) {ar : Nat}
    (h : (progS ds).arity? f = some ar) : (progO dr ss).arity? f = some ar := by
  rcases names_cases hf with hf | hf | hf
  · obtain ⟨d, d', b, b', e1, e2, -, -, -, e3, -⟩ := hP.decl f hf
    simp only [IProg.arity?, e1, e2, e3] at h ⊢; exact h
  · obtain ⟨e, he, rfl⟩ := isA_mem hf
    have h1 : (progO dr ss).decl? e.name = some (xMem arrO e).decl := progX_decl (hP.mem e he)
    simp only [IProg.arity?, hP.noA _ hf, h1] at h ⊢
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [progS, hf, ite_true] at hp
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
    rw [Xd.decl_size]
    exact congrArg some (arrMem_arity he (g := q.2) hq).symm
  · rw [hP.noN f hf] at h; cases h

theorem nums_VS : ∀ {bs : List Nat} {vs : List IVal}, VSl (dsA ds) dr ss (bs.map .num) vs → vs = bs.map .num
  | [], _, .nil => rfl
  | b :: bs, _, .cons h h' => by cases h; rw [nums_VS h']; rfl

theorem nums_VS_refl : ∀ bs : List Nat, VSl (dsA ds) dr ss (bs.map .num) (bs.map .num)
  | [] => .nil
  | b :: bs => .cons (.num b) (nums_VS_refl bs)

theorem relO_VS : RelO (RcRlink.VS (dsA ds) dr ss) where
  byt h hx := by
    obtain rfl := opqB?_some hx
    cases h with
    | pap _ _ us' _ hl hr => rw [nums_VS (vsl_of hl hr), ← hx]
  bytI bs := .pap _ _ _ (by rw [dsA_names]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
    (VSl.get (nums_VS_refl bs))
  num h := by cases h; rfl
  numI n := .num n
  arr h hx := by
    obtain rfl := opqOf?_some hx
    cases h with
    | pap _ _ us' _ hl hr => exact ⟨us', opqOf?_arr us', vsl_of hl hr⟩
  arrI h := .pap _ _ _ (by rw [dsA_names]; exact List.mem_append_right _ List.mem_cons_self) (listRel_length h) (VSl.get h)

/-! ## Runs from some fuel on -/

/-- From some fuel on, the code returns `w`. -/
def EvC (Q : IProg) (ρ : IEnv) (c : Code .impure) (w : IVal) : Prop := ∃ m, ∀ M, m ≤ M → evalCode Q M ρ c = .ok w

/-- From some fuel on, the value of the `let` is `w`. -/
def EvL (Q : IProg) (ρ : IEnv) (l : LetValue .impure) (w : IVal) : Prop := ∃ m, ∀ M, m ≤ M → evalLet Q M ρ l = .ok w

/-- From some fuel on, the call returns `w`. -/
def EvD (Q : IProg) (f : Name) (vs : List IVal) (w : IVal) : Prop := ∃ m, ∀ M, m ≤ M → callDecl Q M f vs = .ok w

/-- From some fuel on, the application returns `w`. -/
def EvA (Q : IProg) (v : IVal) (vs : List IVal) (w : IVal) : Prop := ∃ m, ∀ M, m ≤ M → applyVal Q M v vs = .ok w

/-- A bound that holds from `m + 1` on. -/
theorem from_succ {p : Nat → Prop} (m : Nat) (h : ∀ M, m ≤ M → p (M + 1)) : ∃ m, ∀ M, m ≤ M → p M :=
  ⟨m + 1, fun M hM => by
    obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    exact h M (by omega)⟩

/-- A call of a function that the emitter supplies. -/
theorem evD_x {s : Xd} (h : XOK dr (xsA arrO ss) s) {vs : List IVal} (hl : vs.length = s.arity) {w : IVal}
    (hw : s.sem vs = some w) : EvD (progO dr ss) s.name vs w :=
  ⟨4, fun M hM => by
    obtain ⟨n, rfl⟩ : ∃ n, M = n + 4 := ⟨M - 4, by omega⟩
    exact (callDecl_x h hl n).trans (by rw [hw]; rfl)⟩

/-- The value of a call. -/
theorem evL_fap {Q : IProg} {ρ : IEnv} {f : Name} {args : Array (Arg .impure)} {vs : List IVal}
    (ha : argVals ρ args = .ok vs) {w : IVal} (h : EvD Q f vs w) : EvL Q ρ (.fap f args) w := by
  obtain ⟨m, h⟩ := h
  refine from_succ m fun M hM => ?_
  simp only [evalLet, ha, bind, Res.bind, h M hM]

/-- A `let`. -/
theorem evC_let {Q : IProg} {ρ : IEnv} {d : LetDecl .impure} {k : Code .impure} {u w : IVal}
    (h : EvL Q ρ d.value u) (h' : EvC Q ((d.fvarId, u) :: ρ) k w) : EvC Q ρ (.let d k) w := by
  obtain ⟨m, h⟩ := h
  obtain ⟨m', h'⟩ := h'
  refine from_succ (max m m') fun M hM => ?_
  simp only [evalCode, h M (by omega), bind, Res.bind, h' M (by omega)]

/-! ## The simulation -/

/-- What the induction says of code, calls and applications at the fuel `n`. -/
structure Fwd (ds dr : List (Decl .impure)) (ss : List Sk) (n : Nat) : Prop where
  code : ∀ {J : Crd} Γ T cr ρ ρ' c c' w b, CF (dsA ds) dr ss J Γ T cr c c' → ES (dsA ds) dr ss J ρ ρ' → GOK Γ T ρ' →
    evalCodeS (progS ds) n ρ c = .ok (w, b) → ∃ w', RcRlink.VS (dsA ds) dr ss w w' ∧ EvC (progO dr ss) ρ' c' w'
  call : ∀ f vs vs' w b, NameOK (dsA ds) dr ss f → VSl (dsA ds) dr ss vs vs' →
    callDeclS (progS ds) n f vs = .ok (w, b) → ∃ w', RcRlink.VS (dsA ds) dr ss w w' ∧ EvD (progO dr ss) f vs' w'
  app : ∀ v v' us us' w b, RcRlink.VS (dsA ds) dr ss v v' → VSl (dsA ds) dr ss us us' →
    applyValS (progS ds) n v us = .ok (w, b) → ∃ w', RcRlink.VS (dsA ds) dr ss w w' ∧ EvA (progO dr ss) v' us' w'

/-- The value of a `let`. -/
theorem fwd_let (hP : FSimA ds dr ss) {n : Nat} (ih : ∀ m, m < n → Fwd ds dr ss m) {Γ : Szs}
    {T : List FVarId} {J : Crd} {ρ ρ' : IEnv} {l l' : LetValue .impure}
    (hl : LF (dsA ds) dr ss Γ T l l') (hJ : ∀ x ∈ RC.letVars l, J x = 0) (he : ES (dsA ds) dr ss J ρ ρ') (hG : GOK Γ T ρ') {u : IVal} {b : Nat}
    (hu : evalLetS (progS ds) n ρ l = .ok (u, b)) :
    ∃ u', RcRlink.VS (dsA ds) dr ss u u' ∧ EvL (progO dr ss) ρ' l' u' := by
  cases n with
  | zero => simp [evalLetS] at hu
  | succ n =>
  have ihm := ih n (Nat.lt_succ_self n)
  cases hl with
  | oproj i x hx =>
    simp only [evalLetS] at hu
    split at hu
    · rename_i ci objs sc hr
      split at hu
      · rename_i v hv
        cases hu
        obtain ⟨u', h1, h2⟩ := he.look hx (hJ _ (List.mem_singleton.2 rfl)) hr
        cases h2 with
        | ctor _ ci' _ os' hci hsz hlen hos =>
          have hi : i < os'.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hv).1
          refine ⟨os'[i], hos i _ _ hv (List.getElem?_eq_getElem hi), from_succ 0 fun M _ => ?_⟩
          simp only [evalLet, h1, List.getElem?_eq_getElem hi]; rfl
      · cases hu
    · cases hu
  | erased =>
    simp only [evalLetS] at hu; cases hu
    exact ⟨.erased, .erased, from_succ 0 fun M _ => by simp only [evalLet]⟩
  | lit l =>
    simp only [evalLetS] at hu; cases hu
    exact ⟨litVal l, by cases l <;> first | exact .num _ | exact .str _, from_succ 0 fun M _ => by simp only [evalLet]⟩
  | ctor ci args ha =>
    simp only [evalLetS] at hu
    obtain ⟨vs, hvs, hu⟩ := bind_ok_inv hu
    split at hu
    · rename_i hl
      cases hu
      obtain ⟨vs', h1, h2⟩ := he.args ha (fun x hx => hJ x (mem_argsVars hx)) hvs
      have hl' : (vs'.length == ci.size) = true := by rw [← listRel_length h2]; exact hl
      exact ⟨.ctor ci vs' [], .ctor ci ci vs vs' rfl rfl (listRel_length h2) (VSl.get h2),
        from_succ 0 fun M _ => by simp only [evalLet, argVals, h1, bind, Res.bind, hl', ite_true]⟩
    · cases hu
  | reuse ci args args' w ha hargs hw hsem =>
    simp only [evalLetS] at hu
    obtain ⟨vs, hvs, hu⟩ := bind_ok_inv hu
    split at hu
    · rename_i hl
      cases hu
      obtain ⟨vs', h1, h2⟩ := he.args ha (fun x hx => hJ x (mem_argsVars hx)) hvs
      obtain ⟨tv, htv⟩ := hG.tok w hw
      have hl' : vs'.length = ci.size := by rw [← listRel_length h2]; exact beq_iff_eq.1 hl
      have hav : argVals ρ' args' = .ok (tv :: vs') := by
        simp only [argVals, hargs, List.mapM_cons, argVal, htv, h1]; rfl
      exact ⟨_, .ctor ci (RCB.reuseCI ci.cidx ci.size) vs vs' rfl rfl (listRel_length h2) (VSl.get h2),
        evL_fap hav (evD_x (hP.sk _ hsem) (w := .ctor (RCB.reuseCI ci.cidx ci.size) vs' [])
          (by simp [xSk, skArity, hl']) rfl)⟩
    · cases hu
  | reuseD ci args args' x ha hargs hx hsem =>
    simp only [evalLetS] at hu
    obtain ⟨vs, hvs, hu⟩ := bind_ok_inv hu
    split at hu
    · rename_i hl
      cases hu
      obtain ⟨vs', h1, h2⟩ := he.args ha (fun x hx => hJ x (mem_argsVars hx)) hvs
      obtain ⟨v1, hx1, hx2⟩ := hG.obj _ hx
      have hx2 : skArg 0 0 v1 = true := hx2
      have hl' : vs'.length = ci.size := by rw [← listRel_length h2]; exact beq_iff_eq.1 hl
      have hav : argVals ρ' args' = .ok (v1 :: vs') := by
        simp only [argVals, hargs, List.mapM_cons, argVal, hx1, h1]; rfl
      exact ⟨_, .ctor ci (RCB.reuseCI ci.cidx ci.size) vs vs' rfl rfl (listRel_length h2) (VSl.get h2),
        evL_fap hav (evD_x (hP.sk _ hsem) (w := .ctor (RCB.reuseCI ci.cidx ci.size) vs' [])
          (by simp [xSk, skArity, hl']) (by simp only [xSk, semF]; exact ite_eq_left hx2))⟩
    · cases hu
  | fap f args ha hf =>
    simp only [evalLetS] at hu
    obtain ⟨vs, hvs, hu⟩ := bind_ok_inv hu
    obtain ⟨⟨r, b'⟩, hr, hu⟩ := bind_ok_inv hu
    cases hu
    obtain ⟨vs', h1, h2⟩ := he.args ha (fun x hx => hJ x (mem_argsVars hx)) hvs
    obtain ⟨u', h3, h4⟩ := ihm.call f vs vs' _ _ hf h2 hr
    exact ⟨u', h3, evL_fap h1 h4⟩
  | pap f args ha hf =>
    simp only [evalLetS] at hu
    obtain ⟨vs, hvs, hu⟩ := bind_ok_inv hu
    obtain ⟨vs', h1, h2⟩ := he.args ha (fun x hx => hJ x (mem_argsVars hx)) hvs
    split at hu
    · rename_i ar har
      split at hu
      · rename_i hl
        cases hu
        have hl' : vs'.length < ar := by rw [← listRel_length h2]; exact hl
        exact ⟨.pap f vs', .pap f vs vs' hf (listRel_length h2) (VSl.get h2), from_succ 0 fun M _ => by
          simp only [evalLet, argVals, h1, bind, Res.bind, arity_eq hP hf har, hl', ite_true]⟩
      · cases hu
    · cases hu
  | app h args hh ha =>
    have hJ0 := hJ h List.mem_cons_self
    have hJ : ∀ x ∈ RC.argsVars args, J x = 0 := fun x hx => hJ x (List.mem_cons_of_mem _ hx)
    simp only [evalLetS] at hu
    obtain ⟨vs, hvs, hu⟩ := bind_ok_inv hu
    obtain ⟨vs', h1, h2⟩ := he.args ha (fun x hx => hJ x (mem_argsVars hx)) hvs
    split at hu
    · rename_i vh hr
      obtain ⟨⟨r, b'⟩, hr', hu⟩ := bind_ok_inv hu
      cases hu
      obtain ⟨v', h3, h4⟩ := he.look hh hJ0 hr
      obtain ⟨u', h5, m, h6⟩ := ihm.app vh v' vs vs' _ _ h4 h2 hr'
      have h1' : argVals ρ' args = .ok vs' := h1
      exact ⟨u', h5, from_succ m fun M hM => by simp only [evalLet, h1', bind, Res.bind, h3, h6 M hM]⟩
    · cases hu

/-- Code. -/
theorem fwd_code (hP : FSimA ds dr ss) {n : Nat} (ih : ∀ m, m < n + 1 → Fwd ds dr ss m) {Γ : Szs}
    {T : List FVarId} {J : Crd} {cr : Nat} {c c' : Code .impure} (hc : CF (dsA ds) dr ss J Γ T cr c c') :
    ∀ {ρ ρ' : IEnv} {w : IVal} {b : Nat}, ES (dsA ds) dr ss J ρ ρ' → GOK Γ T ρ' →
      evalCodeS (progS ds) (n + 1) ρ c = .ok (w, b) →
        ∃ w', RcRlink.VS (dsA ds) dr ss w w' ∧ EvC (progO dr ss) ρ' c' w' := by
  have ihn := ih n (Nat.lt_succ_self n)
  induction hc with
  | ret Γ T cr x hx hJ =>
    intro ρ ρ' w b he hG hev
    simp only [evalCodeS] at hev
    split at hev
    · rename_i v hv
      cases hev
      obtain ⟨v', h1, h2⟩ := he.look hx hJ hv
      exact ⟨v', h2, from_succ 0 fun M _ => by simp only [evalCode, h1]; rfl⟩
    · cases hev
  | jmp Γ T cr j args hj ha hJ hcr =>
    intro ρ ρ' w b he hG hev
    simp only [evalCodeS] at hev
    obtain ⟨vs, hvs, hev⟩ := bind_ok_inv hev
    obtain ⟨vs', h1, h2⟩ := he.args ha (fun x hx => hJ x (mem_argsVars hx)) hvs
    have h1' : argVals ρ' args = .ok vs' := h1
    split at hev
    · rename_i ρ₁ ps b₁ hr
      obtain ⟨J₁, ρ₁', b₁', Γ₁, T₁, m₁, h3, h5, hG₁, hn, h6, -⟩ := he.lookJ hj hr
      split at hev
      · rename_i hl
        obtain ⟨⟨r, b'⟩, hr', hev⟩ := bind_ok_inv hev
        cases hev
        obtain ⟨w', h7, m, h8⟩ := ihn.code _ _ _ _ _ _ _ _ _ h6 (h5.params (beq_iff_eq.1 hl) h2) (hG₁.params hn) hr'
        have hl' : (ps.length == vs'.length) = true := by rw [← listRel_length h2]; exact hl
        exact ⟨w', h7, from_succ m fun M hM => by
          simp only [evalCode, h1', bind, Res.bind, h3, hl', ite_true, h8 M hM]⟩
      · cases hev
    · cases hev
  | inc Γ T cr c x N cc pp k' h hk ihk =>
    intro ρ ρ' w b he hG hev
    obtain ⟨w', h1, m, h2⟩ := ihk he hG hev
    exact ⟨w', h1, from_succ m fun M hM => by simp only [evalCode]; exact h2 M hM⟩
  | dec Γ T cr c x N cc pp o k' h hk ihk =>
    intro ρ ρ' w b he hG hev
    obtain ⟨w', h1, m, h2⟩ := ihk he hG hev
    exact ⟨w', h1, from_succ m fun M hM => by simp only [evalCode]; exact h2 M hM⟩
  | tok Γ Γ' T cr c d' k' x N Mk args hd hv hargs hsem hx hxM hΓ hk ihk =>
    intro ρ ρ' w b he hG hev
    obtain ⟨v1, hx1, hx2⟩ := hG.reset hx hxM
    have hav : argVals ρ' args = .ok [v1] := by
      simp only [argVals, hargs, List.mapM_cons, List.mapM_nil, argVal, hx1]; rfl
    have hL := evL_fap hav (evD_x (hP.sk _ hsem) (w := .erased) rfl (by simp only [xSk, semF]; exact ite_eq_left hx2))
    obtain ⟨w', h1, h2⟩ := ihk (.tok ρ ρ' d'.fvarId .erased he hd) ((hG.cons hΓ).tokCons) hev
    exact ⟨w', h1, evC_let (by rw [hv]; exact hL) h2⟩
  | «let» Γ Γ' T cr d d' k k' hd hl hJ hΓ hk ihk =>
    intro ρ ρ' w b he hG hev
    simp only [evalCodeS] at hev
    obtain ⟨⟨u, b1⟩, hu, hev⟩ := bind_ok_inv hev
    obtain ⟨⟨r, b2⟩, hr, hev⟩ := bind_ok_inv hev
    cases hev
    obtain ⟨u', h1, h2⟩ := fwd_let hP (fun m hm => ih m (by omega)) hl hJ he hG hu
    obtain ⟨w', h3, h4⟩ := ihn.code _ _ _ _ _ _ _ _ _ hk (.val ρ ρ' d.fvarId u u' he h1) (hG.letK he hl hJ hu hΓ) hr
    exact ⟨w', h3, evC_let h2 (by rw [hd]; exact h4)⟩
  | jp Γ Γb Γk T cr mb d d' k k' hd hps hΓb hΓk hb hk ihb ihk =>
    intro ρ ρ' w b he hG hev
    simp only [evalCodeS] at hev
    have hGb : GOK Γb T ρ' := ⟨fun q hq => hG.obj q (hΓb q hq).1, hG.tok⟩
    obtain ⟨w', h1, m, h2⟩ := ihn.code _ _ _ _ _ _ _ _ _ hk
      (.jp ρ ρ' d.fvarId (jpParams d) _ _ Γb T mb he hGb (fun q hq => (hΓb q hq).2) hb)
      (hG.cons hΓk) hev
    exact ⟨w', h1, from_succ m fun M hM => by simp only [evalCode, hd, hps]; exact h2 M hM⟩
  | cases Γ T cr cs cs' Γs crs hdi hx hJ htag hΓ halt ihalt =>
    intro ρ ρ' w b he hG hev
    simp only [evalCodeS] at hev
    split at hev
    · rename_i v hv
      split at hev
      · rename_i a ha
        obtain ⟨⟨r, b'⟩, hr, hev⟩ := bind_ok_inv hev
        cases hev
        obtain ⟨v', h1, h2⟩ := he.look hx hJ hv
        obtain ⟨t, ht, hal⟩ := Option.bind_eq_some_iff.1 ha
        obtain ⟨i, a', q1, q2, q3⟩ := altOf_sim htag hal
        obtain ⟨g1, g2⟩ := hΓ i a q1
        have hGi : GOK (Γs i) T ρ' := by
          refine ⟨fun q hq => ?_, hG.tok⟩
          rcases g1 q hq with hq | ⟨hne, rfl⟩
          · exact hG.obj q hq
          · exact ⟨v', h1, .alt h2 ht hal hne⟩
        obtain ⟨w', h3, m, h4⟩ := ihn.code _ _ _ _ _ _ _ _ _ (halt i a a' q1 q2) he hGi hr
        have ht' : (IEnv.find? ρ' cs'.discr).bind tagOf = some t := by
          rw [hdi, h1]; simp only [Option.bind_some]; rw [h2.tag]; exact ht
        exact ⟨w', h3, from_succ m fun M hM => by
          simp only [evalCode, ht', altOf_code, q3, Option.map_some, h4 M hM]⟩
      · cases hev
    · cases hev

/-- **The counted program follows the source**: at every fuel of the source. -/
theorem fwd (hP : FSimA ds dr ss) : ∀ n, Fwd ds dr ss n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  cases n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp [evalCodeS] at h
    · intro _ _ _ _ _ _ _ h; simp [callDeclS] at h
    · intro _ _ _ _ _ _ _ _ h; simp [applyValS] at h
  | succ n =>
    have ihn := ih n (Nat.lt_succ_self n)
    refine ⟨fun Γ T cr ρ ρ' c c' w b hc he hG hev => fwd_code hP ih hc he hG hev, ?_, ?_⟩
    · intro f vs vs' w b hf hvs hev
      rcases hf.ok with hf | ⟨hf, hd, hd'⟩
      · rcases names_cases hf with hf | ha | ho
        · obtain ⟨d, d', b₁, b₁', e1, e2, e3, e4, e5, e6, e7⟩ := hP.decl f hf
          simp only [callDeclS, e1, e3] at hev
          split at hev
          · rename_i hl
            obtain ⟨w', h1, m, h2⟩ := ihn.code _ _ _ _ _ _ _ _ _ e7 (ES.call hl hvs)
              (GOK.params (Γ := []) (T := []) (ρ' := [])
                ⟨fun q hq => (by cases hq), fun q hq => (by cases hq)⟩ fun q hq => (by cases hq)) hev
            have hl' : (d'.params.size == vs'.length) = true := by rw [e6, ← listRel_length hvs]; exact hl
            exact ⟨w', h1, from_succ m fun M hM => by simp only [callDecl, e2, e4, hl', ite_true, e5, h2 M hM]⟩
          · cases hev
        · obtain ⟨e, he, rfl⟩ := isA_mem ha
          simp only [callDeclS, hP.noA _ ha] at hev
          split at hev
          · rename_i ar q hp
            simp only [progS, ha, ite_true] at hp
            obtain ⟨⟨ar', q'⟩, hq, hp⟩ := Option.map_eq_some_iff.1 hp
            cases hp
            split at hev
            · rename_i hl
              split at hev
              · rename_i v hw
                cases hev
                obtain ⟨w', h1, h2⟩ := arrO_rel relO_VS hvs hw
                refine ⟨w', h2, evD_x (hP.mem e he) ?_ h1⟩
                show vs'.length = e.ps.length
                rw [← listRel_length hvs, ← arrMem_arity he hq]
                exact (beq_iff_eq.1 hl).symm
              · cases hev
            · cases hev
          · cases hev
        · have h0 := hP.noN f ho
          simp only [IProg.arity?] at h0
          simp only [callDeclS] at hev
          split at h0
          · cases h0
          · rename_i hd
            rw [Option.map_eq_none_iff] at h0
            simp only [hd, h0] at hev
            cases hev
      · have ha : isA f = false := by
          cases ha : isA f with
          | false => rfl
          | true =>
            obtain ⟨d, h1, h2⟩ := List.mem_map.1 (isA_names (ds := ds) ha)
            exact absurd h2 (by simpa using List.find?_eq_none.1 hd d h1)
        have hd0 : (progS ds).decl? f = none :=
          List.find?_eq_none.2 fun d h => List.find?_eq_none.1 hd d (List.mem_append_left _ h)
        have hp : (progO dr ss).prim? f = impurePrims false f := by simp [progO, progX, hf]
        have hp' : (progS ds).prim? f = impurePrims false f := by simp [progS, hf, ha]
        have hd' := hP.prim f hf ha hd'
        have hev' := callDeclS_sound hev
        obtain ⟨⟨ns, rfl⟩, m, rfl⟩ := primRes_nums hf (callDecl_prim hd0 hp' hev')
        have e : vs' = ns.map IVal.num := by
          clear hev hev'
          induction ns generalizing vs' with
          | nil => cases hvs; rfl
          | cons n ns ih =>
            cases hvs with
            | cons h1 h2 => cases h1; rw [ih _ h2]; rfl
        subst e
        refine ⟨.num m, .num m, from_succ 0 fun M _ => ?_⟩
        simp only [callDecl, hd0, hd', hp, hp'] at hev' ⊢
        exact hev'
    · intro v v' us us' w b hv hus hev
      cases hus with
      | nil =>
        simp only [applyValS] at hev; cases hev
        exact ⟨v', hv, from_succ 0 fun M _ => by simp only [applyVal]⟩
      | cons h1 h2 =>
        rename_i u u' us us'
        cases hv with
        | pap f ps ps' hf hl hps =>
          have hall := VSl.append (vsl_of hl hps) (ListRel.cons h1 h2)
          have hlen := listRel_length hall
          simp only [applyValS] at hev
          split at hev
          · rename_i ar har
            have har' := arity_eq hP hf har
            split at hev
            · rename_i hlt
              cases hev
              rw [hlen] at hlt
              exact ⟨_, .pap f _ _ hf hlen (VSl.get hall), from_succ 0 fun M _ => by
                simp only [applyVal, har', hlt, ite_true]⟩
            · rename_i hlt
              rw [hlen] at hlt
              obtain ⟨⟨r, br⟩, hr, hev⟩ := bind_ok_inv hev
              obtain ⟨⟨r', br'⟩, hr', hev⟩ := bind_ok_inv hev
              cases hev
              obtain ⟨z, h3, m, h4⟩ := ihn.call f _ _ _ _ ⟨.inl hf⟩ (VSl.take _ hall) hr
              obtain ⟨z', h5, m', h6⟩ := ihn.app r z _ _ _ _ h3 (VSl.drop _ hall) hr'
              exact ⟨z', h5, from_succ (max m m') fun M hM => by
                simp only [applyVal, har', hlt, ite_false, bind, Res.bind, h4 M (by omega), h6 M (by omega)]⟩
          · cases hev
        | _ => simp [applyValS] at hev

/-- **The counted program returns the number of the source.** -/
theorem ret_of_sourceA (hP : FSimA ds dr ss) {root : Name} (hroot : root ∈ ds.map (·.name)) {n k b : Nat}
    (h : callDeclS (progS ds) n root [] = .ok (.num k, b)) : ∃ m, callDecl (progO dr ss) m root [] = .ok (.num k) := by
  obtain ⟨w', h1, m, h2⟩ := (fwd hP n).call root [] [] _ _
    ⟨.inl (by rw [dsA_names]; exact List.mem_append_left _ hroot)⟩ .nil h
  cases h1
  exact ⟨m, h2 m (Nat.le_refl m)⟩

/-! ## The check -/

/-- **The check of the programs**: that of `RcRlink/FwdB.lean` over the declarations `dsA ds`. -/
def fwdBA (fuel : Nat) (ds dr : List (Decl .impure)) (ss : List Sk) : Bool :=
  ds.all fun d₀ => match (progS ds).decl? d₀.name, (progO dr ss).decl? d₀.name with
    | some d, some d' => match d.value, d'.value with
      | .code b, .code b' => declParams d' == declParams d && decide (d'.params.size = d.params.size) &&
          cfB (dsA ds) dr ss fuel noC [] [] 0 b b'
      | _, _ => false
    | _, _ => false

theorem fwdBA_sound {fuel : Nat} (h : fwdBA fuel ds dr ss = true) : ∀ f ∈ ds.map (·.name), ∃ d d' b b',
    (progS ds).decl? f = some d ∧ (progO dr ss).decl? f = some d' ∧ d.value = .code b ∧ d'.value = .code b' ∧
    declParams d' = declParams d ∧ d'.params.size = d.params.size ∧ CF (dsA ds) dr ss noC [] [] 0 b b' := by
  intro f hf
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hf
  have h := List.all_eq_true.1 h d₀ hd₀
  split at h
  · rename_i d d' e1 e2
    split at h
    · rename_i b b' e3 e4
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      exact ⟨d, d', b, b', e1, e2, e3, e4, h.1.1, h.1.2, cfB_sound _ h.2⟩
    · cases h
  · cases h

end PureVeir.Proof.ArrFront
