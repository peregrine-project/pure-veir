module

public import PureVeir.Proof.ArrFront.Sem
public import PureVeir.Proof.ArrFront.OwnDeriv
public import PureVeir.Proof.RcFrontR.Prog
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all PureVeir.Compiler.ArrMain
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The specification of every declaration of a counted program with arrays

The text of `RcReuse/ProgR.lean` and `RcFrontR/Prog.lean` for a program that calls the array functions `arrMem`. The
checks are on the counted program `progO` over opaque arrays, the code is that of `progG` (the two have the same
declarations), and the specifications are about `progG`, with λpure arrays.

* `namesA`, `tableA`: the functions of the module besides the runtime: declarations, companions of closures, builtins, reset
  and reuse functions, `pg_arr_excl` and the array functions;
* `rcFragA`: the check of a counted program. New against `rcFragR`: no constructor is named `Array.mk` (`nmkB`), the array
  functions have the flags of the table, their names are free;
* `memFn_knotB`: **the array functions meet their contract `MemFnOK` at every level of the knot**;
* `callSpecCB_of_tabA`: **every declaration meets its specification at every level of the knot**.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Reu.ArrS

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.RcMain.Live.Bor (Dom.params)
open PureVeir.Proof.RcMain.Live.Reu (Sk skName skArity skFn semF spR spR_reset spR_reuse skOK SpV isObjTy isObjTy_sound
  ownB ownB_sound)
open PureVeir.Proof.RcMain.Free.Arr
open PureVeir.Proof.Arena (W padO NumB DecC)
open PureVeir.Proof.RcMain.Free.Bor (DecMode knotB knotB_zero_fn knotB_succ_fn knotB_rt AlW)

attribute [local instance] rankAny

/-- Some syntactic lemmas of `RcReuse` have this parameter, which they do not use. -/
local instance liveProgA : PureVeir.Proof.RcMain.Live.LiveB := ⟨False, 0⟩

/-! ## The program and its table -/

/-- The arity of a declaration of the counted program. -/
def arA (dr : List (Decl .impure)) (ss : List Sk) (g : Name) : Nat := ((progO dr ss).arity? g).getD 0

/-- The runtime context without arrays; the theorems are about `(rtA dr ss).arrs`. -/
def rtA (dr : List (Decl .impure)) (ss : List Sk) : RtCtx :=
  { width := fun _ _ => 0, cloSym := fun f => sym (mangle (nameStr f) ++ "._clo"), arity := arA dr ss, nat := cntRep }

instance (dr : List (Decl .impure)) (ss : List Sk) : CntR (rtA dr ss) := ⟨rfl⟩

instance (dr : List (Decl .impure)) (ss : List Sk) : CntR (rtA dr ss).arrs := ⟨rfl⟩

/-- The emitted function of a declaration. -/
def compCA (dr : List (Decl .impure)) (ss : List Sk) (d : Decl .impure) : Option MFunc :=
  match Compiler.compileDecl (progG dr ss) {} d false with
  | .ok (fn, _) => some fn
  | .error _ => none

/-- The emitter succeeds on every declaration. -/
def compBA (dr : List (Decl .impure)) (ss : List Sk) : Bool := dr.all fun d => (compCA dr ss d).isSome

/-- The knot's table. -/
def tableA (dr : List (Decl .impure)) (ss : List Sk) (Cs Bs : List Name) : List (ByteArray × MFunc) :=
  (sym "pg_apply_1", applyRCLit) :: (sym "pg_arr_excl", ArrFn.exclFn) :: (sym "pg_bytes_excl", BytFn.exclFn) ::
  (dr.map (fun d => (sym (mangle (nameStr d.name)), (compCA dr ss d).getD default)) ++
  (Cs.map (fun g => (sym (mangle (nameStr g) ++ "._clo"), cloLitN (mangle (nameStr g)) (arA dr ss g))) ++
  (Bs.map (fun f => (sym (mangle (nameStr f)), (primLit f).getD default)) ++
  (ss.map (fun s => (sym (mangle (nameStr (skName s))), skFn s)) ++
  arrMem.map (fun e => (sym (mangle (nameStr e.name)), e.code))))))

/-- The symbols of the table, without the quotes. -/
def namesA (dr : List (Decl .impure)) (ss : List Sk) (Cs Bs : List Name) : List String :=
  "pg_apply_1" :: "pg_arr_excl" :: "pg_bytes_excl" ::
  (dr.map (fun d => mangle (nameStr d.name)) ++
  (Cs.map (fun g => mangle (nameStr g) ++ "._clo") ++
  (Bs.map (fun f => mangle (nameStr f)) ++
  (ss.map (fun s => mangle (nameStr (skName s))) ++ arrMem.map (fun e => mangle (nameStr e.name))))))

theorem tableA_fst (dr : List (Decl .impure)) (ss : List Sk) (Cs Bs : List Name) :
    (tableA dr ss Cs Bs).map (·.1) = (namesA dr ss Cs Bs).map sym := by
  simp [tableA, namesA, Function.comp_def]

/-! ## The check -/

/-- The check of a declaration. -/
def declA (dr : List (Decl .impure)) (ss : List Sk) (F : Name → List Bool) (Yv : Name → List FVarId)
    (Cs Bs : List Name) (d : Decl .impure) : Bool :=
  match d.value, d.params.toList.mapM (fun p => rtyOf p.type) with
  | .code b, .ok tys =>
    tys.all (fun t => decide (t = .obj)) && isObjTy d.type && nodupB (declParams d) &&
    !hasSelfTail d.name b && decide ((F d.name).length = d.params.size) &&
    (Yv d.name).all (fun y => !(declParams d).contains y || (selF (F d.name) (declParams d)).contains y) &&
    decide (spR ss d.name = none) && (nmkB b && altRB b) &&
    ownB (progO dr ss) F Cs Bs (spR ss) (Yv d.name) [] (tParams [] (declParams d))
      (selT (F d.name) (declParams d)) [] [] [] 0 0 b
  | _, _ => false

/-- **The check of a counted program with arrays.** -/
def rcFragA (dr : List (Decl .impure)) (ss : List Sk) (F : Name → List Bool) (Yv : Name → List FVarId)
    (Cs Bs : List Name) : Bool :=
  dr.all (fun d => match (progO dr ss).decl? d.name with
    | some d' => decide (d'.name = d.name) && declA dr ss F Yv Cs Bs d'
    | none => false) &&
  ss.all (fun s => xOK dr (xnA ss) (skName s) && skOK F s &&
    decide (ss.find? (fun s' => skName s' == skName s) = some s)) &&
  arrMem.all (fun e => xOK dr (xnA ss) e.name && decide (F e.name = e.fl) &&
    decide (spR ss e.name = none)) &&
  (((progO dr ss).arity? arrN).isNone && ((progO dr ss).arity? bytN).isNone) &&
  Cs.all (fun g => decide (g ∈ dr.map (·.name)) && decide (0 < arA dr ss g) && decide (arA dr ss g < 8190) &&
    decide (F g = List.replicate (arA dr ss g) true)) &&
  Bs.all (fun f => decide (f ∈ natPrimsC)) &&
  nodupS (namesA dr ss Cs Bs) &&
  (namesA dr ss Cs Bs).all (fun s => decide (s ∉ rcNames) && decide (s ∉ rtNames))

variable {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
  {Cs Bs : List Name}

/-- The facts of the check of a declaration. -/
structure DeclA (dr : List (Decl .impure)) (ss : List Sk) (F : Name → List Bool) (Yv : Name → List FVarId)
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
  nmk : nmkB b = true
  alt : altRB b = true
  own : Live.Reu.OSyn (progO dr ss) F Cs Bs (spR ss) (Yv d.name) [] (tParams [] (declParams d))
    (selT (F d.name) (declParams d)) [] [] [] 0 0 b

theorem declA_sound {d : Decl .impure} (h : declA dr ss F Yv Cs Bs d = true) :
    ∃ b tys, DeclA dr ss F Yv Cs Bs d b tys := by
  unfold declA at h
  split at h
  · rename_i b tys hb htys
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h9, h10⟩, h8⟩ := h
    refine ⟨b, tys, hb, htys, h1, isObjTy_sound h2, nodupB_sound h3, h4, h5, fun y hy hyp => ?_, h7, h9, h10,
      ownB_sound _ _ _ _ _ _ _ _ _ h8⟩
    have := h6 y hy
    simpa [hyp] using this
  · cases h

/-- The facts of the check of a program. -/
structure FragA (dr : List (Decl .impure)) (ss : List Sk) (F : Name → List Bool) (Yv : Name → List FVarId)
    (Cs Bs : List Name) : Prop where
  decl : ∀ d ∈ dr, ∃ d' ∈ dr, (progO dr ss).decl? d.name = some d' ∧ d'.name = d.name ∧
    ∃ b tys, DeclA dr ss F Yv Cs Bs d' b tys
  sk : ∀ s ∈ ss, (∀ pf, XOK dr (xsA pf ss) (xSk s)) ∧ skOK F s = true ∧
    ss.find? (fun s' => skName s' == skName s) = some s
  mem : ∀ e ∈ arrMem, (∀ pf, XOK dr (xsA pf ss) (xMem pf e)) ∧ F e.name = e.fl ∧ spR ss e.name = none
  arr : ∀ g, opN g = true → (progO dr ss).arity? g = none
  clo : ∀ g ∈ Cs, g ∈ dr.map (·.name) ∧ 0 < arA dr ss g ∧ arA dr ss g < 8190 ∧
    F g = List.replicate (arA dr ss g) true
  prim : ∀ f ∈ Bs, f ∈ natPrimsC
  nodup : (namesA dr ss Cs Bs).Nodup
  names : ∀ s ∈ namesA dr ss Cs Bs, s ∉ rcNames ∧ s ∉ rtNames

theorem mem_xSk {pf : Name → List IVal → Option IVal} {s : Sk} (h : s ∈ ss) : xSk s ∈ xsA pf ss :=
  List.mem_append_left _ (List.mem_map_of_mem h)

theorem mem_xMem {pf : Name → List IVal → Option IVal} {e : MemCall} (h : e ∈ arrMem) : xMem pf e ∈ xsA pf ss :=
  List.mem_append_right _ (List.mem_map_of_mem h)

/-- A function that the emitter supplies is one of reset and reuse or one of arrays. -/
theorem xsA_cases {pf : Name → List IVal → Option IVal} {x : Xd} (h : x ∈ xsA pf ss) :
    (∃ s ∈ ss, x = xSk s) ∨ ∃ e ∈ arrMem, x = xMem pf e := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h; exact .inl ⟨s, hs, rfl⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h; exact .inr ⟨e, he, rfl⟩

theorem rcFragA_sound (h : rcFragA dr ss F Yv Cs Bs = true) : FragA dr ss F Yv Cs Bs := by
  simp only [rcFragA, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hds, hss⟩, hms⟩, har⟩, hCs⟩, hBs⟩, hnd⟩, hnm⟩ := h
  have hX : ∀ pf, ∀ x ∈ xsA pf ss, XOK dr (xsA pf ss) x := fun pf x hx => by
    refine xOK_sound hx ?_
    rw [xsA_names]
    rcases xsA_cases hx with ⟨s, hs, rfl⟩ | ⟨e, he, rfl⟩
    · exact (hss s hs).1.1
    · exact (hms e he).1.1
  refine ⟨fun d hd => ?_, fun s hs => ⟨fun pf => hX pf _ (mem_xSk hs), (hss s hs).1.2, (hss s hs).2⟩,
    fun e he => ⟨fun pf => hX pf _ (mem_xMem he), (hms e he).1.2, (hms e he).2⟩,
    opN_both (Option.isNone_iff_eq_none.1 har.1) (Option.isNone_iff_eq_none.1 har.2), fun g hg => ?_, hBs, nodupS_sound hnd, hnm⟩
  · have h1 := hds d hd
    split at h1
    · rename_i d' hd'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      rcases progX_mem hd' with ⟨hm, -⟩ | ⟨x, hx, -, he⟩
      · exact ⟨d', hm, hd', h1.1, declA_sound h1.2⟩
      · exact absurd he ((hX _ x hx).name d hd).1
    · cases h1
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hCs g hg
    exact ⟨h1, h2, h3, h4⟩

theorem FragA.phi (h : FragA dr ss F Yv Cs Bs) : PhiP (progO dr ss) (progG dr ss) := phiP_prog h.arr

/-- A reset or reuse function that is no runtime function of the rules for tokens is a `reuseD`. -/
theorem spR_noneA {s : Sk} (h : ss.find? (fun s' => skName s' == skName s) = some s) (hs : spR ss (skName s) = none) :
    ∃ t n, s = .reuseD t n := by
  unfold spR at hs
  rw [h] at hs
  cases s with
  | reset n M => cases hs
  | reuse t n => cases hs
  | reuseD t n => exact ⟨t, n, rfl⟩

/-- A call of a `reuseD` returns the constructor of its other arguments. -/
theorem reuseD_inv (h : FragA dr ss F Yv Cs Bs) {t n : Nat} (hs : Sk.reuseD t n ∈ ss) {k : Nat} {vs : List IVal} {w : IVal}
    (hc : callDecl (progO dr ss) k (RCB.reuseName t n) vs = .ok w) :
    ∃ v us, vs = v :: us ∧ skArg 0 0 v = true ∧ us.length = n ∧ w = .ctor (RCB.reuseCI t n) us [] := by
  obtain ⟨hl, hw⟩ := callDecl_x_inv ((h.sk _ hs).1 arrO) (s := xSk (.reuseD t n)) hc
  obtain ⟨v, us, rfl, hv, rfl⟩ := RcMain.Live.Reu.semF_reuseD hw
  exact ⟨v, us, rfl, hv, by simpa [xSk, skArity] using hl, rfl⟩

/-- **The typing premises for the values of a checked counted program.** -/
theorem typA_of_check (h : FragA dr ss F Yv Cs Bs) : TypA (progO dr ss) F Cs Bs (spR ss) (arA dr ss) := by
  refine ⟨?_, ?_, ?_, ?_, h.arr⟩
  · intro f fd ps hs hsp
    rcases progX_mem hs.1 with ⟨hm, rfl⟩ | ⟨x, hx, rfl, rfl⟩
    · obtain ⟨d', -, hd', hn, b, tys, hd⟩ := h.decl fd hm
      rw [hs.1] at hd'; cases hd'
      exact .inl ⟨b, hd.val, ⟨_, _, _, _, _, _, _, _, hd.own⟩, hd.nmk⟩
    · rcases xsA_cases hx with ⟨s, hsm, rfl⟩ | ⟨e, he, rfl⟩
      · obtain ⟨t, n, rfl⟩ := spR_noneA (h.sk s hsm).2.2 hsp
        refine .inr fun k vs w hvs hc => ?_
        obtain ⟨v, us, rfl, -, -, rfl⟩ := reuseD_inv h hsm hc
        have hok := (h.sk _ hsm).2.1
        simp only [skOK, Bool.and_eq_true, decide_eq_true_eq] at hok
        exact .ctor _ _ (reuseCI_ne _ _) hok.1.1.1 rfl rfl fun o ho => hvs o (List.mem_cons_of_mem _ ho)
      · exact .inr fun k vs w hvs hc => arrO_cval (callDecl_x_inv ((h.mem e he).1 arrO) hc).2 hvs
  · intro g hg
    obtain ⟨h1, h2, -, -⟩ := h.clo g hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h1
    obtain ⟨d', -, hd', hn, b, tys, hdr⟩ := h.decl d hd
    have hs : SigT (progO dr ss) d.name d' tys .obj := ⟨hd', ⟨b, hdr.val⟩, hdr.htys, hdr.res⟩
    have har : (progO dr ss).arity? d.name = some (arA dr ss d.name) := by
      simp [arA, IProg.arity?, hd']
    refine ⟨by rw [← hn]; exact hdr.sp, ⟨d', tys, hs⟩, har, fun fd ps hs' => ?_⟩
    obtain rfl := sigT_unique hs hs'
    have := mapM_rtyOf_length _ _ hdr.htys
    simp only [Array.length_toList] at this
    simp [arA, IProg.arity?, hd', this]
  · intro f hf ps rt hs n vs w hw
    have hfn := h.prim f hf
    exact primRes_num hfn (callDecl_prim hs.1 (by simp [progO, progX, hfn]) hw)
  · refine ⟨fun f n M hsp k vs w hw => ?_, fun f t n hsp => ?_⟩
    · obtain ⟨hm, rfl⟩ := spR_reset hsp
      obtain ⟨-, hw⟩ := callDecl_x_inv ((h.sk _ hm).1 arrO) (s := xSk (.reset n M)) hw
      exact RcMain.Live.Reu.semF_reset hw
    · obtain ⟨hm, rfl⟩ := spR_reuse hsp
      have hok := (h.sk _ hm).2.1
      simp only [skOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      refine ⟨hok.1.1, fun k v us w hw => ?_⟩
      obtain ⟨-, hw⟩ := callDecl_x_inv ((h.sk _ hm).1 arrO) (s := xSk (.reuse t n)) hw
      simp only [xSk, semF] at hw
      cases hw; rfl

/-! ## Names -/

theorem nameD {d : Decl .impure} (hd : d ∈ dr) : mangle (nameStr d.name) ∈ (namesA dr ss Cs Bs).tail.tail.tail :=
  List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)

theorem nameC {g : Name} (hg : g ∈ Cs) : mangle (nameStr g) ++ "._clo" ∈ (namesA dr ss Cs Bs).tail.tail.tail :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩))

theorem nameB {f : Name} (hf : f ∈ Bs) : mangle (nameStr f) ∈ (namesA dr ss Cs Bs).tail.tail.tail :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, rfl⟩)))

theorem nameS {s : Sk} (hs : s ∈ ss) : mangle (nameStr (skName s)) ∈ (namesA dr ss Cs Bs).tail.tail.tail :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.2 ⟨s, hs, rfl⟩))))

theorem nameE {e : MemCall} (he : e ∈ arrMem) : mangle (nameStr e.name) ∈ (namesA dr ss Cs Bs).tail.tail.tail :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_map.2 ⟨e, he, rfl⟩))))

theorem names_mem {s : String} (h : s ∈ (namesA dr ss Cs Bs).tail.tail.tail) : s ∈ namesA dr ss Cs Bs :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))

/-- The other names of the table are not `pg_apply_1`. -/
theorem FragA.napp (h : FragA dr ss F Yv Cs Bs) {s : String} (hs : s ∈ (namesA dr ss Cs Bs).tail.tail.tail) :
    sym s ≠ sym "pg_apply_1" := fun e =>
  (List.nodup_cons.1 h.nodup).1 (sym_inj e ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))

theorem FragA.nrc (h : FragA dr ss F Yv Cs Bs) {s : String} (hs : s ∈ namesA dr ss Cs Bs) : s ∉ rcNames :=
  (h.names s hs).1

/-- A name that is no name of the program is not in a table with the names of the program. -/
theorem tabA_none {t : List (ByteArray × MFunc)} (hfst : t.map (·.1) = (namesA dr ss Cs Bs).map sym) {s : String}
    (hs : s ∉ namesA dr ss Cs Bs) (fuel : Nat) : (fueled fuel t).find? (fun q => q.1 == sym s) = none := by
  rw [List.find?_eq_none]
  intro q hq
  simp only [beq_iff_eq]
  intro e
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  have : q'.1 ∈ t.map (·.1) := List.mem_map.2 ⟨q', hq', rfl⟩
  rw [hfst] at this
  obtain ⟨s', hs', he⟩ := List.mem_map.1 this
  exact hs (sym_inj (he.trans e) ▸ hs')

/-- What a table of a checked program gives for the name of an entry. -/
theorem tabA_look {t : List (ByteArray × MFunc)} (hfr : FragA dr ss F Yv Cs Bs)
    (hfst : t.map (·.1) = (namesA dr ss Cs Bs).map sym) (fuel : Nat) {s : ByteArray} {fn : MFunc} (hm : (s, fn) ∈ t) :
    (fueled fuel t).find? (fun q => q.1 == s) = some (s, fuel, fn) := by
  have hndt : (t.map (·.1)).Nodup := by
    rw [hfst]
    exact List.Pairwise.map _ (fun _ _ hne e => hne (sym_inj e)) hfr.nodup
  exact fueled_find fuel (find_of_mem hndt hm)

/-! ## The array functions in the knot -/

/-- The budget of the hidden builtins: that of the array function. -/
def pcA (f : Name) (vs : List IVal) : Nat :=
  match arrMem.find? fun e => Name.str e.name "sem" == f with
  | some e => match arrO e.name vs with
    | some w => memCost (vs.map phi) (phi w)
    | none => 0
  | none => 0

theorem pcA_mem : ∀ e ∈ arrMem, ∀ (vs : List IVal) (w : IVal), arrO e.name vs = some w →
    pcA (.str e.name "sem") vs = memCost (vs.map phi) (phi w) := by
  intro e he vs w hw
  have h1 : ∀ e ∈ arrMem, ∃ e', arrMem.find? (fun e' => Name.str e'.name "sem" == Name.str e.name "sem") = some e' ∧
      e'.name = e.name := by
    intro e he
    cases hf : arrMem.find? (fun e' => Name.str e'.name "sem" == Name.str e.name "sem") with
    | none => exact absurd (List.find?_eq_none.1 hf e he) (by simp)
    | some e' =>
      refine ⟨e', rfl, ?_⟩
      have := List.find?_some hf
      simp only [beq_iff_eq, Name.str.injEq, and_true] at this
      exact this
  obtain ⟨e', hf, hn⟩ := h1 e he
  unfold pcA
  rw [hf]
  dsimp only
  rw [hn, hw]

/-- The parameters of an entry are objects, and it has a flag for each. -/
theorem arrMem_ps {e : MemCall} (he : e ∈ arrMem) :
    e.ps = List.replicate e.ps.length .obj ∧ e.rt = .obj ∧ e.fl.length = e.ps.length ∧ e ∈ memCalls := by
  have hm := (List.mem_filter.1 he).1
  refine ⟨List.eq_replicate_iff.2 ⟨rfl, fun t ht => ?_⟩, ?_, ?_, hm⟩
  · have := List.all_eq_true.1 (List.mem_filter.1 he).2 t ht
    simpa using this
  all_goals
    rcases List.mem_append.1 hm with hm | hm
    · simp only [arrMCalls, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · simp only [bytCalls, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem mem_selF_of {α : Type} : ∀ {fl : List Bool} {as : List α} {j : Nat} (h1 : j < fl.length) (h2 : j < as.length),
    fl[j] = false → as[j] ∈ selF fl as
  | b :: fl, a :: as, 0, _, _, h => by
    simp only [List.getElem_cons_zero] at h; subst h; simp [selF]
  | b :: fl, a :: as, j + 1, h1, h2, h => by
    simp only [List.getElem_cons_succ] at h ⊢
    have := mem_selF_of (by simpa using h1) (by simpa using h2) h
    simp only [selF]
    split
    · exact this
    · exact List.mem_cons_of_mem _ this

theorem zip_objs : ∀ (as : List Nat), ((List.replicate as.length RTy.obj).zip as).map (fun x => Arr.argOf x.1 x.2) =
    as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)
  | [] => rfl
  | a :: as => by
    rw [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.map_cons, List.map_cons, zip_objs as]; rfl

variable [NumM] [LiveB] [CntBound]

/-- **The contract of an array function as the specification of a declaration.** -/
theorem callSpecCB_mem (hfr : FragA dr ss F Yv Cs Bs) {call : CallOracle} {e : MemCall} (he : e ∈ arrMem)
    (h : MemFnOK (rtA dr ss) call e) {ar : Name → Nat} :
    CallSpecCB (rtA dr ss).arrs (progG dr ss) call e.name (F e.name) (BfA pcA (progO dr ss) Cs ar e.name)
      (PreA (progO dr ss) Cs ar e.name) := by
  obtain ⟨hps, hrt, hfl, -⟩ := arrMem_ps he
  obtain ⟨hX, hF, -⟩ := hfr.mem e he
  replace hX := hX arrO
  rw [hF]
  refine ⟨fun K U G as Tx vs k m m₀ D hv hinv _ hvl hn hrel has hbor hch hcl hbud hpre => ?_⟩
  obtain ⟨us, rfl, ⟨⟨n, w, hc⟩, hvs⟩, hcost⟩ := BfA_mem (pc := pcA) hpre
  obtain ⟨hl, hw⟩ := callDecl_x_inv hX hc
  have hl' : us.length = e.ps.length := hl
  have hw' : arrO e.name us = some w := hw
  have hcst : memCost (us.map phi) (phi w) ≤ costFA pcA (progO dr ss) e.name us := by
    have h1 := costFA_x (pc := pcA) hX hl hw
    have h2 : pcA (xMem arrO e).hid us = _ := pcA_mem e he us w hw'
    rw [h2] at h1; exact h1
  have hasl : as.length = e.ps.length := by omega
  have hobj : ∀ j (h : j < e.ps.length), e.ps[j] = .obj := fun j h => by
    have h1 : ∀ t ∈ e.ps, t = .obj := fun t ht => by rw [hps] at ht; exact List.eq_of_mem_replicate ht
    exact h1 _ (List.getElem_mem h)
  have hspec := h.spec K U G as Tx (us.map phi) (phi w) k m m₀ D ⟨hv, hinv, hch, hcl⟩ hvl hasl
    (fun j h1 h2 h3 => by
      rw [hobj j h3]
      show RObj _ m₀ _ (UInt64.ofNat as[j]).toNat
      rw [UInt64.toNat_ofNat_of_lt' (has _ (List.getElem_mem h2))]
      exact hrel j h1 h2)
    (fun v hv => by obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv; exact (hvs u hu).sval) has
    (fun j h2 h3 h4 _ hf => hbor _ (mem_selF_of h4 h2 hf)) (arrO_phi he hw') (by omega)
  have hargs : (e.ps.zip as).map (fun x => Arr.argOf x.1 x.2) = as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) := by
    rw [hps, ← hasl]; exact zip_objs as
  rw [hargs, hrt] at hspec
  refine hspec.mono ?_
  rintro r ⟨p, hr, hp, U', D', m₀', G', hst, hk, hrv, ht⟩
  refine ⟨phi w, ⟨n, phi_call hfr.phi hc⟩, phi_firstClass.2 (arrO_cval hw' hvs).firstClass, p, hr, hp, U', m₀', D', G',
    hst.view, hst.inv, hk, ?_, hst.heap, hst.closed, ht⟩
  have h1 : RObj (rtA dr ss).arrs m₀' (phi w) (UInt64.ofNat p).toNat := hrv
  rwa [UInt64.toNat_ofNat_of_lt' hp] at h1

/-- The specifications of the functions that the emitter supplies, for an oracle. -/
structure ExA (R : RtCtx) (Pe Pg : IProg) (F : Name → List Bool) (Cs : List Name) (ss : List Sk)
    (ar : Name → Nat) (c : CallOracle) : Prop where
  reset : ∀ f n M, spR ss f = some (.reset n M) → ResetSpecC c f n M
  reuse : ∀ f t n, spR ss f = some (.reuse t n) → ReuseSpecC R c f t n
  reuseD : ∀ t n, Sk.reuseD t n ∈ ss → CallSpecCB R Pg c (RCB.reuseName t n) (F (RCB.reuseName t n))
    (BfA pcA Pe Cs ar (RCB.reuseName t n)) (PreA Pe Cs ar (RCB.reuseName t n))
  mem : ∀ e ∈ arrMem, CallSpecCB R Pg c e.name (F e.name) (BfA pcA Pe Cs ar e.name) (PreA Pe Cs ar e.name)

variable [NumB] [DecC] {rt : CallOracle} {w : W}

omit [CntBound] in
/-- The base of the array functions at every level of the knot. -/
theorem memBase_knotB (hdm : DecMode) (hal : AlW w) (hFB : FreeBigOK (rt (sym "pg_free_big"))) {T : MTy → TypeAttr}
    (hT : RcLink.TOK T) (fi : Nat) {fns : List (ByteArray × Nat × MFunc)}
    (hnb : fns.find? (fun q => q.1 == sym "pg_free_big") = none) (n : Nat) : MemBase w (knotB rt w T fi fns n) := by
  obtain ⟨hi, hde, hfr, hall⟩ := knotB_rt (T := T) (fi := fi) (w := w) hdm hal hFB hnb n
  exact ⟨hall, hfr, incOK_emitted hT (fun m => by rw [hall]; exact pgAlloc_max_fail _ rfl) fi hi,
    decOK_emitted hT hfr fi hde⟩

/-- **The array functions meet their contracts at every level of the knot.** -/
theorem memFn_knotB [HasArr] {R : RtCtx} [CntR R] (hdm : DecMode) (hal : AlW w)
    (hFB : FreeBigOK (rt (sym "pg_free_big"))) {T : MTy → TypeAttr} (hT : RcLink.TOK T) (fi fuel : Nat)
    {fns : List (ByteArray × Nat × MFunc)} (hnb : fns.find? (fun q => q.1 == sym "pg_free_big") = none)
    (hx : fns.find? (fun q => q.1 == sym "pg_arr_excl") = some (sym "pg_arr_excl", fuel, ArrFn.exclFn))
    (hy : fns.find? (fun q => q.1 == sym "pg_bytes_excl") = some (sym "pg_bytes_excl", fuel, BytFn.exclFn))
    {e : MemCall} (he : e ∈ memCalls)
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr e.name))) = some (sym (mangle (nameStr e.name)), fuel, e.code))
    (hnm : mangle (nameStr e.name) ∉ rcNames) (hap : sym (mangle (nameStr e.name)) ≠ sym "pg_apply_1") (n : Nat) :
    MemFnOK R (knotB rt w T fi fns n) e := by
  have hB := memBase_knotB (rt := rt) hdm hal hFB hT fi hnb
  have h1 : sym "pg_arr_excl" ≠ sym "pg_inc" := sym_ne (by decide)
  have h2 : sym "pg_arr_excl" ≠ sym "pg_dec" := sym_ne (by decide)
  have h3 : sym "pg_arr_excl" ≠ sym "pg_free" := sym_ne (by decide)
  have h4 : sym "pg_arr_excl" ≠ sym "pg_alloc" := sym_ne (by decide)
  have h5 : sym "pg_arr_excl" ≠ sym "pg_apply_1" := sym_ne (by decide)
  have hX : ∀ n, ExclOK R (knotB rt w T fi fns n) := by
    intro n
    cases n with
    | zero =>
      intro K U G Tx a k va xs m m₀ D _ _ _ _ _ _
      rw [knotB_zero_fn h1 h2 h3 h4]; exact .inl ⟨none, rfl⟩
    | succ n =>
      have hb := hB n
      exact exclOK_emitted hT hb.alloc hb.free hb.inc hb.dec fuel fun a m => knotB_succ_fn h1 h2 h3 h4 h5 hx a m
  have g1 : sym "pg_bytes_excl" ≠ sym "pg_inc" := sym_ne (by decide)
  have g2 : sym "pg_bytes_excl" ≠ sym "pg_dec" := sym_ne (by decide)
  have g3 : sym "pg_bytes_excl" ≠ sym "pg_free" := sym_ne (by decide)
  have g4 : sym "pg_bytes_excl" ≠ sym "pg_alloc" := sym_ne (by decide)
  have g5 : sym "pg_bytes_excl" ≠ sym "pg_apply_1" := sym_ne (by decide)
  have hY : ∀ n, ExclB (knotB rt w T fi fns n) := by
    intro n
    cases n with
    | zero =>
      intro K U G Tx a k bs m m₀ D _ _ _ _
      rw [knotB_zero_fn g1 g2 g3 g4]; exact .inl ⟨none, rfl⟩
    | succ n =>
      have hb := hB n
      exact exclB_emitted hT hb.alloc hb.free hb.dec fuel fun a m => knotB_succ_fn g1 g2 g3 g4 g5 hy a m
  obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound hnm
  cases n with
  | zero =>
    refine ⟨fun K U G as Tx vs w k m m₀ D _ _ _ _ _ _ _ _ _ => ?_⟩
    rw [knotB_zero_fn n1 n2 n3 n4]; exact .inl ⟨none, rfl⟩
  | succ n => exact entryOK hT (hB n) (hX n) (hY n) fuel he fun a m => knotB_succ_fn n1 n2 n3 n4 hap hf a m

/-- **The functions that the emitter supplies meet their specifications at every level of the knot.** -/
theorem exA_knot [HasArr] (hdm : DecMode) (hal : AlW w) (hFB : FreeBigOK (rt (sym "pg_free_big")))
    {T : MTy → Veir.TypeAttr} (hT : RcLink.TOK T) (fi fuel : Nat) (hfr : FragA dr ss F Yv Cs Bs)
    {t : List (ByteArray × MFunc)} (hfst : t.map (·.1) = (namesA dr ss Cs Bs).map sym)
    (hbig : "pg_free_big" ∉ namesA dr ss Cs Bs)
    (htS : ∀ s ∈ ss, (sym (mangle (nameStr (skName s))), skFn s) ∈ t)
    (htX : (sym "pg_arr_excl", ArrFn.exclFn) ∈ t) (htY : (sym "pg_bytes_excl", BytFn.exclFn) ∈ t)
    (htM : ∀ e ∈ arrMem, (sym (mangle (nameStr e.name)), e.code) ∈ t) (n : Nat) :
    ExA (rtA dr ss).arrs (progO dr ss) (progG dr ss) F Cs ss (arA dr ss) (knotB rt w T fi (fueled (fuel + 4) t) n) := by
  obtain ⟨sg8, hT8⟩ := hT.int 8
  obtain ⟨sg16, hT16⟩ := hT.int 16
  obtain ⟨sg, hT32⟩ := hT.int 32
  obtain ⟨pa, hTp⟩ := hT.ptr
  have hnb := tabA_none hfst hbig (fuel + 4)
  have hlook : ∀ s fn, (s, fn) ∈ t → (fueled (fuel + 4) t).find? (fun q => q.1 == s) = some (s, fuel + 4, fn) :=
    fun s fn hm => tabA_look hfr hfst (fuel + 4) hm
  have hmem : ∀ e ∈ arrMem, CallSpecCB (rtA dr ss).arrs (progG dr ss) (knotB rt w T fi (fueled (fuel + 4) t) n) e.name
      (F e.name) (BfA pcA (progO dr ss) Cs (arA dr ss) e.name) (PreA (progO dr ss) Cs (arA dr ss) e.name) := fun e he =>
    callSpecCB_mem hfr he (memFn_knotB hdm hal hFB hT fi (fuel + 4) hnb (hlook _ _ htX) (hlook _ _ htY) (arrMem_ps he).2.2.2
      (hlook _ _ (htM e he)) (hfr.nrc (names_mem (nameE he))) (hfr.napp (nameE he)) n)
  cases n with
  | zero =>
    have h0 : ∀ s ∈ ss, ∀ a m, knotB rt w T fi (fueled (fuel + 4) t) 0 (sym (mangle (nameStr (skName s)))) a m = .fail none :=
      fun s hs a m => by
        obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hfr.nrc (names_mem (nameS hs)))
        exact knotB_zero_fn n1 n2 n3 n4 a m
    refine ⟨fun f n M hsp => ⟨?_⟩, fun f t n hsp => ⟨?_⟩, fun t n hm => ⟨?_⟩, hmem⟩
    · intros
      obtain ⟨hm, rfl⟩ := spR_reset hsp
      rw [h0 _ hm]; exact .inl ⟨none, rfl⟩
    · intros
      obtain ⟨hm, rfl⟩ := spR_reuse hsp
      rw [h0 _ hm]; exact .inl ⟨none, rfl⟩
    · intros
      have := h0 _ hm
      simp only [skName] at this
      rw [this]; exact .inl ⟨none, rfl⟩
  | succ n =>
    obtain ⟨hi, hde, hfree, hall⟩ := knotB_rt (T := T) (fi := fi) (w := w) hdm hal hFB hnb n
    have hs : ∀ s ∈ ss, ∀ a m, knotB rt w T fi (fueled (fuel + 4) t) (n + 1) (sym (mangle (nameStr (skName s)))) a m =
        runFuncCFG T (knotB rt w T fi (fueled (fuel + 4) t) n) (fuel + 4) (skFn s) a m := fun s hs a m => by
      obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hfr.nrc (names_mem (nameS hs)))
      exact knotB_succ_fn n1 n2 n3 n4 (hfr.napp (nameS hs)) (hlook _ _ (htS s hs)) a m
    refine ⟨fun f n M hsp => ?_, fun f t n hsp => ?_, fun t n hm => ?_, hmem⟩
    · obtain ⟨hm, rfl⟩ := spR_reset hsp
      have hok := (hfr.sk _ hm).2.1
      simp only [skOK, decide_eq_true_eq] at hok
      exact resetSpecC hT8 hT32 hT16 hTp (fun m => by rw [hall]; exact pgAlloc_max_fail _ rfl) fi fi (fuel + 1)
        hi hde hfree hok (fun a m => hs _ hm a m)
    · obtain ⟨hm, rfl⟩ := spR_reuse hsp
      have hok := (hfr.sk _ hm).2.1
      simp only [skOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact reuseSpecC hall (fuel + 2) hok.1.1 hok.1.2 hok.2 (fun a m => hs _ hm a m)
    · have hok := (hfr.sk _ hm).2.1
      simp only [skOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨ht, hn⟩, h0⟩, hF⟩ := hok
      have hsp := reuseLitD_callSpecCB (R := (rtA dr ss).arrs) (Pg := progG dr ss) (ci := RCB.reuseCI t n) (n := n)
        (Bf := BfA pcA (progO dr ss) Cs (arA dr ss) (RCB.reuseName t n)) hT8 hT32 hT16 hTp fi hde hfree hall (fr := fuel)
        (fun a m => hs _ hm a m) (fun v vs h1 h2 => ?_) h0 hn ht rfl rfl rfl (plain_arrs (reuseCI_ne _ _))
      · rw [hF]
        refine ⟨fun K U G as Tx vs k m m₀ D hv hinv hgl hvl hln hrel has hbor hch hcl hbud hpre => ?_⟩
        refine hsp.spec K U G as Tx vs k m m₀ D hv hinv hgl hvl hln hrel has hbor hch hcl hbud ?_
        obtain ⟨us, rfl, ⟨kn, w, hc⟩, hvs⟩ := hpre
        obtain ⟨v₀, us', rfl, hv0, -, -⟩ := reuseD_inv hfr hm hc
        obtain ⟨hra, hpl⟩ := (hvs v₀ List.mem_cons_self).rarg hv0
        refine ⟨phi v₀, us'.map phi, by simp, hra, (SVals_iff _).mpr fun v hv => ?_, fun ci os e => plain_arrs (hpl ci os e)⟩
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
        exact (hvs u (List.mem_cons_of_mem _ hu)).sval
      · refine ⟨0 + 4, ?_⟩
        rw [show RCB.reuseName (RCB.reuseCI t n).cidx n = (xSk (.reuseD t n)).name from rfl]
        refine (callDecl_x ((hfr.sk _ hm).1 primRes) (by simp [xSk, skArity, h2]) 0).trans ?_
        simp [xSk, semF, h1.skArg, Res.ofOption]

/-! ## Every declaration -/

theorem phiE_nil : phiE [] = [] := by simp [phiE]

/-- **`CallSpecCB` for every declaration of a checked counted program with arrays, over any table `t`** with the names and
    functions of the program, at every level of the knot of a world. The budget is that of the evaluation over opaque arrays;
    the precondition is that this evaluation returns. -/
theorem callSpecCB_of_tabA [HasArr] (hdm : DecMode) (hal : AlW w) (hC : RtCnt cntRep rt)
    (hFB : FreeBigOK (rt (sym "pg_free_big"))) {T : MTy → Veir.TypeAttr} (hT : RcLink.TOK T) (fi fuel : Nat)
    (h : rcFragA dr ss F Yv Cs Bs = true) (hcomp : compBA dr ss = true)
    (hbig : "pg_free_big" ∉ namesA dr ss Cs Bs) {t : List (ByteArray × MFunc)}
    (hfst : t.map (·.1) = (namesA dr ss Cs Bs).map sym) (ht : ∀ q ∈ tableA dr ss Cs Bs, q ∈ t) :
    ∀ n, ∀ g ∈ dr.map (·.name), CallSpecCB (rtA dr ss).arrs (progG dr ss)
      (knotB rt w T fi (fueled (fuel + 4) t) n) g (F g) (BfA pcA (progO dr ss) Cs (arA dr ss) g)
      (PreA (progO dr ss) Cs (arA dr ss) g) := by
  obtain ⟨sg8, hT8⟩ := hT.int 8
  obtain ⟨sg16, hT16⟩ := hT.int 16
  obtain ⟨sg, hT32⟩ := hT.int 32
  obtain ⟨pa, hTp⟩ := hT.ptr
  have hfr := rcFragA_sound h
  have htyp := typA_of_check hfr
  have hphi := hfr.phi
  have hnb := tabA_none hfst hbig (fuel + 4)
  have hlook : ∀ s fn, (s, fn) ∈ tableA dr ss Cs Bs →
      (fueled (fuel + 4) t).find? (fun q => q.1 == s) = some (s, fuel + 4, fn) :=
    fun s fn hm => tabA_look hfr hfst (fuel + 4) (ht _ hm)
  have tT : ∀ {q : ByteArray × MFunc}, q ∈ (tableA dr ss Cs Bs).tail.tail.tail → q ∈ tableA dr ss Cs Bs := fun h =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have htD : ∀ d ∈ dr, (sym (mangle (nameStr d.name)), (compCA dr ss d).getD default) ∈ tableA dr ss Cs Bs := fun d hd =>
    tT (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))
  have htC : ∀ g ∈ Cs, (sym (mangle (nameStr g) ++ "._clo"), cloLitN (mangle (nameStr g)) (arA dr ss g)) ∈
      tableA dr ss Cs Bs := fun g hg =>
    tT (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)))
  have htB : ∀ f ∈ Bs, (sym (mangle (nameStr f)), (primLit f).getD default) ∈ tableA dr ss Cs Bs := fun f hf =>
    tT (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, rfl⟩))))
  have htS : ∀ s ∈ ss, (sym (mangle (nameStr (skName s))), skFn s) ∈ tableA dr ss Cs Bs := fun s hs =>
    tT (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.2 ⟨s, hs, rfl⟩)))))
  have htM : ∀ e ∈ arrMem, (sym (mangle (nameStr e.name)), e.code) ∈ tableA dr ss Cs Bs := fun e he =>
    tT (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.2 ⟨e, he, rfl⟩)))))
  have hrt : ∀ s ∈ cntNames, (fueled (fuel + 4) t).find? (fun q => q.1 == sym s) = none :=
    fun s hs => tabA_none hfst (fun hs' => (hfr.names _ hs').2 ((by decide : ∀ s ∈ cntNames, s ∈ rtNames) s hs)) _
  have hprim : ∀ n, ∀ f ∈ Bs, ∀ ps ty, PrimSig (progG dr ss) f ps ty →
      PrimSpecC (rtA dr ss).arrs (progG dr ss) (knotB rt w T fi (fueled (fuel + 4) t) n) f ps ty := by
    intro n f hf ps ty hs
    have h1 := hfr.prim f hf
    exact primSpecC_knotB (Pg := progG dr ss) rfl hC hrt h1 (by simp [progG, progX, h1])
      (fun fn hfn => hlook _ _ (by have := htB f hf; rwa [hfn] at this))
      (hfr.nrc (names_mem (nameB hf))) (hfr.napp (nameB hf)) hs n
  have hA : ∀ n, (∀ m < n, ∀ g ∈ dr.map (·.name), CallSpecCB (rtA dr ss).arrs (progG dr ss)
        (knotB rt w T fi (fueled (fuel + 4) t) m) g (F g) (BfA pcA (progO dr ss) Cs (arA dr ss) g)
        (PreA (progO dr ss) Cs (arA dr ss) g)) →
      ApplySpecC (rtA dr ss).arrs (progG dr ss) (knotB rt w T fi (fueled (fuel + 4) t) n)
        (PapBudget (arA dr ss) (BfA pcA (progO dr ss) Cs (arA dr ss)))
        (PapPre Cs (arA dr ss) (PreA (progO dr ss) Cs (arA dr ss))) :=
    applySpecC_knotB hdm hal hFB hT8 hT32 hT16 hTp fi _ Cs (arA dr ss) F _ _ hnb
      (fun g hg => by rw [hphi.arity]; exact (htyp.clos g hg).2.2.1) (fun g hg => (hfr.clo g hg).1)
      (fun g hg => (hfr.clo g hg).2.2.2) (fun _ => ⟨_, _, hlook _ _ List.mem_cons_self⟩)
      (fun g hg => ⟨_, _, hlook _ _ (htC g hg)⟩) (fun g hg => (hfr.clo g hg).2.1) (fun g hg => hfr.napp (nameC hg))
      (fun g hg => rcNames_sound (hfr.nrc (names_mem (nameC hg)))) (fun _ _ => rfl) (fun g hg => (hfr.clo g hg).2.2.1)
  refine callSpecCB_knot_groupJA hdm hal hFB hT8 hT32 hT16 hTp fi (N := false) (R := (rtA dr ss).arrs)
    (fueled (fuel + 4) t) (dr.map (·.name)) (arA dr ss) F
    (BfA pcA (progO dr ss) Cs (arA dr ss)) (PreA (progO dr ss) Cs (arA dr ss))
    (ProgAx (rtA dr ss).arrs (progG dr ss) Cs Bs (arA dr ss) (BfA pcA (progO dr ss) Cs (arA dr ss))
      (PreA (progO dr ss) Cs (arA dr ss)) (ExA (rtA dr ss).arrs (progO dr ss) (progG dr ss) F Cs ss (arA dr ss)))
    rfl hnb (fun g hg => by obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hg; exact hfr.napp (nameD hd)) ?_
    (fun n hP => ⟨hA n hP, hprim n, exA_knot hdm hal hFB hT fi fuel hfr hfst hbig (fun s hs => ht _ (htS s hs))
      (ht _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (ht _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (fun e he => ht _ (htM e he)) n⟩)
  intro g hg
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hg
  obtain ⟨d', hm', hd', hn, b, tys, hdr⟩ := hfr.decl d hd
  rw [← hn] at hd' ⊢
  obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hfr.nrc (names_mem (nameD (ss := ss) (Cs := Cs) (Bs := Bs) hm')))
  obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hcomp d' hm')
  have hc : ∃ ms', Compiler.compileDecl (progG dr ss) {} d' false = .ok (fn, ms') := by
    unfold compCA at hfn
    split at hfn
    · rename_i fn' ms' hc; cases hfn; exact ⟨ms', hc⟩
    · cases hfn
  obtain ⟨ms', hc⟩ := hc
  have htd : (sym (mangle (nameStr d'.name)), fn) ∈ tableA dr ss Cs Bs := by
    have := htD d' hm'
    rwa [hfn] at this
  have htl : tys.length = d'.params.size := by simpa using mapM_rtyOf_length _ _ hdr.htys
  refine ⟨d', fn, b, tys, {}, ms', fuel + 4, Yv d'.name, (hphi.decl _).trans hd', hdr.val, hdr.htys, hdr.obj, hdr.res,
    hdr.self, hdr.nodup, hc, hlook _ _ htd, n1, n2, n3, n4, by simp [arA, IProg.arity?, hd'], hdr.fl, hdr.bor, ?_⟩
  intro c hspecs hax vs hlen _ hpre k
  obtain ⟨us, rfl, ⟨⟨n, w, hcall⟩, hvs⟩, hcost⟩ := BfA_mem (pc := pcA) hpre
  rw [List.length_map] at hlen
  cases n with
  | zero => simp [callDecl] at hcall
  | succ n =>
    have hcall' := hcall
    simp only [callDecl, hd', hdr.val, hlen, beq_self_eq_true, ite_true] at hcall'
    have hcost' : costFA pcA (progO dr ss) d'.name us =
        costCodeA pcA (progO dr ss) n (bindParams [] (declParams d') us) b := by
      rw [← costCallA_eq pcA _ hcall]
      simp only [costCallA, hd', hdr.val, hlen, beq_self_eq_true, ite_true]
    have hS : SpecA pcA (rtA dr ss).arrs (progO dr ss) (progG dr ss) F c Cs Bs (spR ss) (arA dr ss) := by
      refine ⟨fun f fd ps hs hsp => ?_, hax.2.2.reset, hax.2.2.reuse, hax.1, hax.2.1, fun g hg => ?_, htyp, hphi,
        fun ci h => plain_arrs h⟩
      · rcases progX_mem hs.1 with ⟨hm, rfl⟩ | ⟨x, hx, rfl, rfl⟩
        · exact hspecs _ (List.mem_map.2 ⟨fd, hm, rfl⟩)
        · rcases xsA_cases hx with ⟨s, hsm, rfl⟩ | ⟨e, he, rfl⟩
          · obtain ⟨t, n, rfl⟩ := spR_noneA (hfr.sk s hsm).2.2 hsp
            exact hax.2.2.reuseD t n hsm
          · exact hax.2.2.mem e he
      · exact ⟨rfl, rfl, by have := (hfr.clo g hg).2.2.1; omega⟩
    rw [← phiE_nil, ← phiE_bind]
    exact frag_of_ownA hS hdr.own hdr.alt hdr.nmk n w [] _ _ _ [] (fun _ h => h)
      (fun _ h => by cases h)
      (fun y _ t ht => by rw [tParams_find] at ht; split at ht <;> simp_all [TEnv.find])
      (invA_decl htl hdr.obj hdr.nodup hlen hvs)
      (Dom.params (fun x h => by simp [TEnv.find] at h) (by simpa [declParams] using hlen.symm)) hcall'
      (Nat.le_of_eq (hcost'.symm.trans hcost))

end PureVeir.Proof.RcMain.Free.Reu.ArrS
