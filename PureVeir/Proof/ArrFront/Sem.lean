module

public import PureVeir.Proof.ArrFront.Typ
public import PureVeir.Proof.ArrFront.BytSem
public import PureVeir.Proof.ArrMain.Entry
public import PureVeir.Proof.RcReuse.Sem
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all PureVeir.Compiler.ArrMain
import all PureVeir.Semantics.Builtins
import all Lean.Compiler.LCNF.Basic

/-!
# The counted program with the meaning of the array functions

The text of `RcReuse/Sem.lean` for any list `xs` of functions that the emitter supplies: an entry `Xd` has a name, a number
of parameters and a meaning. `progX dr xs` has the declarations `dr` and one declaration for each entry, whose body calls a
hidden builtin with the meaning. `callDecl_x` is the evaluation of a call.

The entries are the reset and reuse functions `ss` and the array functions `arrMem`, which are the entries of `memCalls`
without a machine word among their parameters. The array functions have two meanings: `arrO` on opaque arrays, for the
program `progO` that is evaluated, and the λpure builtin `primRes`, for the program `progG` of the simulation. **`phiP_prog`**:
the two programs are related by `phi`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.ArrF

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Reu (Sk skName skArity semF)
open PureVeir.Proof.RcMain.Free.Arr (arrOfI?_arrI)

/-! ## Functions that the emitter supplies -/

/-- A function that the emitter supplies: its name, the number of its parameters, its meaning. -/
structure Xd where
  name : Name
  arity : Nat
  sem : List IVal → Option IVal

/-- The builtin that the body calls. -/
def Xd.hid (s : Xd) : Name := .str s.name "sem"

/-- The parameters. -/
def Xd.ps (s : Xd) : List FVarId := (List.range s.arity).map fun i => ⟨.num (s.name ++ `p) i⟩

/-- The declaration: a signature on objects, and a body with the meaning `sem`. -/
def Xd.decl (s : Xd) : Decl .impure :=
  let r : FVarId := ⟨.str s.name "r"⟩
  { name := s.name, levelParams := [], type := RCB.objTy,
    params := (s.ps.map fun p =>
      ({ fvarId := p, binderName := `p, type := RCB.objTy, borrow := false } : Param .impure)).toArray,
    safe := true, inlineAttr? := none,
    value := .code (.let { fvarId := r, binderName := `r, type := RCB.objTy,
                           value := LetValue.fap s.hid (s.ps.map Arg.fvar).toArray } (.return r)) }

/-- **The counted program** of the declarations `dr` and the functions `xs`. -/
def progX (dr : List (Decl .impure)) (xs : List Xd) : IProg :=
  { decl? := (IProg.ofDecls (dr ++ xs.map Xd.decl)).decl?,
    prim? := fun f => if f ∈ natPrimsC then impurePrims false f
      else (xs.find? fun s => s.hid == f).map fun s => (s.arity, s.sem) }

/-- What the check asks of the names `ns` of the functions, for one of them: its declaration is found, and so is its
    meaning. -/
def xOK (dr : List (Decl .impure)) (ns : List Name) (n : Name) : Bool :=
  (dr.all fun d => d.name != n && d.name != Name.str n "sem") &&
  (ns.all fun n' => n' != Name.str n "sem") && ((ns.filter fun n' => n' == n).length == 1) &&
  decide (Name.str n "sem" ∉ natPrimsC)

theorem find_of_one {α : Type _} {p : α → Bool} : ∀ {xs : List α} {s : α}, s ∈ xs → p s = true →
    (xs.filter p).length = 1 → xs.find? p = some s
  | x :: xs, s, hs, hp, hl => by
    rw [List.find?_cons]
    by_cases hx : p x = true
    · simp only [hx, List.filter_cons, ite_true, List.length_cons, Nat.add_eq_right] at hl ⊢
      rcases List.mem_cons.1 hs with rfl | hs
      · rfl
      · have := List.mem_filter.2 ⟨hs, hp⟩
        rw [List.eq_nil_of_length_eq_zero hl] at this; cases this
    · simp only [hx, List.filter_cons] at hl ⊢
      rcases List.mem_cons.1 hs with rfl | hs
      · exact absurd hp hx
      · exact find_of_one hs hp hl

variable {dr : List (Decl .impure)} {xs : List Xd} {s : Xd}

/-- The facts of `xOK`. -/
structure XOK (dr : List (Decl .impure)) (xs : List Xd) (s : Xd) : Prop where
  mem : s ∈ xs
  name : ∀ d ∈ dr, d.name ≠ s.name ∧ d.name ≠ s.hid
  hidN : ∀ s' ∈ xs, s'.name ≠ s.hid
  find : xs.find? (fun s' => s'.name == s.name) = some s
  hid : xs.find? (fun s' => s'.hid == s.hid) = some s
  prim : s.hid ∉ natPrimsC

theorem xOK_sound (hs : s ∈ xs) (h : xOK dr (xs.map Xd.name) s.name = true) : XOK dr xs s := by
  simp only [xOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq, List.filter_map,
    List.length_map] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h5⟩ := h
  have h4 : xs.filter (fun s' => s'.hid == s.hid) = xs.filter ((fun n' => n' == s.name) ∘ Xd.name) := by
    refine List.filter_congr fun s' _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [Xd.hid, Function.comp_apply, beq_iff_eq, Name.str.injEq, and_true]
  exact ⟨hs, h1, fun s' hs' => h2 _ (List.mem_map_of_mem hs'), find_of_one hs (by simp) h3,
    find_of_one hs (by simp) (by rw [h4]; exact h3), h5⟩

theorem Xd.ps_nodup (s : Xd) : s.ps.Nodup := by
  refine List.Pairwise.map _ (fun i j hij h => hij ?_) List.nodup_range
  simp only [FVarId.mk.injEq] at h
  exact (Name.num.inj h).2

theorem Xd.decl_params (s : Xd) : declParams s.decl = s.ps := by simp [declParams, Xd.decl, Function.comp_def]

theorem Xd.ps_length (s : Xd) : s.ps.length = s.arity := by simp [Xd.ps]

theorem Xd.decl_size (s : Xd) : s.decl.params.size = s.arity := by simp [Xd.decl, Xd.ps]

theorem progX_decl (h : XOK dr xs s) : (progX dr xs).decl? s.name = some s.decl := by
  show (dr ++ xs.map Xd.decl).find? (fun d => d.name == s.name) = _
  rw [List.find?_append, List.find?_eq_none.2 (fun d hd => by simpa using (h.name d hd).1), List.find?_map]
  show ((none : Option _).or ((xs.find? fun s' => s'.name == s.name).map Xd.decl)) = _
  rw [h.find]; rfl

theorem progX_hid (h : XOK dr xs s) : (progX dr xs).decl? s.hid = none ∧
    (progX dr xs).prim? s.hid = some (s.arity, s.sem) := by
  constructor
  · show (dr ++ xs.map Xd.decl).find? (fun d => d.name == s.hid) = _
    rw [List.find?_eq_none]
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · simpa using (h.name d hd).2
    · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hd
      simpa [Xd.decl] using h.hidN s' hs'
  · simp only [progX, h.prim, ite_false, h.hid, Option.map_some]

/-- **The evaluation of a call** of a function of `xs`. -/
theorem callDecl_x (h : XOK dr xs s) {vs : List IVal} (hl : vs.length = s.arity) (n : Nat) :
    callDecl (progX dr xs) (n + 4) s.name vs = .ofOption (s.sem vs) := by
  have hd := progX_decl h
  obtain ⟨hd0, hp0⟩ := progX_hid h
  have hav := argVals_bindParams [] s.ps vs s.ps_nodup (by rw [s.ps_length, hl])
  have hav' : argVals (bindParams [] s.ps vs) (s.ps.map Arg.fvar).toArray = .ok vs := by
    simpa only [argVals] using hav
  have hsz : (s.decl.params.size == vs.length) = true := by rw [s.decl_size, hl]; simp
  simp only [callDecl, hd]
  show (if s.decl.params.size == vs.length then evalCode _ (n + 3) _ _ else _) = _
  rw [ite_eq_left hsz, s.decl_params]
  simp only [evalCode, evalLet, hav',bind, Res.bind, callDecl, hd0, hp0, hl, beq_self_eq_true, ite_true]
  cases s.sem vs with
  | none => rfl
  | some w => simp [Res.ofOption, IEnv.find?_cons]

/-- A call of a function of `xs` that returns has its meaning. -/
theorem callDecl_x_inv (h : XOK dr xs s) {vs : List IVal} {n : Nat} {w : IVal}
    (hc : callDecl (progX dr xs) n s.name vs = .ok w) : vs.length = s.arity ∧ s.sem vs = some w := by
  have hl : vs.length = s.arity := by
    cases n with
    | zero => simp [callDecl] at hc
    | succ n =>
      simp only [callDecl, progX_decl h] at hc
      by_cases hsz : (s.decl.params.size == vs.length) = true
      · rw [s.decl_size] at hsz; simpa using (beq_iff_eq.1 hsz).symm
      · have : s.decl.value = .code (.let _ _) := rfl
        simp only [this, hsz] at hc
        cases hc
  refine ⟨hl, ?_⟩
  have h4 := callDecl_x h hl n
  have h5 := callDecl_mono (progX dr xs) hc (by simp) (show n ≤ n + 4 by omega)
  rw [h5] at h4
  cases hw : s.sem vs with
  | none => rw [hw] at h4; cases h4
  | some w' => rw [hw] at h4; cases h4; rfl

/-- **The budget of a call** of a function of `xs` is at least that of its builtin. -/
theorem costFA_x {pc : Name → List IVal → Nat} (h : XOK dr xs s) {vs : List IVal} {w : IVal}
    (hl : vs.length = s.arity) (hw : s.sem vs = some w) : pc s.hid vs ≤ costFA pc (progX dr xs) s.name vs := by
  have hc := callDecl_x h hl 0
  rw [hw] at hc
  rw [← costCallA_eq pc (progX dr xs) (n := 0 + 4) (w := w) hc]
  have hd := progX_decl h
  obtain ⟨hd0, hp0⟩ := progX_hid h
  have hav := argVals_bindParams [] s.ps vs s.ps_nodup (by rw [s.ps_length, hl])
  have hav' : argVals (bindParams [] s.ps vs) (s.ps.map Arg.fvar).toArray = .ok vs := by
    simpa only [argVals] using hav
  have hsz : (s.decl.params.size == vs.length) = true := by rw [s.decl_size, hl]; simp
  simp only [costCallA, hd]
  show _ ≤ (if s.decl.params.size == vs.length then costCodeA pc _ 3 _ _ else 0)
  rw [ite_eq_left hsz, s.decl_params]
  simp only [costCodeA, costLetA, hav', costCallA, hd0]
  omega

/-- The signature of a function of `xs`. -/
theorem sigT_x (h : XOK dr xs s) :
    SigT (progX dr xs) s.name s.decl (List.replicate s.arity .obj) .obj := by
  have key : ∀ l : List FVarId, (l.map fun p =>
      ({ fvarId := p, binderName := `p, type := RCB.objTy, borrow := false } : Param .impure)).mapM
        (fun p => rtyOf p.type) = .ok (List.replicate l.length .obj) := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.map_cons, List.mapM_cons, ih]; rfl
  refine ⟨progX_decl h, ⟨_, rfl⟩, ?_, rfl⟩
  have := key s.ps
  rw [s.ps_length] at this
  simpa only [Xd.decl, List.toList_toArray] using this

/-- A declaration of the program is one of `dr` or that of a function of `xs`. -/
theorem progX_mem {f : Name} {fd : Decl .impure} (h : (progX dr xs).decl? f = some fd) :
    (fd ∈ dr ∧ fd.name = f) ∨ ∃ s ∈ xs, fd = s.decl ∧ f = s.name := by
  obtain ⟨hm, hn⟩ := IProg.ofDecls_decl h
  rcases List.mem_append.1 hm with hm | hm
  · exact .inl ⟨hm, hn⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hm
    exact .inr ⟨s, hs, rfl, hn.symm⟩

/-! ## The array functions -/

/-- **The array functions that the emitter calls**: the entries of the table whose parameters are objects. -/
def arrMem : List MemCall := memCalls.filter fun e => e.ps.all fun t => decide (t = .obj)

/-- The elements of an opaque array. -/
def opqOf? : IVal → Option (List IVal)
  | .pap g us => if g = arrN then some us else none
  | _ => none

/-- **The meaning of the array functions on opaque arrays**: that of the λpure builtins (`arrayPrimsI`). -/
def arrO : Name → List IVal → Option IVal
  | ``Array.size, vs => match vs with
    | [_, a] => (opqOf? a).map (.num ·.length)
    | _ => none
  | ``Array.getInternal, vs => match vs with
    | [_, a, .num i, _] => (opqOf? a).bind (·[i]?)
    | _ => none
  | ``Array.get!Internal, vs => match vs with
    | [_, d, a, .num i] => (opqOf? a).map (·[i]?.getD d)
    | _ => none
  | ``Array.set, vs => match vs with
    | [_, a, .num i, v, _] => (opqOf? a).map fun us => .pap arrN (us.set i v)
    | _ => none
  | ``Array.set!, vs => match vs with
    | [_, a, .num i, v] => (opqOf? a).map fun us => .pap arrN (us.set i v)
    | _ => none
  | ``Array.push, vs => match vs with
    | [_, a, x] => (opqOf? a).map fun us => .pap arrN (us ++ [x])
    | _ => none
  | ``Array.pop, vs => match vs with
    | [_, a] => (opqOf? a).map fun us => .pap arrN us.dropLast
    | _ => none
  | ``Array.replicate, vs => match vs with
    | [_, .num n, v] => some (.pap arrN (List.replicate n v))
    | _ => none
  | ``Array.mkEmpty, vs => match vs with
    | [_, _] => some (.pap arrN [])
    | _ => none
  | ``Array.emptyWithCapacity, vs => match vs with
    | [_, _] => some (.pap arrN [])
    | _ => none
  | f, vs => (bytSem opqB? bytO f).bind fun p => p.2 vs

/-- The entries on arrays. -/
def arrMemA : List MemCall := arrMCalls.filter fun e => e.ps.all fun t => decide (t = .obj)

/-- An array function is one on arrays or one on byte arrays. -/
theorem arrMem_cases {e : MemCall} (he : e ∈ arrMem) : e ∈ arrMemA ∨ e ∈ bytCalls := by
  rw [arrMem, memCalls, List.filter_append] at he
  exact (List.mem_append.1 he).imp id fun h => (List.mem_filter.1 h).1

/-- An operation on opaque byte arrays. -/
theorem arrO_byt {f : Name} (h : f ∈ bytNames) (vs : List IVal) : arrO f vs = (bytSem opqB? bytO f).bind fun p => p.2 vs := by
  simp only [bytNames, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem opqOf?_some {v : IVal} {us : List IVal} (h : opqOf? v = some us) : v = .pap arrN us := by
  unfold opqOf? at h
  split at h
  · split at h
    · rename_i hg; cases h; rw [hg]
    · cases h
  · cases h

/-- **On opaque arrays the functions do what the λpure builtins do on arrays.** -/
theorem arrO_phi {e : MemCall} (he : e ∈ arrMem) {vs : List IVal} {w : IVal} (h : arrO e.name vs = some w) :
    primRes e.name (vs.map phi) = some (phi w) := by
  rcases arrMem_cases he with he | he
  case inr =>
    have hn := bytCalls_names e he
    rw [arrO_byt hn] at h
    obtain ⟨⟨ar, g⟩, hs, hw⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g', h1, h2⟩ := bytSem_rel relB_phi hs
    obtain ⟨w', h3, rfl⟩ := h2 (listRel_phi vs) hw
    exact (primRes_byt hn h1).2 h3
  simp only [arrMemA, arrMCalls, List.filter_cons, List.filter_nil, List.all_cons, List.all_nil] at he
  simp only [decide_true, Bool.and_self, ite_true, reduceCtorEq, decide_false, Bool.false_and, Bool.and_false, ite_false,
    Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [arrO] at h <;> split at h <;> try (cases h; done)
  all_goals first
    | (rw [Option.map_eq_some_iff] at h
       obtain ⟨us, ho, h⟩ := h
       cases opqOf?_some ho; subst h
       simp [primRes, impurePrims, arrayPrimsI, arrOfI?_arrI, List.map_set, List.map_dropLast]; done)
    | (rw [Option.bind_eq_some_iff] at h
       obtain ⟨us, ho, h⟩ := h
       cases opqOf?_some ho
       simp only [primRes, impurePrims, arrayPrimsI, List.map_cons, List.map_nil, phi_arr, phi_num, Option.orElse,
         arrOfI?_arrI, List.length_cons, List.length_nil, ite_true]
       show ((us.map phi)[_]?) = _
       rw [List.getElem?_map, h]; rfl)
    | (cases h; simp [primRes, impurePrims, arrayPrimsI]; done)

variable {Cs : List Name} {ar : Name → Nat}

/-- The elements of an opaque array of the fragment. -/
theorem _root_.PureVeir.Proof.RcMain.ArrF.CValA.arr_inv {us : List IVal} (h : CValA Cs ar (.pap arrN us)) :
    ∀ u ∈ us, CValA Cs ar u := by
  generalize hz : IVal.pap arrN us = z at h
  cases h with
  | pap _ _ _ hne => cases hz; simp at hne
  | arr _ h => cases hz; exact h
  | byt bs => simp [arrN, bytN] at hz
  | _ => cases hz

/-- The results stay in the fragment of values. -/
theorem arrO_cval {f : Name} {vs : List IVal} {w : IVal} (h : arrO f vs = some w) (hv : ∀ v ∈ vs, CValA Cs ar v) :
    CValA Cs ar w := by
  have hA : ∀ {a : IVal} {us : List IVal}, a ∈ vs → opqOf? a = some us → ∀ u ∈ us, CValA Cs ar u := by
    intro a us ha ho
    have h1 := hv a ha
    cases opqOf?_some ho
    exact h1.arr_inv
  unfold arrO at h
  split at h <;> try (cases h; done)
  case h_11 =>
    obtain ⟨⟨ar, g⟩, hs, hw⟩ := Option.bind_eq_some_iff.1 h
    have h1 := (bytSem_shape hs hw).2
    split at h1
    · obtain ⟨bs, rfl⟩ := h1; exact .byt bs
    · obtain ⟨n, rfl⟩ := h1; exact .num n
  all_goals split at h <;> try (cases h; done)
  all_goals first
    | (cases h; exact .arr [] (fun _ h => by cases h))
    | (cases h; exact .arr _ fun x hx => (List.eq_of_mem_replicate hx) ▸ hv _ (by simp))
    | (obtain ⟨us, ho, h⟩ := Option.bind_eq_some_iff.mp h
       exact hA (by simp) ho _ (List.mem_of_getElem? h))
    | (obtain ⟨us, ho, rfl⟩ := Option.map_eq_some_iff.mp h
       have hs := hA (by simp) ho
       first
         | exact .num _
         | exact .arr _ fun x hx => hs x (List.dropLast_subset _ hx)
         | exact .arr _ fun x hx => (List.mem_append.mp hx).elim (hs x) fun h => List.mem_singleton.mp h ▸ hv _ (by simp)
         | exact .arr _ fun x hx => (List.mem_or_eq_of_mem_set hx).elim (hs x) fun h => h ▸ hv _ (by simp)
         | (rename_i d _ i
            rcases hi : us[i]? with _ | y
            · exact hv d (by simp)
            · exact hs y (List.mem_of_getElem? hi)))

/-! ## The two programs -/

/-- The reset or reuse function `s`. -/
def xSk (s : Sk) : Xd := ⟨skName s, skArity s, semF s⟩

/-- The array function `e` with the meaning `pf`. -/
def xMem (pf : Name → List IVal → Option IVal) (e : MemCall) : Xd := ⟨e.name, e.ps.length, pf e.name⟩

/-- The functions that the emitter supplies. -/
def xsA (pf : Name → List IVal → Option IVal) (ss : List Sk) : List Xd := ss.map xSk ++ arrMem.map (xMem pf)

/-- The program over opaque arrays: this one is evaluated. -/
def progO (dr : List (Decl .impure)) (ss : List Sk) : IProg := progX dr (xsA arrO ss)

/-- The program over λpure arrays: this one is simulated. -/
def progG (dr : List (Decl .impure)) (ss : List Sk) : IProg := progX dr (xsA primRes ss)

variable {ss : List Sk}

/-- The names of the functions that the emitter supplies. -/
def xnA (ss : List Sk) : List Name := ss.map skName ++ arrMem.map (·.name)

theorem xsA_names (pf : Name → List IVal → Option IVal) : (xsA pf ss).map Xd.name = xnA ss := by
  simp only [xsA, xnA, List.map_append, List.map_map]; rfl

/-- A list function applied to the entries sees their names, their numbers of parameters and their meanings. -/
theorem xsA_find (p : Name → Nat → Bool) :
    (∃ x y, (xsA arrO ss).find? (fun s => p s.name s.arity) = some x ∧ (xsA primRes ss).find? (fun s => p s.name s.arity) = some y ∧
      ((∃ s ∈ ss, x = xSk s ∧ y = xSk s) ∨ ∃ e ∈ arrMem, x = xMem arrO e ∧ y = xMem primRes e)) ∨
    ((xsA arrO ss).find? (fun s => p s.name s.arity) = none ∧ (xsA primRes ss).find? (fun s => p s.name s.arity) = none) := by
  unfold xsA
  simp only [List.find?_append, List.find?_map, Function.comp_def]
  cases h1 : ss.find? (fun s => p (xSk s).name (xSk s).arity) with
  | some s =>
    exact .inl ⟨xSk s, xSk s, rfl, rfl, .inl ⟨s, List.mem_of_find?_eq_some h1, rfl, rfl⟩⟩
  | none =>
    show (∃ x y, (arrMem.find? fun e => p e.name e.ps.length).map (xMem arrO) = some x ∧
      (arrMem.find? fun e => p e.name e.ps.length).map (xMem primRes) = some y ∧ _) ∨
      ((arrMem.find? fun e => p e.name e.ps.length).map (xMem arrO) = none ∧
      (arrMem.find? fun e => p e.name e.ps.length).map (xMem primRes) = none)
    cases h2 : arrMem.find? (fun e => p e.name e.ps.length) with
    | some e => exact .inl ⟨_, _, rfl, rfl, .inr ⟨e, List.mem_of_find?_eq_some h2, rfl, rfl⟩⟩
    | none => exact .inr ⟨rfl, rfl⟩

theorem semF_phi {s : Sk} {vs : List IVal} {w : IVal} (h : semF s vs = some w) :
    semF s (vs.map phi) = some (phi w) := by
  cases s with
  | reset n M =>
    simp only [semF] at h ⊢
    split at h
    · split at h
      · rename_i hn; cases h; simp [skArg_phi hn]
      · cases h
    · cases h
  | reuse t n =>
    simp only [semF] at h ⊢
    split at h
    · cases h; simp
    · cases h
  | reuseD t n =>
    simp only [semF] at h ⊢
    split at h
    · split at h
      · rename_i hn; cases h; simp [skArg_phi hn]
      · cases h
    · cases h

theorem xsA_decls : (xsA arrO ss).map Xd.decl = (xsA primRes ss).map Xd.decl := by
  simp only [xsA, List.map_append, List.map_map]
  rfl

theorem xsA_hid (f : Name) (s : Xd) : (s.hid == f) = (Name.str s.name "sem" == f) := rfl

/-- **The two programs are related by `phi`.** -/
theorem phiP_prog (h : ∀ g, opN g = true → (progO dr ss).arity? g = none) : PhiP (progO dr ss) (progG dr ss) := by
  refine ⟨fun f => ?_, fun f ar g hp => ?_, fun f hp => ?_, h⟩
  · simp only [progO, progG, progX, xsA_decls]
  · simp only [progO, progG, progX] at hp ⊢
    split at hp
    · rename_i hf
      rw [ite_eq_left hf]
      refine ⟨g, hp, fun vs w hw => ?_⟩
      have hr := primRes_of_prim hf hp hw
      obtain ⟨ns, rfl⟩ := primRes_shape hf hr
      obtain ⟨m, rfl⟩ := primRes_num hf hr
      simpa [Function.comp_def] using hw
    · rename_i hf
      rw [ite_eq_right hf]
      rcases xsA_find (ss := ss) (fun n _ => Name.str n "sem" == f) with ⟨x, y, h1, h2, h3⟩ | ⟨h1, -⟩
      · rw [show ((xsA arrO ss).find? fun s => s.hid == f) = some x from h1] at hp
        rw [show ((xsA primRes ss).find? fun s => s.hid == f) = some y from h2]
        cases hp
        rcases h3 with ⟨s, -, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩
        · exact ⟨_, rfl, fun vs w hw => semF_phi hw⟩
        · exact ⟨_, rfl, fun vs w hw => arrO_phi he hw⟩
      · rw [show ((xsA arrO ss).find? fun s => s.hid == f) = none from h1] at hp; cases hp
  · simp only [progO, progG, progX] at hp ⊢
    split at hp
    · rename_i hf; rw [ite_eq_left hf]; exact hp
    · rename_i hf
      rw [ite_eq_right hf]
      rcases xsA_find (ss := ss) (fun n _ => Name.str n "sem" == f) with ⟨x, y, h1, -, -⟩ | ⟨-, h2⟩
      · rw [show ((xsA arrO ss).find? fun s => s.hid == f) = some x from h1] at hp; cases hp
      · rw [show ((xsA primRes ss).find? fun s => s.hid == f) = none from h2]; rfl

end PureVeir.Proof.RcMain.ArrF
