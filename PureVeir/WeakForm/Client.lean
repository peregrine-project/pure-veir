module

public import PureVeir.WeakForm.Run
import all Veir.Interpreter.Memory

/-!
# A client with counts that builds an argument

`main` returns a closure, a client builds an argument, applies the closure and gets the result. `ClientRuns` says that these runs
succeed on `knotRC`, with the conclusions of `emitted_weak_counted`. `clientRuns_of_clientB` gives it, for each program, runtime and
mode, from the check `clientB`, which computes, and from the premises that do not come from a run (`CntLinked`, the source
evaluations, `Builds`, the budget and others). `clientRunsAt_of_clientB` also names the words of the argument and of the result.

The way in which the client builds the argument is a parameter `bld`, a function on memories, with the specification `Builds`:

* `builds_box`: a box. The memory stays.
* `builds_ctor`: a constructor on the heap whose fields are boxes, with an allocation, the stores of the fields and the counted header,
  as the emitted code does it.
-/

@[expose] public section

namespace PureVeir.WeakForm

open Veir Veir.Data Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcMain (CValP progC arC tableC fueled)
open PureVeir.Proof.RcMain.Free (NumM NumRt LiveB rtF restRt knotRC CHeapX)

variable [NumM] {T : MTy → TypeAttr} {ds : List (Decl .impure)} {Cs Bs : List Name} {main : Name} {a : IVal} {B : Nat}

/-- What a client runs to build an argument: it returns the word. -/
abbrev Bld := MemoryState → Interp (MemoryState × Nat)

/-- **`bld` builds the argument `a` with `B` references**: in each world where the client holds `c` and has the room, a run that returns
    `x` leads to a later world, where the client also holds `x`, which represents `a`. -/
def Builds [LiveB] (ds : List (Decl .impure)) (Cs : List Name) (bld : Bld) (a : IVal) (B : Nat) : Prop :=
  ∀ (w : CW) {c k x : Nat} {Tx : List Nat} {m' : MemoryState}, w.T = c :: Tx → w.b = B + k → bld w.m = .ok (m', x) →
    GPres w.m m' ∧ ∃ w' : CW, w'.m = m' ∧ Extends w.view w'.view ∧ w'.T = c :: x :: Tx ∧ w'.b = k ∧ CVal ds Cs w' a x

/-! ## Boxes -/

/-- The word `x` is a box that represents `v` in each memory. -/
structure BoxOf (ds : List (Decl .impure)) (Cs : List Name) (v : IVal) (x : Nat) : Prop where
  odd : x % 2 = 1
  lt : x < 2 ^ 64
  val : CValP Cs (arC ds) v
  rep : ∀ m, RObj (rtF ds) m v x

omit [NumM] in
/-- A number below `2^63`. -/
theorem BoxOf.num {n : Nat} (h : n < 2 ^ 63) : BoxOf ds Cs (.num n) (boxWord n) :=
  ⟨by unfold boxWord; omega, by unfold boxWord; omega, .num n, fun _ => .inl ⟨h, rfl⟩⟩

omit [NumM] in
/-- A constructor without fields. -/
theorem BoxOf.ctor {i : CtorInfo} (h : i.cidx < 245) (h1 : i.size = 0) (h2 : i.usize = 0) (h3 : i.ssize = 0) :
    BoxOf ds Cs (.ctor i [] []) (boxWord i.cidx) :=
  ⟨by unfold boxWord; omega, by unfold boxWord; omega, .ctor _ _ _ h (by simp),
    fun _ => RObj_ctorN.mpr (.inl ⟨h1, h2, h3, rfl, rfl, by omega, rfl⟩)⟩

/-- The client takes the box `x`. -/
def boxB (x : Nat) : Bld := fun m => .ok (m, x)

theorem builds_box [LiveB] {x : Nat} (h : BoxOf ds Cs a x) : Builds ds Cs (boxB x) a 1 := fun w c k x' Tx m' hT hb hr => by
  cases hr
  obtain ⟨w', h1, h2, h3, h4⟩ := w.box (k := k) hT (by omega) h.odd
  exact ⟨GPres.refl _, w', h1, by rw [h2]; exact Extends.refl _, h3, h4, h.val, h.lt, h.rep _⟩

/-! ## Constructors on the heap -/

/-- The client allocates the constructor `i` with the words `xs` as fields: the stores of `allocCtor`, then the header with count 1. -/
def ctorB (i : CtorInfo) (xs : List Nat) : Bld := fun m =>
  PureVeir.Proof.allocCtor m i (xs.map fun p => ⟨UInt64.ofNat p⟩) >>= fun r =>
    r.1.llvmStore (ptrAt r.2.address.toNat)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord i.cidx i.size (ctorBytes i.size i.usize i.ssize))))) >>= fun m' =>
    .ok (m', r.2.address.toNat)

omit [NumM] in
theorem storeWords_gpres : ∀ (qs : List Pointer) {m m' : MemoryState} {p : Nat}, storeWords m p qs = .ok m' → GPres m m'
  | [], _, _, _, h => by simp only [storeWords] at h; cases h; exact GPres.refl _
  | _ :: qs, _, _, _, h => by
    simp only [storeWords] at h
    obtain ⟨_, h1, h⟩ := Interp.bind_eq_ok h
    exact (gpres_store h1).trans (storeWords_gpres qs h)

omit [NumM] in
theorem allocCtor_gpres {m m' : MemoryState} {i : CtorInfo} {qs : List Pointer} {P : Pointer}
    (h : PureVeir.Proof.allocCtor m i qs = .ok (m', P)) : GPres m m' := by
  simp only [PureVeir.Proof.allocCtor] at h
  obtain ⟨_, h1, h⟩ := Interp.bind_eq_ok h
  obtain ⟨_, h2, h⟩ := Interp.bind_eq_ok h
  obtain ⟨_, h3, h⟩ := Interp.bind_eq_ok h
  cases h
  exact ((gpres_alloc h1).trans (gpres_store h2)).trans (storeWords_gpres qs h3)

/-- Boxes on top of the references of a counted heap. -/
theorem cons_boxes [LiveB] {X : List Nat} {U G : List CEnt} {m : MemoryState} {Tk : List Nat} (h : CHeapX X U m G Tk)
    (hcl : CClosed G Tk) : ∀ xs : List Nat, (∀ x ∈ xs, x % 2 = 1) → CHeapX X U m G (xs ++ Tk) ∧ CClosed G (xs ++ Tk)
  | [], _ => ⟨h, hcl⟩
  | x :: xs, hx => by
    obtain ⟨h1, h2⟩ := cons_boxes h hcl xs fun y hy => hx y (List.mem_cons_of_mem _ hy)
    refine ⟨h1.cons_odd (hx x List.mem_cons_self), fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact .inl (hx _ List.mem_cons_self)
    · exact h2 p hp

/-- **A client can build a constructor on the heap** whose fields are boxes. It needs a reference for each field and one for the object. -/
theorem builds_ctor [LiveB] {i : CtorInfo} {vs : List IVal} {xs : List Nat} (hlen : vs.length = xs.length) (hsz : xs.length = i.size)
    (h0 : 0 < i.size) (htag : i.cidx < 245) (hsz256 : i.size < 256) (hus : i.usize = 0) (hss : i.ssize = 0)
    (hf : ∀ j (h1 : j < vs.length) (h2 : j < xs.length), BoxOf ds Cs vs[j] xs[j]) :
    Builds ds Cs (ctorB i xs) (.ctor i vs []) (xs.length + 1) := by
  rintro ⟨m₀, m, T, b, U, G, D, hv, hinv, hgl, hch, hcl, hbd⟩ c k x Tx m'' hT hb hr
  simp only at hT hb hr ⊢
  subst hT hb
  unfold ctorB at hr
  obtain ⟨⟨m', P⟩, hal, hr⟩ := Interp.bind_eq_ok hr
  obtain ⟨_, hst, hr⟩ := Interp.bind_eq_ok hr
  cases hr
  simp only at hst ⊢
  have hbx : ∀ y ∈ xs, y % 2 = 1 ∧ y < 2 ^ 64 := fun y hy => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    exact ⟨(hf j (by omega) hj).odd, (hf j (by omega) hj).lt⟩
  have hq : (xs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)).length = i.size := by rw [List.length_map, hsz]
  have hcb : ctorBytes i.size i.usize i.ssize = 8 + 8 * i.size + 8 * i.usize + i.ssize := rfl
  have hby : ctorBytes i.size i.usize i.ssize < 2 ^ 64 := by omega
  obtain ⟨-, hlt, -, h16, -⟩ := allocCtor_facts hal hq (by omega) hsz256 hby hus hss
  refine ⟨(allocCtor_gpres hal).trans (gpres_store hst), ?_⟩
  -- the counted heap with the new object
  obtain ⟨hN, hcobj, -, -⟩ := ctorInit_facts hal hq htag hsz256 hus hss hst
  obtain ⟨hch1, hcl1⟩ := cons_boxes hch hcl xs fun y hy => (hbx y hy).1
  obtain ⟨hch', hcl', htot⟩ := CHeapX.alloc hch1 hcl1 hN (map_ptr_toNat xs fun y hy => (hbx y hy).2) hcobj fun _ => h16
  -- the view, with the heap limit of the memory
  let m₀s : MemoryState := { m₀ with heapLimit := m.heapLimit }
  have hvs : CountViewD (U.map CEnt.a) D m₀s m := ⟨hv.size, hv.objects, hv.globals, hv.bytes⟩
  have hexs : Extends m₀ m₀s := ⟨fun _ _ h _ => h, fun _ _ => rfl, fun _ _ h => h, rfl⟩
  obtain ⟨m₀', hal₀, hv', -⟩ := allocCtor_view hvs rfl hal hq hby
  obtain ⟨-, -, -, -, -, hhdr₀, -, -, -, -⟩ := allocCtor_facts hal₀ hq (by omega) hsz256 hby hus hss
  have hv'' := hv'.init (c := P.address.toNat) (by omega : i.cidx < 256) hsz256 (by omega) hhdr₀ hst
  obtain ⟨hext, hinv', hrv⟩ := alloc_ctor_spec (R := rtF ds) (vs := vs) (show HeapInv m₀s from hinv) (by omega : i.cidx < 256) hsz256 hby
    (by omega) hq (fun j h1 h2 => by
      have hj : j < xs.length := by simpa using h2
      have := (hf j h1 hj).rep m₀s
      simp only [List.getElem_map]
      rwa [UInt64.toNat_ofNat_of_lt' (hf j h1 hj).lt]) hal₀ (ctorHasFields_of_pos h0)
  have he : Extends m₀ m₀' := hexs.trans hext
  let E := ctorEnt m i (xs.map fun p => ⟨UInt64.ofNat p⟩) P
  refine ⟨⟨m₀', m'', c :: P.address.toNat :: Tx, k, E :: U, E :: G, _, hv'', hinv', hgl.ext he, hch'.perm (.swap _ _ _), fun p hp => ?_, ?_⟩,
    rfl, he, rfl, rfl, .ctor _ _ _ htag fun o ho => ?_, P.address.toNat_lt, hrv⟩
  · refine hcl' p ?_
    simp only [List.cons_append, List.mem_cons] at hp ⊢
    rcases hp with h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)
  · change RcMain.Free.total (E :: G) (E.a :: c :: Tx) = _ at htot
    simp only [RcMain.Free.total, List.length_cons, List.length_append] at htot hbd ⊢
    omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho
    exact (hf j hj (by omega)).val

/-! ## The runs -/

section
variable [NumRt] {e : CallOracle} {bld : Bld}

/-- **The runs of a program with counts and of its client succeed**, with the words named: the client builds the argument as the word `x`,
    and the application returns the word `q`. From `m₀`, `main` returns a reference `c` to the closure `g`; `x` represents `a`, and `q`
    represents `y`. -/
def ClientRunsAt (T : MTy → TypeAttr) (ds : List (Decl .impure)) (Cs Bs : List Name) (main : Name) (fi fuel n : Nat) (m₀ : MemoryState)
    (g : IVal) (bld : Bld) (a y : IVal) (x q : Nat) : Prop :=
  letI : LiveB := ⟨m₀.objects.size⟩
  let K := knotRC T fi (fueled fuel (tableC ds Cs Bs)) n
  ∃ (r r' : MemoryState × Array RuntimeValue) (w₁ w₂ w₃ : CW) (c : Nat),
    -- `main` returns the closure, the client holds the one reference to it, and the start memory is extended
    K (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat c⟩)] ∧
    w₁.m = r.1 ∧ w₁.T = [c] ∧ Extends m₀ w₁.view ∧ CVal ds Cs w₁ g c ∧
    -- the client builds the argument, and holds the closure and the argument
    bld w₁.m = .ok (w₂.m, x) ∧ Extends w₁.view w₂.view ∧ w₂.T = [c, x] ∧ CVal ds Cs w₂ g c ∧ CVal ds Cs w₂ a x ∧
    -- the application returns the result, and the client holds the one reference to it
    K (sym "pg_apply_1") #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat x⟩)] w₂.m = .ok r' ∧
    r'.2 = #[.addr (.val ⟨UInt64.ofNat q⟩)] ∧ w₃.m = r'.1 ∧ w₃.T = [q] ∧ Extends w₂.view w₃.view ∧ CVal ds Cs w₃ y q

/-- **The runs of a program with counts and of its client succeed**, for some words of the argument and of the result. -/
def ClientRuns (T : MTy → TypeAttr) (ds : List (Decl .impure)) (Cs Bs : List Name) (main : Name) (fi fuel n : Nat) (m₀ : MemoryState)
    (g : IVal) (bld : Bld) (a y : IVal) : Prop :=
  ∃ x q, ClientRunsAt T ds Cs Bs main fi fuel n m₀ g bld a y x q

/-- The check to evaluate: from `m₀`, `main` returns the address `c`, `bld` succeeds with a word `x`, and the application returns the
    address `p x`. -/
def clientB (T : MTy → TypeAttr) (ds : List (Decl .impure)) (Cs Bs : List Name) (main : Name) (fi fuel : Nat) (e : CallOracle)
    (j n : Nat) (m₀ : MemoryState) (bld : Bld) (c : Nat) (p : Nat → Nat) : Bool :=
  let K := runC T fi (fueled fuel (tableC ds Cs Bs)) e j n
  okThen (K (sym (mangle (nameStr main))) #[] m₀) c fun m =>
    match bld m with
    | .ok r => okThen (K (sym "pg_apply_1") #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat r.2⟩)] r.1) (p r.2) fun _ => true
    | _ => false

/-- **From the evaluated check to the conclusion of `emitted_weak_counted`**, for each program, runtime and mode, with the words named.
    One computed run does not give it alone: it also needs `CntLinked`, the bound `he` on the oracle, the start memory `h₀`, the source
    evaluations `hres` and `happ`, `Builds` and the budget `hb`. The source evaluates `main` to `g` and its application to `a` to `y`.
    The budgets of both and that of the client fit into the counts. -/
theorem clientRunsAt_of_clientB (H : CntLinked T ds Cs Bs main) (he : OLk e (restRt NumRt.rt)) {fi fuel j n : Nat} {m₀ : MemoryState}
    (h₀ : HeapInv m₀ ∧ GlobalsOK m₀) {c : Nat} {p : Nat → Nat} (h : clientB T ds Cs Bs main fi fuel e j n m₀ bld c p = true)
    {g y : IVal} (hres : (pureRun (progC ds) main).Res g) (happ : (pureStr (progC ds)).app g a y)
    (hbld : ∀ [LiveB], Builds ds Cs bld a B)
    (hb : costF (progC ds) main [] + (B + PapBudget (arC ds) (costF (progC ds)) g a) < 2 ^ 32) :
    ∃ x q, ClientRunsAt T ds Cs Bs main fi fuel n m₀ g bld a y x q ∧ x < 2 ^ 64 ∧ q = p x % 2 ^ 64 := by
  unfold clientB at h
  obtain ⟨m₁, h1, h2⟩ := okThen_sound h
  split at h2
  case h_2 => cases h2
  rename_i r hr
  obtain ⟨m', x⟩ := r
  obtain ⟨m₂, h3, -⟩ := okThen_sound h2
  obtain ⟨k1, hg⟩ := knotRC_of_runC he h₀.2 h1
  unfold ClientRunsAt
  letI : LiveB := ⟨m₀.objects.size⟩
  obtain ⟨-, e1, e2⟩ := emitted_weak_counted (RunMor.refl _) H fi fuel n
  obtain ⟨w₁, c', _, a1, a2, a3, a4, a0, rfl, a7⟩ := e1 hres
    (w := .start m₀ h₀.1 h₀.2 (fun _ => Nat.le_refl _) _ hb) rfl k1
  have hc : UInt64.ofNat c = UInt64.ofNat c' := by simpa using a4
  simp only at a1
  rw [← a1] at hr hg
  obtain ⟨hgp, w₂, rfl, b2, b3, b4, b5⟩ := hbld w₁ a2 a3 hr
  have k2 := (knotRC_of_runC he (globalsOK_of_gpres hg hgp) h3).1
  rw [hc] at k2
  have hcv := a7.later b2
  obtain ⟨w₃, q, _, c1, c2, -, c4, c5, rfl, c7⟩ := e2 happ rfl rfl hcv b5 b3 (k := 0) b4 k2
  have hq : q = p x % 2 ^ 64 := by
    have h4 : UInt64.ofNat (p x) = UInt64.ofNat q := by simpa using c4
    have h5 := congrArg UInt64.toNat h4
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt c7.2.1] at h5
    exact h5.symm
  exact ⟨x, q, ⟨_, _, w₁, w₂, w₃, c', k1, a4, a1, a2, a0, a7, hr, b2, b3, hcv, b5, k2, c4, c1, c2, c5, c7⟩, b5.2.1, hq⟩

/-- **The same without the names of the words**, with the result address given as a number. Besides the computed run `h` it needs
    `CntLinked`, the bound on the oracle, the start memory, the source evaluations, `Builds` and the budget. -/
theorem clientRuns_of_clientB (H : CntLinked T ds Cs Bs main) (he : OLk e (restRt NumRt.rt)) {fi fuel j n : Nat} {m₀ : MemoryState}
    (h₀ : HeapInv m₀ ∧ GlobalsOK m₀) {c p : Nat} (h : clientB T ds Cs Bs main fi fuel e j n m₀ bld c (fun _ => p) = true)
    {g y : IVal} (hres : (pureRun (progC ds) main).Res g) (happ : (pureStr (progC ds)).app g a y)
    (hbld : ∀ [LiveB], Builds ds Cs bld a B)
    (hb : costF (progC ds) main [] + (B + PapBudget (arC ds) (costF (progC ds)) g a) < 2 ^ 32) :
    ClientRuns T ds Cs Bs main fi fuel n m₀ g bld a y :=
  have ⟨x, q, h', _, _⟩ := clientRunsAt_of_clientB H he h₀ h hres happ hbld hb
  ⟨x, q, h'⟩
end

/-! ## The objects that are left -/

/-- A counted world whose one reference is a box has no live heap object from `LiveB.b` on, in a mode that counts and frees. -/
theorem noLive_of_box [LiveB] (ht : NumM.tidy) (hcnt : NumM.cnt = .counted) (w : CW) {q : Nat} (hT : w.T = [q]) (hq : q % 2 = 1) :
    ∀ (i : Nat) (o : MemoryObject), w.m.objects[i]? = some o → LiveB.b ≤ i → o.frame = none → o.live = false := by
  obtain ⟨v, m, T, b, U, G, D, hv, hinv, hgl, hch, hcl, hbd⟩ := w
  simp only at hT ⊢
  subst hT
  intro i o hi hb hf
  have hl := hch.live ht
  obtain ⟨rk, -, hrk⟩ := hl.ord
  obtain ⟨M, hM⟩ := PureVeir.Proof.RcMain.Free.rank_bound rk G
  have none : ∀ (n : Nat) (e : CEnt), e ∈ G → M - rk e = n → False := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro e he hn
      have hpos := hl.pos e he (.inl hcnt)
      have heven := (hch.obj e he).even
      have h0 : [q].count e.a = 0 := List.count_eq_zero.mpr fun h => by
        rw [List.mem_singleton] at h; omega
      unfold PureVeir.Proof.refs at hpos
      have : ∃ e' ∈ G, e.a ∈ e'.ws := by
        apply Classical.byContradiction
        intro h
        have : (G.map fun e' => e'.ws.count e.a).sum = 0 := List.sum_eq_zero_iff_forall_eq_nat.mpr fun x hx => by
          obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
          exact List.count_eq_zero.mpr fun hm => h ⟨e', he', hm⟩
        omega
      obtain ⟨e', he', hm⟩ := this
      have h1 := hrk e' he' e he hm
      have h2 := hM e' he'
      exact ih (M - rk e') (by omega) e' he' rfl
  cases hlive : o.live
  · rfl
  · obtain ⟨e, he, -⟩ := hl.all i o hi hb hf hlive (by simp)
    exact (none _ e he rfl).elim

/-- **If the result is represented by boxes only, nothing allocated after the start is live at the end** of the runs of `ClientRuns`. -/
theorem ClientRuns.frees [NumRt] (ht : NumM.tidy) (hcnt : NumM.cnt = .counted) {bld : Bld} {fi fuel n : Nat} {m₀ : MemoryState}
    {g y : IVal} (h :ClientRuns T ds Cs Bs main fi fuel n m₀ g bld a y) (hy : ∀ m q, RObj (rtF ds) m y q → q % 2 = 1) :
    let K := knotRC T fi (fueled fuel (tableC ds Cs Bs)) n
    ∃ (r r' : MemoryState × Array RuntimeValue) (m : MemoryState) (c x : Nat),
      K (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat c⟩)] ∧ bld r.1 = .ok (m, x) ∧
      K (sym "pg_apply_1") #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat x⟩)] m = .ok r' ∧
      ∀ (i : Nat) (o : MemoryObject), r'.1.objects[i]? = some o → m₀.objects.size ≤ i → o.frame = none → o.live = false := by
  obtain ⟨x, q, h⟩ := h
  unfold ClientRunsAt at h
  letI : LiveB := ⟨m₀.objects.size⟩
  obtain ⟨r, r', w₁, w₂, w₃, c, k1, hc, hm1, -, -, -, hbld, -, -, -, -, k2, -, hm3, hT, -, hv⟩ := h
  exact ⟨r, r', w₂.m, c, x, k1, hc, hm1 ▸ hbld, k2,
    fun i o hi => noLive_of_box ht hcnt w₃ hT (hy _ _ hv.2.2) i o (hm3 ▸ hi)⟩

end PureVeir.WeakForm
