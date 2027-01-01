module

public import PureVeir.WeakForm.RcPass
public import PureVeir.WeakForm.Facts
public import PureVeir.Proof.Contract.RC
import all PureVeir.Compiler.RC
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# λpure to memory, on the route with counts

A world is a memory with its persistent view, the list of references that the caller holds, and the room that is left in the
32-bit counts. A later world is one whose view is an extension. The view keeps a freed object, so a value keeps its
representation in later worlds, also when the caller no longer owns a reference to it.

An application consumes the reference to the closure and the one to the argument, and needs a budget. Both are in the
statement: `app` speaks only of a caller that holds the two references and has room `B + k` in the counts, and `B` is the
number `PapBudget` of the evaluation in the source.

* `cntStr`, `cntRun`: the structure. `cntMor`: the morphism from the specification `ApplySpecC` of `pg_apply_1`.
* `applySpecC_of_rcCheck`: this specification for a program that passes the checks of `callSpecC_of_rcCheck`.
* `cntKnotRun`: the counting pass and the emitter with counts, as one pass in the weak form, for a checked program.
-/

@[expose] public section

namespace PureVeir.WeakForm

open Veir Veir.Data Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcMain (CValP PreE rcFragB compB progC arC tableC namesC fueled ProgP EvalDeclP noRC_progC primErase_progC
  tableC_fst rcNames_sound applyVal_pap1 cval_evalP eraseVal_cvalP eq_of_eraseVal_cvalP dsynB_sound)
open PureVeir.Proof.RCPass (PrimErase NoRC)
open PureVeir.Proof.RcMain (sigT_unique)
open PureVeir.Proof.RcBig (tagsNB)
open PureVeir.Proof.RcMain.Free

variable [NumM] [LiveB]

/-- A memory of a caller that holds the references `T`, with room for `b` more references. -/
structure CW where
  /-- The persistent view. -/
  view : MemoryState
  m : MemoryState
  T : List Nat
  b : Nat
  ok : ∃ (U G : List CEnt) (D : List Nat), CountViewD (U.map CEnt.a) D view m ∧ HeapInv view ∧ GlobalsOK view ∧
    RcMain.Free.CHeap U m G T ∧ CClosed G T ∧ RcMain.Free.total G T + b < 2 ^ 32

/-- **A start of a caller**: each well-formed memory, where the caller holds no reference, with room for `b < 2^32` references. -/
def CW.start (m : MemoryState) (hinv : HeapInv m) (hgl : GlobalsOK m) (hl : NumM.tidy → m.objects.size ≤ LiveB.b)
    (b : Nat) (hb : b < 2 ^ 32) : CW where
  view := m
  m := m
  T := []
  b := b
  ok := ⟨[], [], [], (CountView.refl _ _).toD, hinv, hgl, RcMain.Free.cHeap_init m hl, cClosed_init, by
    simpa [RcMain.Free.total] using hb⟩

/-- What a call that succeeds returns: one reference `p`, held besides `Tx`, in a world with the room `k`, and `Q`. -/
def RetC (Tx : List Nat) (k : Nat) (Q : CW → Nat → Prop) (r : MemoryState × Array RuntimeValue) : Prop :=
  ∃ (w' : CW) (p : Nat), w'.m = r.1 ∧ w'.T = p :: Tx ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ Q w' p

/-- **The counted memory as a structure with worlds.** -/
abbrev cntStr (call : CallOracle) : KStr.{0, 0} where
  W := CW
  V := Nat
  le w w' := Extends w.view w'.view
  refl w := Extends.refl w.view
  trans := Extends.trans
  app w B c x Q := ∀ Tx k, w.T = c :: x :: Tx → w.b = B + k →
    OkOrFail (call (sym "pg_apply_1") #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat x⟩)] w.m) (RetC Tx k Q)
  mono hQ h := fun Tx k h1 h2 => (h Tx k h1 h2).mono fun _ ⟨w', p, a1, a2, a3, a4, a5⟩ => ⟨w', p, a1, a2, a3, a4, hQ _ _ a5⟩

/-- The emitted program with the symbol `s`, without arguments. -/
abbrev cntRun (call : CallOracle) (s : ByteArray) : KRun.{0, 0} where
  str := cntStr call
  main w B Q := ∀ k, w.b = B + k → OkOrFail (call s #[] w.m) (RetC w.T k Q)
  mono hQ h := fun k h2 => (h k h2).mono fun _ ⟨w', p, a1, a2, a3, a4, a5⟩ => ⟨w', p, a1, a2, a3, a4, hQ _ _ a5⟩

section
variable {R : RtCtx} {P : IProg} {call : CallOracle} {Cs Bs : List Name} {ar : Name → Nat}

omit [NumM] [LiveB] in
/-- What a program with counts returns on fragment values is what the source returns. -/
theorem eq_of_counted (hP : PrimErase P) (hno : NoRC P)
    (hval : ∀ n v x w, CValP Cs ar v → CValP Cs ar x → applyVal P n v [x] = .ok w → CValP Cs ar w)
    {f a r w : IVal} (hf : CValP Cs ar f) (ha : CValP Cs ar a) (h : (pureStr P).app f a r)
    (h' : (pureStr (RC.rcProg P true)).app f a w) : w = r ∧ CValP Cs ar r := by
  obtain ⟨n, h⟩ := h
  obtain ⟨n', h'⟩ := h'
  have hr := hval n f a r hf ha h
  have h1 := (RCPass.erase_aux (RC.rcProg P true) ⟨hP.prims⟩ n').2.2.2 f [a] w h'
  rw [erase_rcProg hno, eraseVal_cvalP hf, eraseVals_id fun v hv => by
    rw [List.mem_singleton.mp hv]; exact eraseVal_cvalP ha] at h1
  have h2 : RCPass.eraseVal w = r := pureStr_det P ⟨n', h1⟩ ⟨n, h⟩
  exact ⟨eq_of_eraseVal_cvalP hr h2, hr⟩

/-- **The value relation is a morphism from λpure to the counted memory**, for the closures of the declarations `Cs`. -/
def cntMor (hP : PrimErase P) (hno : NoRC P) (hPar : ∀ g ∈ Cs, P.arity? g = some (ar g))
    (hval : ∀ n v x w, CValP Cs ar v → CValP Cs ar x → applyVal P n v [x] = .ok w → CValP Cs ar w)
    (hS : RcMain.Free.ApplySpecC R (RC.rcProg P true) call (PapBudget ar (costF P)) (PapPre Cs ar (PreE P Cs ar))) :
    KMor (pureStr P) (cntStr call) where
  γ w v p := CValP Cs ar v ∧ p < 2 ^ 64 ∧ RObj R w.view v p
  later h := fun ⟨h1, h2, h3⟩ => ⟨h1, h2, RObj_mono_ext h _ _ h3⟩
  cost f a B := B = PapBudget ar (costF P) f a
  compat := by
    rintro ⟨m₀, m, T, b, U, G, D, hv, hinv, hgl, hch, hcl, hb⟩ f c a x r ⟨hf, hc, hrc⟩ ⟨ha, hx, hrx⟩ h
    refine ⟨_, rfl, fun Tx k hT hk => ?_⟩
    simp only at hT hk hrc hrx ⊢
    subst hT hk
    have hpre : PapPre Cs ar (PreE P Cs ar) f a := by
      obtain ⟨n, h⟩ := h
      cases hf with
      | pap g us hg hlt hus =>
        refine ⟨g, hg, us, rfl, hlt, fun hs => ⟨?_, fun v hv => ?_⟩⟩
        · cases n with
          | zero => simp [applyVal] at h
          | succ n =>
            rcases applyVal_pap1 (hPar g hg) hlt h with ⟨h1, -⟩ | ⟨-, h1⟩
            · omega
            · exact ⟨n, r, h1⟩
        · rcases List.mem_append.mp hv with hv | hv
          · exact hus v hv
          · rw [List.mem_singleton.mp hv]; exact ha
      | _ => cases n <;> simp [applyVal] at h
    refine (hS.spec U G c x Tx f a k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hb hpre).mono ?_
    rintro r' ⟨w, hw, -, p, hr, hp, U', m₀', D', G', hv', hinv', he, hrw, hch', hcl', hb'⟩
    obtain ⟨rfl, hrv⟩ := eq_of_counted hP hno hval hf ha h hw
    exact ⟨⟨m₀', r'.1, p :: Tx, k, U', G', D', hv', hinv', hgl.ext he, hch', hcl', hb'⟩, p, rfl, rfl, rfl, hr, he, hrv, hp, hrw⟩
end

/-! ## A checked program -/

section
variable [NumRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr} {ds : List (Decl .impure)} {Cs Bs : List Name}

/-- **`pg_apply_1` of a checked program has its specification** at each level of the counted knot. -/
theorem applySpecC_of_rcCheck (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (fi fuel : Nat) (h : rcFragB ds Cs Bs = true) (hcomp : compB ds = true) (htag : NumM.cnt ≠ .none → tagsNB ds = true)
    (hbig : NumM.old = false → "pg_free_big" ∉ namesC ds Cs Bs) (hC : RtCnt cntRep NumRt.rt) (n : Nat) :
    RcMain.Free.ApplySpecC (rtF ds) (RC.rcProg (progC ds) true) (knotRC T fi (fueled fuel (tableC ds Cs Bs)) n)
      (PapBudget (arC ds) (costF (progC ds))) (PapPre Cs (arC ds) (PreE (progC ds) Cs (arC ds))) := by
  have hfst := tableC_fst ds Cs Bs
  have hf : ∀ g (hg : g ∈ Cs), _ := fun g hg => tabC_look h hfst fuel
    (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)))
  have hr : ∀ g ∈ Cs, _ := fun g hg => rcNames_sound (cloC_of_check h hg).2.2.2.2
  exact applySpecC_knotS hT8 hT hT16 hTp fi _ (ds.map (·.name)) Cs (arC ds) _ _ (noBig_table hbig fuel)
    (fun g hg => (cloC_of_check h hg).2.1) (fun g hg => (cloC_of_check h hg).1)
    (fun _ => ⟨_, _, tabC_look h hfst fuel (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))⟩)
    (cloStep_lit hTp (fun g hg => ⟨_, _, hf g hg⟩) hr (fun g hg => (cloC_of_check h hg).2.2.1))
    (fun g hg => ⟨(hr g hg).1, (hr g hg).2.1, (hr g hg).2.2.1, (hr g hg).2.2.2, (noBig_table hbig fuel).ne (hf g hg)⟩)
    (fun _ _ => rfl) (fun g hg => (cloC_of_check h hg).2.2.2.1) n
    fun m _ => callSpecC_of_rcCheck hT8 hT hT16 hT64 hTp fi fuel h hcomp htag hbig hC m

omit [NumM] [LiveB] [NumRt] in
/-- The structure of a checked program: the premise of `cval_evalP`. -/
theorem progP_of_rcCheck (h : rcFragB ds Cs Bs = true) (hcomp : compB ds = true) :
    ProgP (progC ds) (RC.rcProg (progC ds) true) (RC.paramFlags (progC ds)) Cs Bs (arC ds) := by
  have hK := evalDeclP_of_rcCheck h hcomp
  have hB : ∀ f ∈ Bs, f ∈ RcMain.natPrimsC := by
    simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
  have hgs : ∀ f d, (RC.rcProg (progC ds) true).decl? f = some d → f ∈ ds.map (·.name) := by
    intro f d hd
    cases h' : (progC ds).decl? f with
    | none =>
      have : (RC.rcProg (progC ds) true).decl? f = none := by
        show ((progC ds).decl? f).map _ = none; rw [h']; rfl
      rw [this] at hd; cases hd
    | some d' =>
      obtain ⟨hm, hn⟩ := IProg.ofDecls_decl h'
      exact List.mem_map.2 ⟨d', hm, hn⟩
  refine ⟨?_, ?_, ?_⟩
  · intro f fd ps hs
    obtain ⟨d, b, tys, -, -, -, -, hd, hb, -, -, -, -, -, -, hds, -⟩ := hK f (hgs f fd hs.1)
    exact ⟨d, b, _, hd, hb, dsynB_sound _ _ hds⟩
  · intro g hg
    have hKg := hK g (cloC_of_check h hg).1
    obtain ⟨fd, ps, hs, hps, hl⟩ := hKg.sig
    refine ⟨⟨fd, ps, hs⟩, ?_, fun fd' ps' hs' => ?_⟩
    · obtain ⟨d, b, tys, -, -, -, -, hd, -, -, -, -, -, -, -, -, -, -, -, -, -, -, har⟩ := hKg
      simp [IProg.arity?, hd, har]
    · obtain rfl := sigT_unique hs hs'; exact ⟨hps, hl.symm⟩
  · intro f hf ps rt hs n vs w hw
    have hfn := hB f hf
    have hpp : (progC ds).prim? f = impurePrims false f := by simp [progC, hfn]
    have hd0 : (progC ds).decl? f = none := by
      have : ((progC ds).decl? f).map _ = none := hs.1
      simpa using this
    have hpr := callDecl_prim hd0 hpp hw
    refine ⟨⟨n, ?_⟩, RcMain.primRes_num hfn hpr⟩
    cases n with
    | zero => simp [callDecl] at hw
    | succ n =>
      have hp' : (RC.rcProg (progC ds) true).prim? f = (progC ds).prim? f := rfl
      simp only [callDecl, hd0, hs.1, hp'] at hw ⊢
      exact hw

/-- **The counting pass and the emitter with counts as one pass in the weak form**, at each level `n` of the knot. The
    premises are the checks on the program, the types of the target and the contract of the runtime on numbers. -/
noncomputable def cntKnotRun (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (fi fuel : Nat) (h : rcFragB ds Cs Bs = true) (hcomp : compB ds = true) (htag : NumM.cnt ≠ .none → tagsNB ds = true)
    (hbig : NumM.old = false → "pg_free_big" ∉ namesC ds Cs Bs) (hC : RtCnt cntRep NumRt.rt) (n : Nat) {main : Name}
    (hmain : main ∈ ds.map (·.name)) (har : arC ds main = 0) :
    KRunMor (pureRun (progC ds) main) (cntRun (knotRC T fi (fueled fuel (tableC ds Cs Bs)) n) (sym (mangle (nameStr main)))) where
  toKMor := cntMor (primErase_progC ds) (noRC_progC h) (fun g hg => (progP_of_rcCheck h hcomp).clos g hg |>.2.1)
    (fun n => (cval_evalP (progP_of_rcCheck h hcomp) n).2.2)
    (applySpecC_of_rcCheck hT8 hT hT16 hT64 hTp fi fuel h hcomp htag hbig hC n)
  costMain _ B := B = costF (progC ds) main []
  run := by
    rintro v ⟨j, hj⟩ ⟨m₀, m, Tk, b, U, G, D, hv, hinv, hgl, hch, hcl, hb⟩
    refine ⟨_, rfl, fun k hk => ?_⟩
    simp only at hk ⊢
    subst hk
    have hE := evalDeclP_of_rcCheck h hcomp main hmain
    obtain ⟨fd, ps, hsig, -, -⟩ := hE.sig
    obtain ⟨d, b, tys, -, -, -, -, hd, hbody, -, -, -, -, -, -, -, -, -, -, -, -, -, hsz⟩ := hE
    have hcd : callDecl (progC ds) (j + 1) main [] = .ok v := callDecl_of_evalDecl hd hbody (hsz.trans har) hj
    have hvc : CValP Cs (arC ds) v :=
      (cval_evalP (progP_of_rcCheck h hcomp) (j + 1)).2.1 main fd ps [] v hsig (fun _ h => by cases h) hcd
    refine ((callSpecC_of_rcCheck hT8 hT hT16 hT64 hTp fi fuel h hcomp htag hbig hC n main hmain).spec U G [] Tk [] k m m₀ D
      hv hinv hgl rfl (by simp [har]) (fun j h1 _ => absurd h1 (Nat.not_lt_zero j)) (fun _ h => by cases h) hch hcl hb
      ⟨⟨_, _, hcd⟩, fun _ h => by cases h⟩).mono ?_
    rintro r' ⟨w, ⟨n', hw⟩, -, p, hr, hp, U', m₀', D', G', hv', hinv', he, hrw, hch', hcl', hb'⟩
    have h1 := (RCPass.erase_aux (RC.rcProg (progC ds) true) ⟨(primErase_progC ds).prims⟩ n').2.2.1 main [] w hw
    rw [erase_rcProg (noRC_progC h)] at h1
    obtain rfl : w = v := eq_of_eraseVal_cvalP hvc (callDecl_det h1 hcd)
    exact ⟨⟨m₀', r'.1, p :: Tk, k, U', G', D', hv', hinv', hgl.ext he, hch', hcl', hb'⟩, p, rfl, rfl, rfl, hr, he, hvc, hp, hrw⟩

/-- **The premises of the route with counts on a program with `main`.** -/
structure CntLinked (T : MTy → Veir.TypeAttr) (ds : List (Decl .impure)) (Cs Bs : List Name) (main : Name) : Prop where
  /-- The target type of a pointer is the pointer type. -/
  tptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa
  /-- The target type of a word of `w` bits is the integer type of this width. -/
  tint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩
  /-- The program is in the covered fragment: closures of the declarations `Cs` only, the builtins `Bs`, distinct symbols. -/
  frag : rcFragB ds Cs Bs = true
  /-- The emitter returns a function for each declaration, so the code is there (`cnt_code`). -/
  comp : compB ds = true
  /-- If the mode has number objects, each `cases` has only tags of constructors. -/
  tags : NumM.cnt ≠ .none → tagsNB ds = true
  /-- If `pg_dec` calls `pg_free_big`, no symbol of the program is this name. -/
  big : NumM.old = false → "pg_free_big" ∉ namesC ds Cs Bs
  /-- The entry points of the runtime on numbers meet their contract. -/
  rt : RtCnt cntRep NumRt.rt
  /-- `main` is a declaration of the program. -/
  mem : main ∈ ds.map (·.name)
  /-- `main` has no parameter. -/
  ar : arC ds main = 0

/-- The pass `cntKnotRun` of a program with these premises. -/
noncomputable def CntLinked.run {main : Name} (H : CntLinked T ds Cs Bs main) (fi fuel n : Nat) :
    KRunMor (pureRun (progC ds) main) (cntRun (knotRC T fi (fueled fuel (tableC ds Cs Bs)) n) (sym (mangle (nameStr main)))) :=
  cntKnotRun (H.tint 8).choose_spec (H.tint 32).choose_spec (H.tint 16).choose_spec (H.tint 64).choose_spec H.tptr.choose_spec
    fi fuel H.frag H.comp H.tags H.big H.rt n H.mem H.ar

/-- **The weak form down to memory with counts**: `m` is the chain of passes from a source `L` down to λpure. If the program in
    `L` returns an `f` with `X`, each run of the emitted program that succeeds, from a memory with room for the cost of `main` and
    `k` more references, ends in a later memory with the room `k`. The caller holds one more reference there, and it represents a
    source value with `X` through all passes. -/
theorem weak_form_cnt {L : RunStr.{0}} {main : Name} (m : RunMor L (pureRun (progC ds) main)) (H : CntLinked T ds Cs Bs main)
    (fi fuel n : Nat) {X : L.str.V → Prop} {f : L.str.V} (hf : L.Res f) (hX : X f) (w : CW) {k : Nat}
    (hk : w.b = costF (progC ds) main [] + k) :
    OkOrFail (knotRC T fi (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr main))) #[] w.m)
      (RetC w.T k fun w' p => Extends w.view w'.view ∧ (m.compK (H.run fi fuel n)).toKMor.Realises X w' p) := by
  obtain ⟨_, ⟨_, -, rfl⟩, h⟩ := (m.compK (H.run fi fuel n)).realises hf hX w
  exact h k hk
end

end PureVeir.WeakForm
