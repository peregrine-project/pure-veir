module

public import PureVeir.Proof.RcMain.ProgKnotP
public import PureVeir.Compiler.EmitRC
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# One computed check for the counted knot of a program

* `rcFragB ds Cs Bs`: a kernel computation on the declarations `ds` of a λpure program: the
  fragment (`dsynB`), the signatures, the arities of the closures, and that the symbols of the
  knot's table are distinct and are no runtime name.
* `compB ds`: the emitter's `compileDecl` succeeds on every declaration after the pass. **The
  kernel cannot run the emitter** (`genCode` is a well-founded recursion), so this stays a
  hypothesis, tested by `#guard`; a successful run of `compileProgRC` implies it in substance.
* `callSpecC_of_rcCheck`: **the two give `CallSpecC` for every declaration at every level of the
  knot**; the other hypotheses are the four facts on the types of the target (`T`).
* `rcLinkB ds root Cs Bs`: the functions of the table are the functions of the module that
  `compileProgRC` emits for the program from `root` (tested by `#guard`).

The builtins of `progC` are `natPrimsC`, with their meaning in `impurePrims`; a program that calls
another builtin fails the check.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

/-- A program given by its declarations, with the builtins `natPrimsC`. -/
def progC (ds : List (Decl .impure)) : IProg :=
  { decl? := (IProg.ofDecls ds).decl?,
    prim? := fun f => if f ∈ natPrimsC then impurePrims false f else none }

/-- The arity of a declaration. -/
def arC (ds : List (Decl .impure)) (g : Name) : Nat := ((progC ds).arity? g).getD 0

/-- The runtime context: the companions' symbols and the arities; every number is a box. -/
def rtC (ds : List (Decl .impure)) : RtCtx :=
  { width := fun _ _ => 0, cloSym := fun f => sym (mangle (nameStr f) ++ "._clo"), arity := arC ds }

instance (ds : List (Decl .impure)) : NoKinds (rtC ds) := ⟨rfl, rfl⟩

/-- The emitted function of a declaration, after the pass. -/
def compC (P : IProg) (d : Decl .impure) : Option MFunc :=
  match Compiler.compileDecl (RC.rcProg P true) {} (RC.rcDecl P d true) false with
  | .ok (fn, _) => some fn
  | .error _ => none

/-- The emitter succeeds on every declaration after the pass. -/
def compB (ds : List (Decl .impure)) : Bool := ds.all fun d => (compC (progC ds) d).isSome

/-- The knot's table: the compiled declarations, the companions, `pg_apply_1`, the builtins. -/
def tableC (ds : List (Decl .impure)) (Cs Bs : List Name) : List (ByteArray × MFunc) :=
  ds.map (fun d => (sym (mangle (nameStr d.name)), (compC (progC ds) d).getD default)) ++
  (Cs.map (fun g => (sym (mangle (nameStr g) ++ "._clo"), cloLitN (mangle (nameStr g)) (arC ds g))) ++
  ((sym "pg_apply_1", applyRCLit) ::
  Bs.map (fun f => (sym (mangle (nameStr f)), (primLit f).getD default))))

/-- The symbols of the table, without the quotes. -/
def namesC (ds : List (Decl .impure)) (Cs Bs : List Name) : List String :=
  ds.map (fun d => mangle (nameStr d.name)) ++
  (Cs.map (fun g => mangle (nameStr g) ++ "._clo") ++
  ("pg_apply_1" :: Bs.map (fun f => mangle (nameStr f))))

theorem tableC_fst (ds : List (Decl .impure)) (Cs Bs : List Name) :
    (tableC ds Cs Bs).map (·.1) = (namesC ds Cs Bs).map sym := by
  simp [tableC, namesC, Function.comp_def]

/-- The table with the same fuel for every function. -/
def fueled (fuel : Nat) (t : List (ByteArray × MFunc)) : List (ByteArray × Nat × MFunc) :=
  t.map fun q => (q.1, fuel, q.2)

/-- The strings are distinct. -/
def nodupS : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupS xs

theorem nodupS_sound : ∀ {xs : List String}, nodupS xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupS, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.2 ⟨by simpa using h.1, nodupS_sound h.2⟩

theorem find_of_mem {s : ByteArray} {fn : MFunc} : ∀ {t : List (ByteArray × MFunc)},
    (t.map (·.1)).Nodup → (s, fn) ∈ t → t.find? (fun q => q.1 == s) = some (s, fn)
  | [], _, h => by cases h
  | q :: t, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have hne : (q.1 == s) = false := by
        refine beq_eq_false_iff_ne.2 fun e => hn.1 ?_
        rw [e]; exact List.mem_map.2 ⟨_, h, rfl⟩
      rw [List.find?_cons, hne]
      exact find_of_mem hn.2 h

theorem fueled_find {t : List (ByteArray × MFunc)} {s : ByteArray} {fn : MFunc} (fuel : Nat)
    (h : t.find? (fun q => q.1 == s) = some (s, fn)) :
    (fueled fuel t).find? (fun q => q.1 == s) = some (s, fuel, fn) := by
  unfold fueled
  rw [List.find?_map]
  show (t.find? (fun q => q.1 == s)).map _ = _
  rw [h]; rfl

/-- The names of the runtime functions. -/
def rcNames : List String := ["pg_inc", "pg_dec", "pg_free", "pg_alloc"]

theorem rcNames_sound {s : String} (h : s ∉ rcNames) : sym s ≠ sym "pg_inc" ∧ sym s ≠ sym "pg_dec" ∧
    sym s ≠ sym "pg_free" ∧ sym s ≠ sym "pg_alloc" := by
  refine ⟨fun e => h ?_, fun e => h ?_, fun e => h ?_, fun e => h ?_⟩ <;> rw [sym_inj e] <;>
    simp [rcNames]

/-- The fragment check of a declaration (`EvalDeclP` without the emitter). -/
def declC (P : IProg) (Cs Bs : List Name) (d : Decl .impure) : Bool :=
  match d.value, d.params.toList.mapM (fun p => rtyOf p.type), rtyOf d.type with
  | .code b, .ok tys, .ok .obj =>
    tys.all (fun t => decide (t = .obj)) && nodupB (declParams d) &&
    (declParams d).all (RC.declCtx P d true).isObj &&
    !hasSelfTail d.name (altTail (RC.declCtx P d true) (declParams d) b) &&
    dsynB (RC.rcProg P true) (RC.declCtx P d true).isObj (RC.paramFlags P) Cs Bs
      (tParams [] (declParams d)) b
  | _, _, _ => false

/-- **The fragment check of a program** (a kernel computation). -/
def rcFragB (ds : List (Decl .impure)) (Cs Bs : List Name) : Bool :=
  ds.all (fun d => match (progC ds).decl? d.name with
    | some d' => declC (progC ds) Cs Bs d'
    | none => false) &&
  Cs.all (fun g => decide (g ∈ ds.map (·.name)) && decide (0 < arC ds g) && decide (arC ds g < 8190)) &&
  Bs.all (fun f => decide (f ∈ natPrimsC)) &&
  nodupS (namesC ds Cs Bs) &&
  (namesC ds Cs Bs).all (fun s => decide (s ∉ rcNames) && decide (s ∉ rtNames))

/-- The functions of the table are those of the module `compileProgRC` emits from `root`. -/
def rcLinkB (ds : List (Decl .impure)) (root : Name) (Cs Bs : List Name) : Bool :=
  match compileProgRC (progC ds) [root] with
  | .ok C => (tableC ds Cs Bs).all fun q =>
      decide ((C.module.funcs.find? fun fn => sym fn.name == q.1) = some q.2)
  | .error _ => false

theorem primErase_progC (ds : List (Decl .impure)) : RCPass.PrimErase (progC ds) := by
  refine ⟨fun f ar g h vs w hw => ?_⟩
  simp only [progC] at h
  split at h
  · rename_i hf
    have key : ∀ {f' : Nat → Nat → Val}, impurePrims false f = (Mono.monoNatPrims false f).map ofMono →
        natPrims false f = some (nat2 f') → g (RCPass.eraseVals vs) = some (RCPass.eraseVal w) := by
      intro f' h0 h1
      have h' := h
      simp only [h0, Mono.monoNatPrims, h1, Option.map_some, ofMono, nat2, Option.some.injEq,
        Prod.mk.injEq] at h'
      obtain ⟨har, hg⟩ := h'
      have hw' := hw
      rw [← hg] at hw'
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hw'
      obtain ⟨ms, hms, hw'⟩ := hw'
      match ms, hw' with
      | [.nat a, .nat b], _ =>
        obtain rfl := mapM_toMono_nat2 hms
        have hr : primRes f [.num a, .num b] = some w := by
          simp only [primRes, h, ← har, List.length_cons, List.length_nil, Nat.zero_add, ite_true]
          exact hw
        obtain ⟨c, rfl⟩ := primRes_num hf hr
        exact hw
    have key1 : ∀ {f' : Nat → Val}, impurePrims false f = (Mono.monoNatPrims false f).map ofMono →
        natPrims false f = some (nat1 f') → g (RCPass.eraseVals vs) = some (RCPass.eraseVal w) := by
      intro f' h0 h1
      have h' := h
      simp only [h0, Mono.monoNatPrims, h1, Option.map_some, ofMono, nat1, Option.some.injEq,
        Prod.mk.injEq] at h'
      obtain ⟨har, hg⟩ := h'
      have hw' := hw
      rw [← hg] at hw'
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hw'
      obtain ⟨ms, hms, hw'⟩ := hw'
      match ms, hw' with
      | [.nat a], _ =>
        obtain rfl := mapM_toMono_nat1 hms
        have hr : primRes f [.num a] = some w := by
          simp only [primRes, h, ← har, List.length_cons, List.length_nil, Nat.zero_add, ite_true]
          exact hw
        obtain ⟨c, rfl⟩ := primRes_num hf hr
        exact hw
    clear hw
    simp only [natPrimsC, List.mem_cons, List.not_mem_nil, or_false] at hf
    -- one goal per entry of the list, whatever its length
    repeat' first | (rcases hf with rfl | hf) | subst hf
    all_goals first | exact key rfl rfl | exact key1 rfl rfl
  · cases h

theorem noRC_progC {ds : List (Decl .impure)} {Cs Bs : List Name} (h : rcFragB ds Cs Bs = true) :
    RCPass.NoRC (progC ds) := by
  intro f d hd
  obtain ⟨hm, hn⟩ := IProg.ofDecls_decl hd
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1.1.1.1 d hm
  rw [hn, hd] at h1
  simp only [declC] at h1
  split at h1
  · rename_i b tys hv _ _
    simp only [Bool.and_eq_true] at h1
    have := eraseRC_dsynP (dsynB_sound _ _ h1.2)
    unfold RCPass.eraseDecl
    rw [hv]
    simp only [this, ← hv]
  · cases h1

open Veir Veir.Data in
/-- **The computed check gives `CallSpecC` for every declaration of the program, at every level of
    the counted knot**, with the budget of its evaluation (`costF`) and the precondition that the
    call returns (`PreE`). -/
theorem callSpecC_of_rcCheck [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {Cs Bs : List Name} (h : rcFragB ds Cs Bs = true)
    (hcomp : compB ds = true) :
    ∀ n, ∀ g ∈ ds.map (·.name), CallSpecC (rtC ds) (RC.rcProg (progC ds) true)
      (knotRC T fi (fueled fuel (tableC ds Cs Bs)) n) g (arC ds g) (costF (progC ds) g)
      (PreE (progC ds) Cs (arC ds) g) := by
  have hno := noRC_progC h
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hds, hCs⟩, hBs⟩, hnd⟩, hnm⟩ := h
  have hndt : ((tableC ds Cs Bs).map (·.1)).Nodup := by
    rw [tableC_fst]
    exact List.Pairwise.map _ (fun _ _ hne e => hne (sym_inj e)) (nodupS_sound hnd)
  have hlook : ∀ s fn, (s, fn) ∈ tableC ds Cs Bs →
      (fueled fuel (tableC ds Cs Bs)).find? (fun q => q.1 == s) = some (s, fuel, fn) :=
    fun s fn hm => fueled_find fuel (find_of_mem hndt hm)
  have mD : ∀ d ∈ ds, mangle (nameStr d.name) ∈ namesC ds Cs Bs := fun d hd =>
    List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)
  have mC : ∀ g ∈ Cs, mangle (nameStr g) ++ "._clo" ∈ namesC ds Cs Bs := fun g hg =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩))
  have mB : ∀ f ∈ Bs, mangle (nameStr f) ∈ namesC ds Cs Bs := fun f hf =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨f, hf, rfl⟩)))
  refine callSpecC_knot_evalP hT8 hT hT16 hT64 hTp fi (N := false) rfl (R := rtC ds) rfl
    (primErase_progC ds) hno
    (fueled fuel (tableC ds Cs Bs)) (ds.map (·.name)) Cs Bs (arC ds) ?_ ?_ (fun g hg => (hCs g hg).1.1)
    ?_ (fun _ => ⟨_, _, hlook (sym "pg_apply_1") applyRCLit ?_⟩) ?_ ?_
  · intro f fd ps hs
    have hd := hs.1
    cases h' : (progC ds).decl? f with
    | none =>
      have : (RC.rcProg (progC ds) true).decl? f = none := by
        show ((progC ds).decl? f).map _ = none; rw [h']; rfl
      rw [this] at hd; cases hd
    | some d' =>
      obtain ⟨hm, hn⟩ := IProg.ofDecls_decl h'
      exact List.mem_map.2 ⟨d', hm, hn⟩
  · intro g hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hg
    have h1 := hds d hd
    split at h1
    · rename_i d' hd'
      obtain ⟨hm', hn⟩ := IProg.ofDecls_decl hd'
      simp only [declC] at h1
      split at h1
      · rename_i b tys hv htys hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h1
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h1
        obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hnm _ (mD d' hm')).1
        have hs := List.all_eq_true.1 hcomp d' hm'
        obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.1 hs
        have hc : ∃ ms', Compiler.compileDecl (RC.rcProg (progC ds) true) {} (RC.rcDecl (progC ds) d' true)
            false = .ok (fn, ms') := by
          unfold compC at hfn
          split at hfn
          · rename_i fn' ms' hc; cases hfn; exact ⟨ms', hc⟩
          · cases hfn
        obtain ⟨ms', hc⟩ := hc
        have ht : (sym (mangle (nameStr d'.name)), fn) ∈ tableC ds Cs Bs :=
          List.mem_append_left _ (List.mem_map.2 ⟨d', hm', by rw [hfn]; rfl⟩)
        rw [← hn]
        refine ⟨d', b, tys, fn, {}, ms', fuel, by rw [hn]; exact hd', hv, htys, h1, hr, nodupB_sound h2, h3,
          h4, h5, hc, hlook _ _ ht, n1, n2, n3, n4, ?_⟩
        have : (progC ds).decl? d'.name = some d' := by rw [hn]; exact hd'
        simp [arC, IProg.arity?, this]
      · cases h1
    · cases h1
  · intro g hg
    obtain ⟨⟨h1, h2⟩, h3⟩ := hCs g hg
    exact ⟨rfl, rfl, h2, h3, rcNames_sound (hnm _ (mC g hg)).1, _, _, hlook _ _
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)))⟩
  · exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
  · intro f hf
    have h1 := hBs f hf
    refine ⟨h1, by simp [progC, h1], (hnm _ (mB f hf)).1, fuel, fun fn hfn => hlook _ _ ?_⟩
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_map.2 ⟨f, hf, by rw [hfn]; rfl⟩)))
  · intro s hs
    rw [List.find?_eq_none]
    intro q hq
    simp only [beq_iff_eq]
    intro e
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    have : q'.1 ∈ (tableC ds Cs Bs).map (·.1) := List.mem_map.2 ⟨q', hq', rfl⟩
    rw [tableC_fst] at this
    obtain ⟨s', hs', he⟩ := List.mem_map.1 this
    have hss : s' = s := sym_inj (he.trans e)
    subst hss
    exact (hnm _ hs').2 hs

end PureVeir.Proof.RcMain
