module

public import PureVeir.Proof.KnotRt

/-!
# Tables of primitives: the call simulated once for an arbitrary entry

An `Entry` gives what the simulation needs of a primitive: its name, the representations of its
arguments and result, its meaning on λpure values (`sem`), the function that the module contains for
it (`impl`), the external symbols that function calls (`exts`), and what is assumed of those symbols
(`contract`). `EntryOK R e` says that `impl` computes `sem` under `contract`; it is proved once per
entry, outside the simulation.

* `linkedEntry`: the entry whose `impl` is one call of a symbol (`stubFn`), for every signature;
  `linkedEntry_ok` proves `EntryOK` for all of them, from the contract `LinkContract` at the symbol.
* `knotT`, `KnotLinkedT`: PG-LEANRT's model and link conditions over a table; the types of the
  external symbols are a parameter `X` (`rtTy` today).
* `knotT_entry`: **the call of an arbitrary entry**, at every fuel. It does not mention a primitive.
* `knotT_correct`, `pure_veir_correctT`: the knot and the main theorem over a table. The only
  hypothesis on external code is `∀ e ∈ tbl, e.contract R (interpretSym M)`.
* `natEntry`, `knotLinkedT_nat`: the builtins of `specPrims` as a table, from the existing lemmas.

The source side enters through one condition, `KnotLinkedT.calls`: a λpure call of the entry's name
returns only `sem`. It holds for a builtin with a rule (`callDecl_prim`) and for a declaration of the
program that serves as reference body; `knotT_correct` does not distinguish the two.
-/

@[expose] public section

namespace PureVeir.Proof.Prim

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## Entries -/

/-- A primitive, as the simulation sees it. -/
structure Entry where
  /-- The Lean function it replaces. -/
  name : Name
  /-- The representations of the arguments. -/
  ps : List RTy
  /-- The representation of the result. -/
  rt : RTy
  /-- The meaning on λpure values. -/
  sem : List IVal → Option IVal
  /-- The function of the module: inline code, or a call of a symbol (`stubFn`). -/
  impl : MFunc
  /-- The external symbols `impl` calls, as declarations (functions without blocks). -/
  exts : List MFunc
  /-- What is assumed of the external symbols. -/
  contract : RtCtx → CallOracle → Prop

/-- The names of the external symbols. -/
def Entry.syms (e : Entry) : List String := e.exts.map (·.name)

/-- The postcondition of a call: an extension of the memory and one value related to `w`. -/
def Post (R : RtCtx) (rt : RTy) (w : IVal) (m : MemoryState)
    (r : MemoryState × Array RuntimeValue) : Prop :=
  Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt w rv

/-- `fn` computes the meaning of `e` under the contract of `e` (`PrimFnSpec` with the meaning and
    the assumption on external code as parameters). `pg_alloc` is the allocator (`knotT_alloc`), so that the
    function of an entry can allocate (the stub of a kernel allocates its result). -/
def Entry.FnSpec (e : Entry) (R : RtCtx) (T : MTy → TypeAttr) (fn : MFunc) : Prop :=
  (∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩) →
  ∀ (call : CallOracle), (∀ a m, ∃ op, call (sym "pg_unsupported") a m = .fail op) →
  (∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) → e.contract R call →
  ∀ (k : Nat) (m : MemoryState) (vs : List IVal) (args : List RuntimeValue) (w : IVal),
    HeapInv m → RvListT R m e.ps vs args → e.sem vs = some w →
    OkOrFail (runFuncCFG T call k fn args.toArray m) (Post R e.rt w m)

/-- `E'` fails or returns as `E` at the symbols `ss`. -/
def FailsOrAs (ss : List String) (E E' : CallOracle) : Prop :=
  ∀ s ∈ ss, ∀ a m (Q : MemoryState × Array RuntimeValue → Prop),
    OkOrFail (E (sym s) a m) Q → OkOrFail (E' (sym s) a m) Q

/-- The obligations of an entry. None of them mentions a program or another entry. -/
structure EntryOK (R : RtCtx) (e : Entry) : Prop where
  name : e.impl.name = mangle (nameStr e.name)
  ret : e.impl.ret = e.rt.mty
  /-- The contract concerns only the symbols `syms`, and allows failure. -/
  stable : ∀ E E', FailsOrAs e.syms E E' → e.contract R E → e.contract R E'
  run : ∀ T, e.FnSpec R T e.impl

/-! ## The entry that calls one symbol, for every signature

`stubFn` and `run_stub` are in `Proof/PrimCall.lean`. -/

/-- **The contract of linked code at a symbol**: on arguments related to values where `sem` is
    defined, the symbol fails, or returns one value related to the result; new objects lie outside
    the existing ones, whose bytes are unchanged (`RtAlloc`, so in particular the inputs). -/
def LinkContract (s : String) (ps : List RTy) (rt : RTy) (sem : List IVal → Option IVal)
    (R : RtCtx) (E : CallOracle) : Prop :=
  ∀ (m : MemoryState) (vs : List IVal) (args : List RuntimeValue) (w : IVal),
    HeapInv m → RvListT R m ps vs args → sem vs = some w →
    OkOrFail (E (sym s) args.toArray m) fun r =>
      RtAlloc m r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt w rv

/-- The entry that calls the symbol `s`. -/
def linkedEntry (g : Name) (s : String) (ps : List RTy) (rt : RTy)
    (sem : List IVal → Option IVal) : Entry where
  name := g
  ps := ps
  rt := rt
  sem := sem
  impl := stubFn (mangle (nameStr g)) s ps rt
  exts := [{ name := s, params := ps.map RTy.mty, ret := rt.mty, blocks := [] }]
  contract := LinkContract s ps rt sem

theorem rvListT_mono {R : RtCtx} {m m' : MemoryState} (he : Extends m m') {ps : List RTy}
    {vs : List IVal} {args : List RuntimeValue} (h : RvListT R m ps vs args) :
    RvListT R m' ps vs args :=
  ⟨h.1, h.2.1, fun j h1 h2 h3 => Rv_mono_ext he (h.2.2 j h1 h2 h3)⟩

/-- **Every linked entry meets its obligations**, for every signature, meaning and symbol. -/
theorem linkedEntry_ok (R : RtCtx) (g : Name) (s : String) (ps : List RTy) (rt : RTy)
    (sem : List IVal → Option IVal) : EntryOK R (linkedEntry g s ps rt sem) where
  name := rfl
  ret := rfl
  stable := fun _ _ h hc m vs args w hi hr hs =>
    h s (List.mem_singleton.mpr rfl) _ _ _ (hc m vs args w hi hr hs)
  run := fun T _ call _ _ hc k m vs args w hinv hrl hs => by
    cases k with
    | zero => exact .inl (runFuncCFG_zero T call _ _ m)
    | succ k =>
      show OkOrFail (runFuncCFG T call (k + 1) (stubFn _ s ps rt) args.toArray m) _
      rw [run_stub T call k _ s ps rt m args (hrl.2.1.trans hrl.1)]
      exact callRet_spec (m := m) (fun m' rv => Rv R m' rt w rv) (fun _ _ _ he h => Rv_mono_ext he h)
        (hc { m with depth := m.depth + 1 } vs args w (heapInv_depth hinv _)
          (rvListT_mono (extends_depth m _) hrl) hs)

/-! ## The model over a table -/

open Classical in
/-- `rtCall` with the result types of the external symbols as a parameter. -/
noncomputable def extCall (T : MTy → TypeAttr) (X : ByteArray → Option MTy) (E : CallOracle)
    (s : ByteArray) (a : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match X s with
  | some t =>
    match E s a m with
    | .ok (m', rs) => if RsConform T t rs then .ok (m', rs) else .fail none
    | x => x
  | none => .fail none

theorem extCall_none {T : MTy → TypeAttr} {X : ByteArray → Option MTy} {E : CallOracle} {s : ByteArray}
    {a : Array RuntimeValue} {m : MemoryState} (h : X s = none) : extCall T X E s a m = .fail none := by
  simp [extCall, h]

theorem extCall_okOrFail {T : MTy → TypeAttr} {X : ByteArray → Option MTy} {E : CallOracle}
    {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {Q : MemoryState × Array RuntimeValue → Prop} (h : OkOrFail (E s a m) Q) :
    OkOrFail (extCall T X E s a m) Q := by
  unfold extCall
  split
  · rcases h with ⟨e, he⟩ | ⟨⟨m', rs⟩, he, hq⟩
    · exact .inl ⟨e, by rw [he]⟩
    · rw [he]; simp only
      split
      · exact .inr ⟨_, rfl, hq⟩
      · exact .inl ⟨none, rfl⟩
  · exact .inl ⟨none, rfl⟩

open Classical in
/-- `knotCall2CE` with the external symbols `X`. -/
noncomputable def knotT (T : MTy → TypeAttr) (X : ByteArray → Option MTy) (R : RtCtx) (Pg : IProg)
    (E : CallOracle) (fns : List MFunc) : Nat → CallOracle
  | 0 => fun s a m => if s = sym "pg_alloc" then pgAlloc a m else .fail none
  | k + 1 => fun s a m =>
    if s = sym "pg_alloc" then pgAlloc a m
    else if s = sym "pg_apply_1" then
      match RtHandlers.applyOneFnP (knotT T X R Pg E fns k) (T (.i 16)) (T .ptr) a m with
      | .ok (m', rs) => if RsConform T .ptr rs then .ok (m', rs) else .fail none
      | x => x
    else match fns.find? (fun fn => sym fn.name == s) with
      | some fn =>
        if CallGuard T R Pg fn s a m then
          match runFuncCFG T (knotT T X R Pg E fns k) k fn a m with
          | .ok (m', rs) => if RsConform T fn.ret rs then .ok (m', rs) else .fail none
          | x => x
        else .fail none
      | none => extCall T X E s a m

/-- At today's external symbols the model is today's model. -/
theorem knotT_rtTy (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (E : CallOracle)
    (fns : List MFunc) : ∀ k, knotT T rtTy R Pg E fns k = knotCall2CE T R Pg E fns k
  | 0 => by funext s a m; simp only [knotT, knotCall2CE]
  | k + 1 => by
    funext s a m
    simp only [knotT, knotCall2CE, knotT_rtTy T R Pg E fns k]
    rfl

/-- The conditions on a program with a table: `KnotLinked2P` and `RtNamesOK`, `RtCloOK`, with the
    table in place of `specPrims`. -/
structure KnotLinkedT (X : ByteArray → Option MTy) (tbl : List Entry) (R : RtCtx) (Pg : IProg)
    (fns : List MFunc) : Prop where
  /-- A declaration whose name is not in the table is compiled. -/
  find : ∀ g d fn, Pg.decl? g = some d → (∀ e ∈ tbl, e.name ≠ g) →
    fns.find? (fun fn => sym fn.name == sym (mangle (nameStr g))) = some fn →
    d.name = g ∧ DeclOK R Pg d ∧ ∃ ms ms', Compiler.compileDecl Pg ms d false R.bitTag = .ok (fn, ms')
  clo : ∀ f fn, ((∃ d, Pg.decl? f = some d) ∨ (Pg.prim? f).isSome) →
    fns.find? (fun fn => sym fn.name == R.cloSym f) = some fn →
    ∃ d, Pg.decl? f = some d ∧ ObjSig Pg f d ∧ ∃ ms ms', Compiler.compileClo Pg ms f = .ok (fn, ms')
  notAlloc : ∀ g d, Pg.decl? g = some d → mangle (nameStr g) ≠ "pg_alloc" ∧
    mangle (nameStr g) ≠ "pg_apply_1"
  cloNot : ∀ f, ((∃ d, Pg.decl? f = some d) ∨ (Pg.prim? f).isSome) →
    R.cloSym f ≠ sym "pg_alloc" ∧ R.cloSym f ≠ sym "pg_apply_1"
  notUnsupported : ∀ fn ∈ fns, fn.name ≠ "pg_unsupported"
  /-- No function of the module, declaration or companion has the symbol of an external. -/
  notExt : ∀ fn ∈ fns, X (sym fn.name) = none
  declExt : ∀ g d, Pg.decl? g = some d → X (sym (mangle (nameStr g))) = none
  cloExt : ∀ f, ((∃ d, Pg.decl? f = some d) ∨ (Pg.prim? f).isSome) → X (R.cloSym f) = none
  extAlloc : X (sym "pg_alloc") = none
  extApply : X (sym "pg_apply_1") = none
  extUnsupported : X (sym "pg_unsupported") = none
  /-- The signature of an entry whose name is declared is that of the declaration. -/
  sig : ∀ e ∈ tbl, ∀ d ps rt, SigT Pg e.name d ps rt → ps = e.ps ∧ rt = e.rt
  /-- The builtins of the λpure semantics are entries of the table. -/
  prim : ∀ g ps rt, PrimSig Pg g ps rt → ∃ e ∈ tbl, e.name = g ∧ e.ps = ps ∧ e.rt = rt
  /-- **The source side**: a call of the entry's name returns only the entry's meaning. -/
  calls : ∀ e ∈ tbl, ∀ n vs w, callDecl Pg n e.name vs = .ok w → e.sem vs = some w
  entryNot : ∀ e ∈ tbl, mangle (nameStr e.name) ≠ "pg_alloc" ∧
    mangle (nameStr e.name) ≠ "pg_apply_1" ∧ X (sym (mangle (nameStr e.name))) = none
  syms : ∀ e ∈ tbl, ∀ s ∈ e.syms, (X (sym s)).isSome
  stable : ∀ e ∈ tbl, ∀ E E', FailsOrAs e.syms E E' → e.contract R E → e.contract R E'
  /-- The function found for an entry computes its meaning. -/
  impl : ∀ e ∈ tbl, ∀ fn,
    fns.find? (fun fn => sym fn.name == sym (mangle (nameStr e.name))) = some fn →
    fn.ret = e.rt.mty ∧ ∀ T, e.FnSpec R T fn

section
variable {T : MTy → TypeAttr} {X : ByteArray → Option MTy} {tbl : List Entry} {R : RtCtx} {Pg : IProg}
  {E : CallOracle} {fns : List MFunc}

theorem knotT_alloc (k : Nat) : ∀ a m, knotT T X R Pg E fns k (sym "pg_alloc") a m = pgAlloc a m := by
  intro a m; cases k <;> simp [knotT]

theorem ext_find (hL : KnotLinkedT X tbl R Pg fns) {s : ByteArray} (hs : (X s).isSome) :
    fns.find? (fun fn => sym fn.name == s) = none := by
  rw [List.find?_eq_none]
  intro fn hfn hp
  simp only [beq_iff_eq] at hp
  rw [← hp, hL.notExt fn hfn] at hs
  cases hs

theorem knotT_unsupported (hL : KnotLinkedT X tbl R Pg fns) (k : Nat) (a : Array RuntimeValue)
    (m : MemoryState) : ∃ op, knotT T X R Pg E fns k (sym "pg_unsupported") a m = .fail op := by
  have hne : sym "pg_unsupported" ≠ sym "pg_alloc" := sym_ne (by decide)
  have hne2 : sym "pg_unsupported" ≠ sym "pg_apply_1" := sym_ne (by decide)
  cases k with
  | zero => exact ⟨none, by simp [knotT, hne]⟩
  | succ k =>
    simp only [knotT, hne, hne2, ite_false]
    split
    · rename_i fn hfn
      obtain ⟨hmem, hp⟩ := find?_some_mem hfn
      simp only [beq_iff_eq] at hp
      exact absurd (sym_inj hp) (hL.notUnsupported fn hmem)
    · exact ⟨none, extCall_none hL.extUnsupported⟩

/-- The model at external symbols fails or returns as the external code. -/
theorem knotT_ext (hL : KnotLinkedT X tbl R Pg fns) {ss : List String}
    (hs : ∀ s ∈ ss, (X (sym s)).isSome) (k : Nat) : FailsOrAs ss E (knotT T X R Pg E fns k) := by
  intro s h a m Q hQ
  have hne : sym s ≠ sym "pg_alloc" := fun e => by
    have := hs s h; rw [e, hL.extAlloc] at this; cases this
  have hne2 : sym s ≠ sym "pg_apply_1" := fun e => by
    have := hs s h; rw [e, hL.extApply] at this; cases this
  cases k with
  | zero => exact .inl ⟨none, by simp [knotT, hne]⟩
  | succ k =>
    simp only [knotT, hne, hne2, ite_false, ext_find hL (hs s h)]
    exact extCall_okOrFail hQ

/-- **The call of a primitive, once for an arbitrary entry.** At every fuel `k` of the model and
    every fuel `j` of the source, the model's call of the entry's symbol agrees with λpure's call of
    the entry's name, from the contract of the entry at the external code `E`. -/
theorem knotT_entry {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hL : KnotLinkedT X tbl R Pg fns) {e : Entry} (he : e ∈ tbl) (hc : e.contract R E) (j k : Nat) :
    CallSpecT R Pg (knotT T X R Pg E fns k) e.name e.ps e.rt j := by
  intro m vs args w hinv hrl hcd
  have hres := hL.calls e he j vs w hcd
  obtain ⟨hna, hna2, hx⟩ := hL.entryNot e he
  have hne : sym (mangle (nameStr e.name)) ≠ sym "pg_alloc" := sym_ne hna
  have hne2 : sym (mangle (nameStr e.name)) ≠ sym "pg_apply_1" := sym_ne hna2
  cases k with
  | zero => exact .inl ⟨none, by simp [knotT, hne]⟩
  | succ k =>
    simp only [knotT, hne, hne2, ite_false]
    split
    · rename_i fn hf
      obtain ⟨hret, hspec⟩ := hL.impl e he fn hf
      split
      · have hP : ∀ r : MemoryState × Array RuntimeValue, Post R e.rt w m r →
            RsConform T fn.ret r.2 := by
          rintro ⟨m', rs⟩ ⟨-, -, rv, hrs, hrv⟩ x hx
          simp only at hrs; subst hrs
          simp at hx; subst hx
          rw [hret]; exact rv_conforms hT hTi hrv
        refine OkOrFail.check ?_ hP
        exact hspec T hTi _ (knotT_unsupported hL k) (knotT_alloc k)
          (hL.stable e he _ _ (knotT_ext hL (hL.syms e he) k) hc) k m vs args w hinv hrl hres
      · exact .inl ⟨none, rfl⟩
    · exact .inl ⟨none, extCall_none hx⟩

/-- **The knot over a table** (`knot2CE` with the table for the fixed list). -/
theorem knotT_correct {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (harAll : ∀ g ar, Pg.arity? g = some ar → ar < 2 ^ 16)
    (hL : KnotLinkedT X tbl R Pg fns) (hm : ∀ e ∈ tbl, e.contract R E) :
    ∀ n, (∀ k g d ps rt, SigT Pg g d ps rt → CallSpecT R Pg (knotT T X R Pg E fns k) g ps rt n) ∧
      (∀ k f, CloSpecT R Pg (knotT T X R Pg E fns k) f n) := by
  obtain ⟨sg, hT8⟩ := hTi 8
  obtain ⟨sg16, hT16⟩ := hTi 16
  obtain ⟨sg32, hT32⟩ := hTi 32
  obtain ⟨sg64, hT64⟩ := hTi 64
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16 := fun f d hs => by
      have hp : Pg.arity? f = some d.params.size := by simp [IProg.arity?, hs.1]
      rw [hRar f _ hp]; exact harAll f _ hp
    have hap : ∀ k j, j < n → ApplySpec R Pg (knotT T X R Pg E fns k) j := by
      intro k j hj m f us v w c x hinv hc hx hlt hP hsrc
      have hne : sym "pg_apply_1" ≠ sym "pg_alloc" := fun h => by
        have := sym_inj h; simp at this
      cases k with
      | zero => exact .inl ⟨none, by simp [knotT, hne]⟩
      | succ k =>
        simp only [knotT, hne, ite_false, ite_true, RtHandlers.applyOneFnP_val]
        have har : R.arity f < 2 ^ 16 := harAll f _ hP
        refine OkOrFail.check ((pg_apply_1_total hT16 hT hinv hc hx hlt har hP ((ih j hj).2 k f) hsrc).mono
          fun r ⟨he, hi, q, hq, hr⟩ => ⟨he, hi, .addr (.val q), hq, hr⟩) ?_
        rintro ⟨m', rs⟩ ⟨-, -, rv, hrs, hrv⟩
        simp only at hrs; subst hrs
        obtain ⟨p, rfl⟩ := rv_obj_addr hrv
        exact rsConform_addr hT p
    have hA : ∀ k g d ps rt, SigT Pg g d ps rt → CallSpecT R Pg (knotT T X R Pg E fns k) g ps rt n := by
      intro k g d ps rt hsig
      by_cases hgt : ∃ e ∈ tbl, e.name = g
      · obtain ⟨e, he, rfl⟩ := hgt
        obtain ⟨rfl, rfl⟩ := hL.sig e he d ps rt hsig
        exact knotT_entry hT hTi hL he (hm e he) n k
      have hgt' : ∀ e ∈ tbl, e.name ≠ g := fun e he h => hgt ⟨e, he, h⟩
      intro m vs args w hinv hrl hcd
      obtain ⟨hd, ⟨b0, hb0⟩, hps, hrt⟩ := hsig
      have hne : sym (mangle (nameStr g)) ≠ sym "pg_alloc" := fun h =>
        (hL.notAlloc g d hd).1 (sym_inj h)
      have hne2 : sym (mangle (nameStr g)) ≠ sym "pg_apply_1" := fun h =>
        (hL.notAlloc g d hd).2 (sym_inj h)
      cases k with
      | zero => exact .inl ⟨none, by simp [knotT, hne]⟩
      | succ k =>
        simp only [knotT, hne, hne2, ite_false]
        split
        · rename_i fn hfn
          obtain ⟨hname, ⟨body, tys, rt', hbody, htys, hrt', Γ, Δ, hΓp, hcode⟩, ms, ms', hc⟩ :=
            hL.find g d fn hd hgt' hfn
          split
          · rename_i hg
            obtain ⟨hgl, -, hsrcok⟩ := hg
            have htp : tys = ps := by rw [hps] at htys; cases htys; rfl
            have hrr : rt' = rt := by rw [hrt] at hrt'; cases hrt'; rfl
            subst htp hrr
            have hret : fn.ret = rt'.mty := compileDecl_ret hrt' hc
            refine OkOrFail.check ?_ (fun r hq => ?_)
            rotate_left
            · obtain ⟨m', rs⟩ := r
              obtain ⟨-, -, rv, hrs, hrv⟩ := hq
              simp only at hrs; subst hrs
              intro x hx; simp at hx; subst hx
              rw [hret]; exact rv_conforms hT hTi hrv
            have hsok : ∀ n', callDecl Pg n' g vs = .ok w →
                SrcOK R Pg d.name n' (bindParams [] (declParams d) vs) body := fun n' h => by
              rw [hname]
              exact hsrcok g d body tys rt' n' vs w ⟨hd, ⟨b0, hb0⟩, hps, hrt⟩ rfl hbody
                (by simpa using hrl) h
            have hpm : PapMem R Pg m := papMem_of_globalsOK hgl
            have hlen : vs.length = d.params.size := by
              obtain ⟨j', hj', hl, -⟩ := callDecl_inv' hd hbody hcd; exact hl
            have hargs : args.length = d.params.size := by rw [← hrl.1]; exact hlen
            have hcall : ∀ a m, knotT T X R Pg E fns k (sym "pg_alloc") a m = pgAlloc a m :=
              knotT_alloc k
            have hcsT : ∀ g' d' ps' rt'', FSig Pg g' d' ps' rt'' → ∀ j, j < n →
                CallSpecT R Pg (knotT T X R Pg E fns k) g' ps' rt'' j :=
              fun g' d' ps' rt'' hs j hj => hs.elim (fun hs => (ih j hj).1 k g' d' ps' rt'' hs)
                (fun hp => by
                  obtain ⟨e, he, rfl, rfl, rfl⟩ := hL.prim g' ps' rt'' hp
                  exact knotT_entry hT hTi hL he (hm e he) j k)
            have hcs : ∀ g' d', ObjSig Pg g' d' → ∀ j, j < n →
                CallSpec R Pg (knotT T X R Pg E fns k) g' j :=
              fun g' d' hs j hj => callSpec_of_T hs ((ih j hj).1 k g' d' _ _ (SigT.of_obj hs))
            rcases hcode with ⟨hself, hC⟩ | ⟨hself, hC⟩
            · have hd' : Pg.decl? d.name = some d := by rw [hname]; exact hd
              have hsrc : callDecl Pg n d.name vs = .ok w := by rw [hname]; exact hcd
              exact compileDecl_loop_correctT hT hcall hT8 hT64 hT16 hT32 hbody hC hΓp hself hd'
                htys hrt' hc hlen hargs (fun j h1 h2 h3 => hrl.2.2 j h1 h2 h3) hinv hsrc
                (hsok _ hcd) hcs hcsT (fun j hj => hap k j hj) hRar hRclo har16 hpm k
            · obtain ⟨n', hn', -, hsrc⟩ := callDecl_inv' hd hbody hcd
              have hsok' := SrcOK.anti _ _ _ n' (hsok _ hcd) (by omega)
              exact compileDecl_cfg_correctT hT hcall hT8 hT64 hT16 hT32 hbody hC hΓp hself htys
                hrt' hc hlen hargs (fun j h1 h2 h3 => hrl.2.2 j h1 h2 h3) hinv hsrc hsok'
                (fun g' d' hs j hj => hcs g' d' hs j (by omega))
                (fun g' d' ps' rt'' hs j hj => hcsT g' d' ps' rt'' hs j (by omega))
                (fun j hj => hap k j (by omega)) hRar hRclo har16 hpm k
          · exact .inl ⟨none, rfl⟩
        · exact .inl ⟨none, extCall_none (hL.declExt g d hd)⟩
    refine ⟨hA, ?_⟩
    intro k f m₀ arr vs w hinv hl hargs hcd
    have hdp := callDecl_decl_or_prim hcd
    have ⟨hn1, hn2⟩ := hL.cloNot f hdp
    suffices h : OkOrFail (knotT T X R Pg E fns k (R.cloSym f) #[.addr (.val arr)] m₀)
        fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ p, r.2 = #[.addr (.val p)] ∧
          RObj R r.1 w p.address.toNat by
      refine ⟨h.noUB, fun m₁ rs hr => ?_⟩
      rcases h with ⟨op, hf⟩ | ⟨a, ha, hq⟩
      · rw [hr] at hf; cases hf
      · rw [hr] at ha; cases ha; exact hq
    cases k with
    | zero => exact .inl ⟨none, by simp [knotT, hn1]⟩
    | succ k =>
      simp only [knotT, hn1, hn2, ite_false]
      split
      · rename_i fn hfn
        obtain ⟨d, hd, hsig, ms, ms', hc⟩ := hL.clo f fn hdp hfn
        split
        · have hp : Pg.arity? f = some d.params.size := by simp [IProg.arity?, hd]
          have hlen : vs.length = d.params.size := by rw [hl, hRar f _ hp]
          have hcs : CallSpec R Pg (knotT T X R Pg E fns k) f n :=
            callSpec_of_T hsig (hA k f d _ _ (SigT.of_obj hsig))
          refine OkOrFail.check (clo_run hT hsig hc hinv hlen hargs hcs hcd k) ?_
          rintro ⟨m', rs⟩ ⟨-, -, p, hrs, -⟩
          simp only at hrs; subst hrs
          rw [compileClo_ret hc]; exact rsConform_addr hT p
        · exact .inl ⟨none, rfl⟩
      · exact .inl ⟨none, extCall_none (hL.cloExt f hdp)⟩

end

/-! ## The main theorem over a table -/

/-- `tyOf2P` with the external symbols `X`. -/
def tyOfT (X : ByteArray → Option MTy) (fns : List MFunc) (s : ByteArray) : Option MTy :=
  if s = sym "pg_unsupported" then some .ptr else
  match X s with
  | some t => some t
  | none => tyOf2 fns s

/-- A result of the model with the module's external code is a result of the masked oracle. -/
theorem knotT_le_mask {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {X : ByteArray → Option MTy} {tbl : List Entry} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (happ : RtHandlers.ApplyLinkCP M T) (hL : KnotLinkedT X tbl R Pg fns)
    (hlink : ∀ fn ∈ fns, FuncLinkMask M T (tyOfT X fns) fn) :
    ∀ k, OracleLe (knotT T X R Pg (interpretSym M) fns k) (maskOracle M T (tyOfT X fns)) := by
  have hau : sym "pg_alloc" ≠ sym "pg_unsupported" := sym_ne (by decide)
  have hpu : sym "pg_apply_1" ≠ sym "pg_unsupported" := sym_ne (by decide)
  have hmask : ∀ s a m m' rs, interpretSym M s a m = .ok (m', rs) →
      (∀ t, tyOfT X fns s = some t → RsConform T t rs) →
      maskOracle M T (tyOfT X fns) s a m = .ok (m', rs) := by
    intro s a m m' rs hI hc
    unfold maskOracle; rw [hI]; simp only; rw [ite_eq_left hc]
  have halloc : ∀ a m r, pgAlloc a m = .ok r →
      maskOracle M T (tyOfT X fns) (sym "pg_alloc") a m = .ok r := by
    intro a m r h
    obtain ⟨m', rs⟩ := r
    refine hmask _ a m m' rs (by rw [hcall, h]) fun t ht => ?_
    simp only [tyOfT, hau, hL.extAlloc, tyOf2, true_or, ite_true, ite_false, Option.some.injEq] at ht
    subst ht; exact pgAlloc_conforms hT h
  intro k
  induction k with
  | zero =>
    intro s a m r h
    simp only [knotT] at h
    split at h
    · rename_i hs; subst hs; exact halloc a m r h
    · cases h
  | succ k ih =>
    intro s a m r h
    simp only [knotT] at h
    split at h
    · rename_i hs; subst hs; exact halloc a m r h
    · rename_i hs0
      split at h
      · rename_i hs; subst hs
        cases hrun : RtHandlers.applyOneFnP (knotT T X R Pg (interpretSym M) fns k) (T (.i 16)) (T .ptr) a m with
        | ok v =>
          obtain ⟨m', rs⟩ := v
          rw [hrun] at h
          simp only at h
          split at h
          · rename_i hc
            cases h
            have h1 := RtHandlers.applyOneFnP_le (mask_oracleLe M T _) _ _ a m _
              (RtHandlers.applyOneFnP_le ih _ _ a m _ hrun)
            refine hmask _ a m m' rs (happ a m _ h1 hc) fun t ht => ?_
            simp only [tyOfT, hpu, hL.extApply, tyOf2, or_true, ite_true, ite_false,
              Option.some.injEq] at ht
            subst ht; exact hc
          · cases h
        | ub op => rw [hrun] at h; cases h
        | fail op => rw [hrun] at h; cases h
      · rename_i hs1
        split at h
        · rename_i fn hfn
          obtain ⟨hmem, hp⟩ := find?_some_mem hfn
          simp only [beq_iff_eq] at hp
          have hsu : s ≠ sym "pg_unsupported" := by
            rw [← hp]; exact sym_ne (hL.notUnsupported fn hmem)
          have hrn : X s = none := by rw [← hp]; exact hL.notExt fn hmem
          split at h
          · rename_i hg
            cases hrun : runFuncCFG T (knotT T X R Pg (interpretSym M) fns k) k fn a m with
            | ok v =>
              obtain ⟨m', rs⟩ := v
              rw [hrun] at h
              simp only at h
              split at h
              · rename_i hc
                cases h
                have hI := hlink fn hmem a m k (m', rs) hg.2.1 (runFuncCFG_le ih k fn a m _ hrun)
                rw [← hp]
                refine hmask _ a m m' rs hI fun t ht => ?_
                have hn : ¬ (s = sym "pg_alloc" ∨ s = sym "pg_apply_1") := fun h => h.elim hs0 hs1
                rw [hp] at ht
                simp only [tyOfT, hsu, hrn, tyOf2, hn, ite_false, hfn, Option.map_some,
                  Option.some.injEq] at ht
                subst ht; exact hc
              · cases h
            | ub op => rw [hrun] at h; cases h
            | fail op => rw [hrun] at h; cases h
          · cases h
        · unfold extCall at h
          split at h
          · rename_i t ht
            have hsu : s ≠ sym "pg_unsupported" := by
              rintro rfl; rw [hL.extUnsupported] at ht; cases ht
            cases hI : interpretSym M s a m with
            | ok v =>
              obtain ⟨m', rs⟩ := v
              rw [hI] at h
              simp only at h
              split at h
              · rename_i hc
                cases h
                refine hmask _ a m m' rs hI fun t' ht' => ?_
                simp only [tyOfT, hsu, ht, ite_false, Option.some.injEq] at ht'
                subst ht'; exact hc
              · cases h
            | ub op => rw [hI] at h; cases h
            | fail op => rw [hI] at h; cases h
          · cases h

/-- **The main theorem over a table of primitives.** `pure_veir_correct2CE` with the table in place
    of `specPrims` and of the hypothesis `RtModels`: the assumption on external code is the contract
    of each entry, at VeIR's interpretation of the module. -/
theorem pure_veir_correctT {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {X : ByteArray → Option MTy} {tbl : List Entry} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    {m₀ : MemoryState}
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hrar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hrclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (harAll : ∀ g ar, Pg.arity? g = some ar → ar < 2 ^ 16)
    (hL : KnotLinkedT X tbl R Pg fns)
    (hm : ∀ e ∈ tbl, e.contract R (interpretSym M))
    (hsh : ∀ fn ∈ fns, FuncShapedC M T (tyOfT X fns) fn)
    (happ : RtHandlers.ApplyLinkCP M T)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT Pg main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl Pg n main = .ok v) :
    (∀ k, OkOrFail (knotT T X R Pg (interpretSym M) fns k (sym (mangle (nameStr main))) #[] m₀)
      (Post R rt v m₀)) ∧
    (∀ k r, knotT T X R Pg (interpretSym M) fns k (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧ Post R rt v m₀ r) := by
  obtain ⟨pa, hT⟩ := hptr
  have hcd : callDecl Pg (n + 1) main [] = .ok v := by
    obtain ⟨hd, ⟨b, hb⟩, hps, -⟩ := hsig
    have hp : d.params.size = 0 := by
      have := mapM_rtyOf_length _ _ hps; simp at this; exact this.symm
    exact callDecl_of_evalDecl hd hb hp h
  have hrl : RvListT R m₀ [] [] [] := ⟨rfl, rfl, fun j h1 => absurd h1 (Nat.not_lt_zero _)⟩
  have hspec : ∀ k, OkOrFail
      (knotT T X R Pg (interpretSym M) fns k (sym (mangle (nameStr main))) #[] m₀) (Post R rt v m₀) :=
    fun k => (knotT_correct hT hint hrar hrclo harAll hL hm (n + 1)).1 k main d [] rt hsig m₀ [] [] v
      hheap hrl hcd
  have hle := knotT_le_mask (R := R) (Pg := Pg) hT halloc happ hL
    (fun fn h => funcLinkMask_of_shaped (hsh fn h))
  refine ⟨hspec, fun k r hr => ⟨mask_oracleLe M T _ _ _ _ _ (hle k _ _ _ _ hr), ?_⟩⟩
  rcases hspec k with ⟨op, hf⟩ | ⟨a, ha, hq⟩
  · rw [hr] at hf; cases hf
  · rw [hr] at ha; cases ha; exact hq

/-! ## Today's builtins as a table -/

/-- The entry of a builtin of `specPrims`; the contract is the whole of `RtModels` (a slice per
    builtin is not done). -/
def natEntryOf (g : Name) (ps : List RTy) (rt : RTy) (fn : MFunc) : Entry where
  name := g
  ps := ps
  rt := rt
  sem := primRes g
  impl := fn
  exts := rtExterns
  contract := fun R E => RtModels R.nat E

/-- The table of `specPrims`: the signatures of `builtinSig`, the emitted functions `primLit`. -/
def natTable : List Entry :=
  specPrims.filterMap fun g =>
    match builtinSig g, primLit g with
    | some (ps, rt), some fn => some (natEntryOf g ps rt fn)
    | _, _ => none

theorem mem_natTable {e : Entry} (h : e ∈ natTable) :
    ∃ g ps rt fn, g ∈ specPrims ∧ builtinSig g = some (ps, rt) ∧ primLit g = some fn ∧
      e = natEntryOf g ps rt fn := by
  simp only [natTable, List.mem_filterMap] at h
  obtain ⟨g, hg, h⟩ := h
  split at h
  · rename_i ps rt fn h1 h2
    cases h
    exact ⟨g, ps, rt, fn, hg, h1, h2, rfl⟩
  · cases h

/-- **Every present builtin is an entry that meets its obligations** (`primSpecs`); `USize` builtins
    under their platform condition. -/
theorem natTable_ok (hp : PlatformSpec specPrims) (R : RtCtx) [NoKinds R] : ∀ e ∈ natTable, EntryOK R e := by
  intro e he
  obtain ⟨g, ps, rt, fn, hg, hb, hl, rfl⟩ := mem_natTable he
  obtain ⟨ps', rt', hb', hn, hr, hs⟩ := primSpecs hp g fn hg hl
  rw [hb] at hb'; cases hb'
  exact ⟨hn, hr, fun E E' h hc => hc.of_okOrFail h,
    fun T hTi call hu _ hc => hs R T hTi call hu hc⟩

/-- Every builtin of `specPrims` has an emitted function. -/
theorem primLit_isSome : ∀ g ∈ specPrims, (primLit g).isSome = true := by decide +kernel

/-- **No loss for the present builtins**: the conditions of today's main theorem give those of the
    table `natTable`, at today's external symbols `rtTy`. -/
theorem knotLinkedT_nat {R : RtCtx} {Pg : IProg} {fns : List MFunc} (hL : KnotLinked2P R Pg fns)
    (hN : RtNamesOK R Pg) (hC : RtCloOK R Pg) (hd : ∀ g ∈ specPrims, Pg.decl? g = none) :
    KnotLinkedT rtTy natTable R Pg fns := by
  have hsig : ∀ g ps rt, g ∈ specPrims → builtinSig g = some (ps, rt) → PrimSig Pg g ps rt :=
    fun g ps rt hg hb => ⟨hd g hg, hg, hb⟩
  exact {
    find := fun g d fn h _ hf => hL.find g d fn h hf
    clo := hL.clo
    notAlloc := hL.notAlloc
    cloNot := hL.cloNot
    notUnsupported := hL.notUnsupported
    notExt := fun fn h => rtTy_sym (hL.notRt fn h)
    declExt := fun g d h => rtTy_sym (hN.decl g d h)
    cloExt := hC
    extAlloc := rtTy_sym (by simp [rtNames, rtExterns])
    extApply := rtTy_sym (by simp [rtNames, rtExterns])
    extUnsupported := rtTy_sym (by simp [rtNames, rtExterns])
    sig := fun e he d ps rt hs => by
      obtain ⟨g, ps', rt', fn, hg, -, -, rfl⟩ := mem_natTable he
      have h1 : Pg.decl? g = some d := hs.1
      rw [hd g hg] at h1; cases h1
    prim := fun g ps rt hp => by
      obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.mp (primLit_isSome g hp.2.1)
      refine ⟨natEntryOf g ps rt fn, ?_, rfl, rfl, rfl⟩
      simp only [natTable, List.mem_filterMap]
      exact ⟨g, hp.2.1, by rw [hp.2.2, hfn]⟩
    calls := fun e he n vs w h => by
      obtain ⟨g, ps', rt', fn, hg, hb, -, rfl⟩ := mem_natTable he
      exact callDecl_prim (hd g hg) (hL.prim g _ _ (hsig g _ _ hg hb)).1 h
    entryNot := fun e he => by
      obtain ⟨g, ps', rt', fn, hg, hb, -, rfl⟩ := mem_natTable he
      have h := hL.prim g _ _ (hsig g _ _ hg hb)
      exact ⟨h.2.1, h.2.2.1, rtTy_sym (hN.prim g _ _ (hsig g _ _ hg hb))⟩
    syms := fun e he s hs => by
      obtain ⟨g, ps', rt', fn, hg, hb, -, rfl⟩ := mem_natTable he
      have hs' : s ∈ rtNames := hs
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs'
      simp only [rtTy, Option.isSome_map, List.find?_isSome]
      exact ⟨x, hx, by simp⟩
    stable := fun e he E E' h hc => by
      obtain ⟨g, ps', rt', fn, hg, hb, -, rfl⟩ := mem_natTable he
      exact RtModels.of_okOrFail hc h
    impl := fun e he fn hf => by
      obtain ⟨g, ps', rt', fn', hg, hb, -, rfl⟩ := mem_natTable he
      have h := (hL.prim g _ _ (hsig g _ _ hg hb)).2.2.2 fn hf
      exact ⟨h.1, fun T hTi call hu _ hc => h.2 T hTi call hu hc⟩ }

theorem tyOfT_rtTy (fns : List MFunc) : tyOfT rtTy fns = tyOf2P fns := rfl

/-- **Today's main theorem is the instance `natTable`**: `pure_veir_correct2CE` from
    `pure_veir_correctT` (with the names of the builtins not declared, which `namesP2` checks). -/
theorem correct2CE_of_table {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {R : RtCtx} [NoKinds R] {Pg : IProg} {fns : List MFunc} {m₀ : MemoryState}
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hrar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hrclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (harAll : ∀ g ar, Pg.arity? g = some ar → ar < 2 ^ 16)
    (hL : KnotLinked2P R Pg fns) (hN : RtNamesOK R Pg) (hC : RtCloOK R Pg)
    (hd : ∀ g ∈ specPrims, Pg.decl? g = none)
    (hm : RtModels R.nat (interpretSym M))
    (hsh : ∀ fn ∈ fns, FuncShapedC M T (tyOf2P fns) fn)
    (happ : RtHandlers.ApplyLinkCP M T)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT Pg main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl Pg n main = .ok v) :
    (∀ k, OkOrFail (knotCall2CE T R Pg (interpretSym M) fns k (sym (mangle (nameStr main))) #[] m₀)
      (Post R rt v m₀)) ∧
    (∀ k r, knotCall2CE T R Pg (interpretSym M) fns k (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧ Post R rt v m₀ r) := by
  have H := pure_veir_correctT (X := rtTy) (tbl := natTable) hptr hint hrar hrclo harAll
    (knotLinkedT_nat hL hN hC hd)
    (fun e he => by obtain ⟨g, ps', rt', fn, -, -, -, rfl⟩ := mem_natTable he; exact hm)
    hsh happ halloc hheap hsig h
  simp only [knotT_rtTy] at H
  exact H

end PureVeir.Proof.Prim
