module

public import PureVeir.Proof.PrimTable
public import PureVeir.Proof.SrcCheckProg

/-!
# The knot and the main theorem with builtins

The model is the whole-program `knotCallC` (and, with the guard reduced, `knotCallS`), run on the emitted
declarations *and* the emitted builtins: `fnsP ds ns ps = declFns … ++ primFns ps`, where
`primFns ps` are the emitted functions of the builtins `ps` (`primLit`). A call of a builtin
with a specification is typed by `CodeOK.letFapT` at `PrimSig`; its specification at the model
(`knotCallC_prim`) comes from `PrimFnSpec` of the emitted function (`RuntimeSpec`), because the
model fails at `pg_unsupported` (no function of the knot has that name).

The λpure program of a list of declarations with builtins is `IProg.ofDeclsP ds`: the
declarations of `ds`, and the builtins of `specPrims` with their meaning in `impurePrims`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## Programs with builtins -/

/-- The builtins of `specPrims`, with their meaning in the λpure semantics (`impurePrims`). -/
def primsP (f : Name) : Option (Nat × (List IVal → Option IVal)) :=
  if specPrims.contains f then impurePrims false f else none

/-- The program of a list of declarations, with the builtins of `specPrims`. -/
def IProg.ofDeclsP (ds : List (Decl .impure)) : IProg :=
  { decl? := fun n => ds.find? (fun d => d.name == n), prim? := primsP }

theorem IProg.ofDeclsP_decl {ds : List (Decl .impure)} {g : Name} {d : Decl .impure}
    (h : (IProg.ofDeclsP ds).decl? g = some d) : d ∈ ds ∧ d.name = g :=
  IProg.ofDecls_decl (ds := ds) h

/-- λpure's call of a builtin is the builtin's meaning. -/
theorem callDecl_prim {Pg : IProg} {g : Name} {n : Nat} {vs : List IVal} {w : IVal}
    (hd : Pg.decl? g = none) (hp : Pg.prim? g = impurePrims false g)
    (h : callDecl Pg n g vs = .ok w) : primRes g vs = some w := by
  cases n with
  | zero => simp [callDecl] at h
  | succ n =>
    simp only [callDecl, hd, hp] at h
    unfold primRes
    split at h
    · rename_i ar f hf
      rw [hf]
      split at h
      · rename_i hl
        simp only [beq_iff_eq] at hl
        simp only [hl, ite_true]
        cases hg : f vs with
        | none => rw [hg] at h; simp [PureVeir.Res.ofOption] at h
        | some u => rw [hg] at h; simp [PureVeir.Res.ofOption] at h; rw [h]
      · cases h
    · cases h

/-! ## The functions of the knot -/

/-- The emitted functions of the builtins `ps`. -/
def primFns (ps : List Name) : List MFunc := ps.filterMap primLit

/-- The functions of the knot: the compiled declarations, then the emitted builtins. -/
def fnsP (Pg : IProg) (ds : List (Decl .impure)) (ns ps : List Name) : List MFunc :=
  declFns Pg ds ns ++ primFns ps

/-- The functions are the compiled declarations of the fragment and emitted builtins: as
    `KnotLinked`, and for every builtin with a specification, the function its symbol finds meets
    the specification (`PrimFnSpec`); no function is `pg_unsupported`. -/
structure KnotLinkedP (R : RtCtx) (Pg : IProg) (fns : List MFunc) : Prop where
  find : ∀ g d fn, Pg.decl? g = some d →
    fns.find? (fun fn => sym fn.name == sym (mangle (nameStr g))) = some fn →
    d.name = g ∧ DeclOK R Pg d ∧ ∃ ms ms', Compiler.compileDecl Pg ms d false R.bitTag = .ok (fn, ms')
  notAlloc : ∀ g d, Pg.decl? g = some d → mangle (nameStr g) ≠ "pg_alloc"
  notApply : ∀ fn ∈ fns, fn.name ≠ "pg_apply_1"
  notUnsupported : ∀ fn ∈ fns, fn.name ≠ "pg_unsupported"
  /-- No function has the symbol of a runtime entry point. -/
  notRt : ∀ fn ∈ fns, fn.name ∉ rtNames
  prim : ∀ g ps rt, PrimSig Pg g ps rt → Pg.prim? g = impurePrims false g ∧
    mangle (nameStr g) ≠ "pg_alloc" ∧
    ∀ fn, fns.find? (fun fn => sym fn.name == sym (mangle (nameStr g))) = some fn →
      fn.ret = rt.mty ∧ ∀ T, PrimFnSpec R T g ps rt fn

theorem knotCallC_unsupported {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    (hnu : ∀ fn ∈ fns, fn.name ≠ "pg_unsupported") (k : Nat) (a : Array RuntimeValue)
    (m : MemoryState) : ∃ op, knotCallC T R Pg fns k (sym "pg_unsupported") a m = .fail op := by
  have hne : sym "pg_unsupported" ≠ sym "pg_alloc" := fun h => by
    have := sym_inj h; simp at this
  cases k with
  | zero => exact ⟨none, by simp [knotCallC, hne]⟩
  | succ k =>
    simp only [knotCallC, hne, ite_false]
    split
    · rename_i fn hfn
      obtain ⟨hmem, hp⟩ := find?_some_mem hfn
      simp only [beq_iff_eq] at hp
      exact absurd (sym_inj hp) (hnu fn hmem)
    · exact ⟨none, rfl⟩

/-- The model `knotCallC` fails at the runtime entry points (it has no function of their
    symbols). -/
theorem knotCallC_rt {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    (hnr : ∀ fn ∈ fns, fn.name ∉ rtNames) (k : Nat) :
    ∀ s ∈ rtNames, ∀ a m, ∃ op, knotCallC T R Pg fns k (sym s) a m = .fail op := by
  intro s hs a m
  have hne : sym s ≠ sym "pg_alloc" := fun h => by
    have := sym_inj h; subst this; simp [rtNames, rtExterns] at hs
  cases k with
  | zero => exact ⟨none, by simp [knotCallC, hne]⟩
  | succ k =>
    simp only [knotCallC, hne, ite_false]
    split
    · rename_i fn hfn
      obtain ⟨hmem, hp⟩ := find?_some_mem hfn
      simp only [beq_iff_eq] at hp
      exact absurd (by rw [sym_inj hp]; exact hs) (hnr fn hmem)
    · exact ⟨none, rfl⟩

/-- The specification of a builtin at the model: the emitted function's run meets the builtin's
    meaning, and its result conforms to the declared type. -/
theorem knotCallC_prim {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hL : KnotLinkedP R Pg fns) {g : Name} {ps : List RTy} {rt : RTy} (hp : PrimSig Pg g ps rt)
    (j k : Nat) : CallSpecT R Pg (knotCallC T R Pg fns k) g ps rt j := by
  intro m vs args w hinv hrl hcd
  obtain ⟨hpp, hna, hfn⟩ := hL.prim g ps rt hp
  have hres := callDecl_prim hp.1 hpp hcd
  have hne : sym (mangle (nameStr g)) ≠ sym "pg_alloc" := fun h => hna (sym_inj h)
  cases k with
  | zero => exact .inl ⟨none, by simp [knotCallC, hne]⟩
  | succ k =>
    simp only [knotCallC, hne, ite_false]
    split
    · rename_i fn hf
      obtain ⟨hret, hspec⟩ := hfn fn hf
      split
      · have hP : ∀ r : MemoryState × Array RuntimeValue,
            (Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt w rv) →
            RsConform T fn.ret r.2 := by
          rintro ⟨m', rs⟩ ⟨-, -, rv, hrs, hrv⟩ x hx
          simp only at hrs; subst hrs
          simp at hx; subst hx
          rw [hret]; exact rv_conforms hT hTi hrv
        refine OkOrFail.check ?_ hP
        exact hspec T hTi _ (knotCallC_unsupported hL.notUnsupported k)
          (RtModels.ofFailRt _ (knotCallC_rt hL.notRt k)) k m vs args w hinv hrl hres
      · exact .inl ⟨none, rfl⟩
    · exact .inl ⟨none, rfl⟩

/-- The knot for `knotCallC` with builtins. -/
theorem knotCP {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16)
    (hL : KnotLinkedP R Pg fns) :
    ∀ n k g d ps rt, SigT Pg g d ps rt → CallSpecT R Pg (knotCallC T R Pg fns k) g ps rt n := by
  obtain ⟨sg, hT8⟩ := hTi 8
  obtain ⟨sg16, hT16⟩ := hTi 16
  obtain ⟨sg32, hT32⟩ := hTi 32
  obtain ⟨sg64, hT64⟩ := hTi 64
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k g d ps rt hsig m vs args w hinv hrl hcd
    obtain ⟨hd, ⟨b0, hb0⟩, hps, hrt⟩ := hsig
    have hne : sym (mangle (nameStr g)) ≠ sym "pg_alloc" := fun h => hL.notAlloc g d hd (sym_inj h)
    cases k with
    | zero => exact .inl ⟨none, by simp [knotCallC, hne]⟩
    | succ k =>
      simp only [knotCallC, hne, ite_false]
      split
      · rename_i fn hfn
        obtain ⟨hname, ⟨body, tys, rt', hbody, htys, hrt', Γ, Δ, hΓp, hcode⟩, ms, ms', hc⟩ :=
          hL.find g d fn hd hfn
        split
        · rename_i hg
          obtain ⟨hgl, -, hsrcok⟩ := hg
          have htp : tys = ps := by rw [hps] at htys; cases htys; rfl
          have hrr : rt' = rt := by rw [hrt] at hrt'; cases hrt'; rfl
          subst htp hrr
          have hret : fn.ret = rt'.mty := compileDecl_ret hrt' hc
          have hP : ∀ r : MemoryState × Array RuntimeValue,
              (Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt' w rv) →
              RsConform T fn.ret r.2 := by
            rintro ⟨m', rs⟩ ⟨-, -, rv, hrs, hrv⟩ x hx
            simp only at hrs; subst hrs
            simp at hx; subst hx
            rw [hret]; exact rv_conforms hT hTi hrv
          refine OkOrFail.check ?_ hP
          have hsok : ∀ n', callDecl Pg n' g vs = .ok w →
              SrcOK R Pg d.name n' (bindParams [] (declParams d) vs) body := fun n' h => by
            rw [hname]
            exact hsrcok g d body tys rt' n' vs w ⟨hd, ⟨b0, hb0⟩, hps, hrt⟩ rfl hbody
              (by simpa using hrl) h
          have hpm : PapMem R Pg m := papMem_of_globalsOK hgl
          have hlen : vs.length = d.params.size := by
            obtain ⟨j', hj', hl, -⟩ := callDecl_inv' hd hbody hcd; exact hl
          have hargs : args.length = d.params.size := by rw [← hrl.1]; exact hlen
          have hcall := knotCallC_alloc T R Pg fns k
          have hap : ∀ j, j < n → ApplySpec R Pg (knotCallC T R Pg fns k) j :=
            fun j _ m' f us v w' c x _ _ _ _ _ _ => .inl (knotCallC_apply hL.notApply k _ _)
          have hcsT : ∀ g' d' ps' rt'', FSig Pg g' d' ps' rt'' → ∀ j, j < n →
              CallSpecT R Pg (knotCallC T R Pg fns k) g' ps' rt'' j :=
            fun g' d' ps' rt'' hs j hj => hs.elim (fun hs => ih j hj k g' d' ps' rt'' hs)
              (fun hp => knotCallC_prim hT hTi hL hp j k)
          have hcs : ∀ g' d', ObjSig Pg g' d' → ∀ j, j < n →
              CallSpec R Pg (knotCallC T R Pg fns k) g' j :=
            fun g' d' hs j hj => callSpec_of_T hs (ih j hj k g' d' _ _ (SigT.of_obj hs))
          rcases hcode with ⟨hself, hC⟩ | ⟨hself, hC⟩
          · have hd' : Pg.decl? d.name = some d := by rw [hname]; exact hd
            have hsrc : callDecl Pg n d.name vs = .ok w := by rw [hname]; exact hcd
            exact compileDecl_loop_correctT hT hcall hT8 hT64 hT16 hT32 hbody hC hΓp hself hd' htys
              hrt' hc hlen hargs (fun j h1 h2 h3 => hrl.2.2 j h1 h2 h3) hinv hsrc (hsok _ hcd)
              hcs hcsT hap hRar hRclo har16 hpm k
          · obtain ⟨n', hn', -, hsrc⟩ := callDecl_inv' hd hbody hcd
            have hsok' := SrcOK.anti _ _ _ n' (hsok _ hcd) (by omega)
            exact compileDecl_cfg_correctT hT hcall hT8 hT64 hT16 hT32 hbody hC hΓp hself htys
              hrt' hc hlen hargs (fun j h1 h2 h3 => hrl.2.2 j h1 h2 h3) hinv hsrc hsok'
              (fun g' d' hs j hj => hcs g' d' hs j (by omega))
              (fun g' d' ps' rt'' hs j hj => hcsT g' d' ps' rt'' hs j (by omega))
              (fun j hj => hap j (by omega)) hRar hRclo har16 hpm k
        · exact .inl ⟨none, rfl⟩
      · exact .inl ⟨none, rfl⟩

/-! ## The checks of a program with builtins -/

/-- The runtime context of a program with builtins (arities from `IProg.ofDeclsP`), with the
    representation `N` of runtime numbers. -/
def rtOfP (ds : List (Decl .impure)) (widths : List ((Name × Nat) × Nat))
    (N : NatRep := NatRep.none) : RtCtx :=
  { width := fun n key => (widths.lookup (n, key)).getD 0
    cloSym := fun f => sym (mangle (nameStr f) ++ "._clo")
    arity := fun g => ((IProg.ofDeclsP ds).arity? g).getD 0
    nat := N }

instance (ds : List (Decl .impure)) (widths : List ((Name × Nat) × Nat)) (N : NatRep) :
    NoKinds (rtOfP ds widths N) := ⟨rfl, rfl⟩

theorem rtOfP_rar (ds : List (Decl .impure)) (widths : List ((Name × Nat) × Nat)) {N : NatRep} :
    ∀ g ar, (IProg.ofDeclsP ds).arity? g = some ar → (rtOfP ds widths N).arity g = ar := by
  intro g ar h; simp [rtOfP, h]

theorem rtOfP_ar16 {ds : List (Decl .impure)} {widths : List ((Name × Nat) × Nat)} {N : NatRep}
    (h : arB ds = true) :
    ∀ f d, ObjSig (IProg.ofDeclsP ds) f d → (rtOfP ds widths N).arity f < 2 ^ 16 := by
  intro f d hs
  obtain ⟨hd, -⟩ := hs
  obtain ⟨hmem, rfl⟩ := IProg.ofDeclsP_decl hd
  simp only [arB, List.all_eq_true, decide_eq_true_eq] at h
  simp only [rtOfP, IProg.arity?, hd, Option.getD_some]
  exact h d hmem

/-- The names of a program with builtins: `namesB`; no declaration is `pg_unsupported`; the
    symbols of the builtins of `specPrims` are distinct, differ from the symbols of the
    declarations and from `pg_alloc`, `pg_apply_1` and `pg_unsupported`; no symbol of a
    declaration or builtin is a runtime entry point (`rtNames`, the Lean-runtime development). -/
def namesP (ds : List (Decl .impure)) : Bool :=
  namesB ds && ds.all (fun d => decide (mangle (nameStr d.name) ≠ "pg_unsupported")) &&
    decide ((specPrims.map fun g => mangle (nameStr g)).Nodup) &&
    specPrims.all (fun g => decide (mangle (nameStr g) ≠ "pg_alloc") &&
      decide (mangle (nameStr g) ≠ "pg_apply_1") && decide (mangle (nameStr g) ≠ "pg_unsupported") &&
      ds.all fun d => decide (mangle (nameStr d.name) ≠ mangle (nameStr g))) &&
    ds.all (fun d => decide (mangle (nameStr d.name) ∉ rtNames)) &&
    specPrims.all (fun g => decide (mangle (nameStr g) ∉ rtNames))

theorem primLitU_mem {g : Name} {fn : MFunc} (h : primLitU g = some fn) : g ∈ specPrims := by
  unfold primLitU at h
  split at h <;> first | (cases h; done) | simp [specPrims]

theorem primLit_mem {g : Name} {fn : MFunc} (h : primLit g = some fn) : g ∈ specPrims := by
  unfold primLit at h
  split at h
  all_goals try (simp [specPrims]; done)
  split at h
  · rename_i he
    obtain ⟨hm, rfl⟩ := natCall?_spec he
    exact natCalls_specPrims hm
  · exact primLitU_mem h

theorem mem_primFns {ps : List Name} {fn : MFunc} (h : fn ∈ primFns ps) :
    ∃ g ∈ ps, primLit g = some fn := by
  simp only [primFns, List.mem_filterMap] at h
  exact h

theorem find?_append_some {α : Type} {p : α → Bool} {l₁ l₂ : List α} {a : α}
    (h : (l₁ ++ l₂).find? p = some a) : l₁.find? p = some a ∨ (l₁.find? p = none ∧ l₂.find? p = some a) := by
  rw [List.find?_append] at h
  cases h1 : l₁.find? p with
  | none => rw [h1] at h; exact .inr ⟨rfl, by simpa using h⟩
  | some b => rw [h1] at h; simp at h; exact .inl (by rw [h])

/-! ## The relation's context enters the fragment only through the widths

`CodeOK R` depends on `R` only through `R.width` (the scalar fields of `InitChain`); so does
`InFragment`. A declaration of the fragment for the context of the checks is one for any context
with the same widths, such as the context with the representation of runtime numbers (the Lean-runtime development). -/

theorem InitChain.congrW {R R' : RtCtx} (hw : R.width = R'.width) {Γ : Ctx} {x : FVarId}
    {i : CtorInfo} {keys : List Nat} {c k : Code .impure} (h : InitChain R Γ x i keys c k) :
    InitChain R' Γ x i keys c k := by
  have hs : ∀ i k, scalarWidth R i k = scalarWidth R' i k := fun i k => by
    simp only [scalarWidth, hw]
  induction h with
  | nil keys k => exact .nil keys k
  | sset keys n off y ty kk rest k h h1 h2 h3 h4 h5 h6 h7 _ ih =>
    exact .sset keys n off y ty kk rest k h h1 h2 h3 h4 (by rw [← hs]; exact h5) h6
      (fun k' hk' hne => by rw [← hs]; exact h7 k' hk' hne) ih
  | uset keys j y rest k h h1 h2 h3 h4 _ ih =>
    exact .uset keys j y rest k h h1 h2 h3 (fun k' hk' hne => by rw [← hs]; exact h4 k' hk' hne) ih

theorem CodeOK.congrW {R R' : RtCtx} (hw : R.width = R'.width) {Pg : IProg}
    {sl : Option (Name × List RTy)} {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx}
    {c : Code .impure} (h : CodeOK R Pg sl Δ rt Γ c) : CodeOK R' Pg sl Δ rt Γ c := by
  induction h with
  | ret x hx => exact .ret x hx
  | «let» d k h1 h2 h3 h4 _ ih => exact .let d k h1 h2 h3 h4 ih
  | inc _ _ _ _ _ _ hon => exact Bool.noConfusion hon
  | dec _ _ _ _ _ _ _ hon => exact Bool.noConfusion hon
  | cases cs h1 h2 h3 _ ih => exact .cases cs h1 h2 h3 ih
  | jp d k ps h1 h2 h3 _ _ ih1 ih2 => exact .jp d k ps h1 h2 h3 ih1 ih2
  | jmp j args h1 => exact .jmp j args h1
  | unreach e => exact .unreach e
  | casesU cs w h1 h2 h3 _ ih => exact .casesU cs w h1 h2 h3 ih
  | init d c k i args h1 h2 h3 h4 h5 h6 h7 h8 h9 _ ih =>
    exact .init d c k i args h1 h2 h3 h4 h5 h6 h7 h8 (h9.congrW hw) ih
  | letUproj d k i x h1 h2 h3 _ ih => exact .letUproj d k i x h1 h2 h3 ih
  | letSproj d k n off x w h1 h2 h3 h4 _ ih => exact .letSproj d k n off x w h1 h2 h3 h4 ih
  | letLit d k l kk w h1 h2 h3 h4 _ ih => exact .letLit d k l kk w h1 h2 h3 h4 ih
  | letFapT d k f args dd ps rt' h1 h2 h3 h4 h5 h6 h7 _ ih =>
    exact .letFapT d k f args dd ps rt' h1 h2 h3 h4 h5 h6 h7 ih
  | letSelf d s ps args h1 h2 h3 h4 => exact .letSelf d s ps args h1 h2 h3 h4

theorem DeclOK.congrW {R R' : RtCtx} (hw : R.width = R'.width) {Pg : IProg} {d : Decl .impure}
    (h : DeclOK R Pg d) : DeclOK R' Pg d := by
  obtain ⟨body, tys, rt, h1, h2, h3, Γ, Δ, h4, h5⟩ := h
  exact ⟨body, tys, rt, h1, h2, h3, Γ, Δ, h4,
    h5.imp (fun ⟨a, b⟩ => ⟨a, b.congrW hw⟩) (fun ⟨a, b⟩ => ⟨a, b.congrW hw⟩)⟩

/-- The knot's functions for a program with builtins, from the checks. -/
theorem knotLinkedP_ds {ds : List (Decl .impure)} {ns ps : List Name} {R R' : RtCtx} [NoKinds R]
    (hrt : PlatformSpec ps) (hw : R'.width = R.width)
    (hfrag : InFragment R' (IProg.ofDeclsP ds) ds = true) (hnames : namesP ds = true) :
    KnotLinkedP R (IProg.ofDeclsP ds) (fnsP (IProg.ofDeclsP ds) ds ns ps) := by
  simp only [namesP, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hnames
  obtain ⟨⟨⟨⟨⟨hnB, hnu⟩, hnd⟩, hsp⟩, hrd⟩, hrp⟩ := hnames
  have hnB' := hnB
  simp only [namesB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hnB'
  -- a function of `primFns` found by the symbol of `g` is the emitted function of `g`
  have hprimfind : ∀ (g : Name) (fn : MFunc), g ∈ specPrims →
      (primFns ps).find? (fun fn => sym fn.name == sym (mangle (nameStr g))) = some fn →
      g ∈ ps ∧ primLit g = some fn := by
    intro g fn hg hf
    obtain ⟨hmem, hp⟩ := find?_some_mem hf
    simp only [beq_iff_eq] at hp
    obtain ⟨g', hgp, hg'⟩ := mem_primFns hmem
    have hn := (primLit_name hg').symm.trans (sym_inj hp)
    have := nodup_map_inj hnd (primLit_mem hg') hg hn
    subst this; exact ⟨hgp, hg'⟩
  -- no function of `primFns` has the symbol of a declaration
  have hprimnot : ∀ (d : Decl .impure), d ∈ ds →
      (primFns ps).find? (fun fn => sym fn.name == sym (mangle (nameStr d.name))) = none := by
    intro d hd
    rw [List.find?_eq_none]
    intro fn hfn hp
    simp only [beq_iff_eq] at hp
    obtain ⟨g', -, hg'⟩ := mem_primFns hfn
    have hn := (primLit_name hg').symm.trans (sym_inj hp)
    exact (hsp g' (primLit_mem hg')).2 d hd hn.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g d fn hd hfn
    obtain ⟨hmem, rfl⟩ := IProg.ofDeclsP_decl hd
    rcases find?_append_some hfn with h1 | ⟨-, h2⟩
    · obtain ⟨hfm, hp⟩ := find?_some_mem h1
      obtain ⟨d', hd', ms', hc⟩ := mem_declFns hfm
      simp only [beq_iff_eq] at hp
      have hn : mangle (nameStr d'.name) = mangle (nameStr d.name) := by
        rw [← compileDecl_name hc]; exact sym_inj hp
      have hdd : d' = d := nodup_map_inj hnB'.1 hd' hmem hn
      subst hdd
      exact ⟨rfl, (InFragment.sound hfrag d' hmem).congrW hw, {}, ms',
        by rw [NoKinds.bit (R := R)]; exact hc⟩
    · rw [hprimnot d hmem] at h2; cases h2
  · intro g d hd
    obtain ⟨hmem, rfl⟩ := IProg.ofDeclsP_decl hd
    exact (hnB'.2 d hmem).1
  · intro fn hfn
    rcases List.mem_append.mp hfn with h | h
    · obtain ⟨d', hd', ms', hc⟩ := mem_declFns h
      rw [compileDecl_name hc]; exact (hnB'.2 d' hd').2
    · obtain ⟨g', -, hg'⟩ := mem_primFns h
      rw [primLit_name hg']; exact (hsp g' (primLit_mem hg')).1.1.2
  · intro fn hfn
    rcases List.mem_append.mp hfn with h | h
    · obtain ⟨d', hd', ms', hc⟩ := mem_declFns h
      rw [compileDecl_name hc]; exact hnu d' hd'
    · obtain ⟨g', -, hg'⟩ := mem_primFns h
      rw [primLit_name hg']; exact (hsp g' (primLit_mem hg')).1.2
  · intro fn hfn
    rcases List.mem_append.mp hfn with h | h
    · obtain ⟨d', hd', ms', hc⟩ := mem_declFns h
      rw [compileDecl_name hc]; exact hrd d' hd'
    · obtain ⟨g', -, hg'⟩ := mem_primFns h
      rw [primLit_name hg']; exact hrp g' (primLit_mem hg')
  · intro g pps rt hp
    obtain ⟨hd, hg, hb⟩ := hp
    refine ⟨by simp [IProg.ofDeclsP, primsP, hg],
      (hsp g hg).1.1.1, fun fn hfn => ?_⟩
    rcases find?_append_some hfn with h1 | ⟨-, h2⟩
    · obtain ⟨hfm, hp⟩ := find?_some_mem h1
      obtain ⟨d', hd', ms', hc⟩ := mem_declFns hfm
      simp only [beq_iff_eq] at hp
      rw [compileDecl_name hc] at hp
      exact absurd (sym_inj hp) ((hsp g hg).2 d' hd')
    · have hl := hprimfind g fn hg h2
      obtain ⟨ps', rt', hb', -, hret, hspec⟩ := primSpecs hrt g fn hl.1 hl.2
      rw [hb] at hb'; cases hb'
      exact ⟨hret, fun T => hspec R T⟩

/-! ## `SrcOK` with builtins

The whole-program `callDeep_all` is for programs without builtins. A builtin of `specPrims` returns a value
of `ofMono?` (a number), which is deep, so the argument goes through with builtins. -/

open SrcCheck in
theorem ofMono_deep {Pg : IProg} {v : Val} {w : IVal} (h : ofMono? v = some w) : DeepOK Pg w := by
  unfold ofMono? at h
  split at h
  · cases h; simp [DeepOK]
  · cases h; simp [DeepOK]
  · cases h; simp [DeepOK]
  · split at h
    · cases h; simp [DeepOK]
    · split at h
      · cases h; simp [DeepOK]
      · cases h
  · split at h
    · cases h; simp [intI, DeepOK]
    · split at h
      · cases h; simp [intI, DeepOK]
      · cases h
  · cases h

open SrcCheck in
/-- Calls return deep values on deep arguments, in a program whose builtins return deep
    values. -/
theorem callDeep_allP {Pg : IProg} (hP : ProgOK Pg)
    (hprim : ∀ g ar f vs w, Pg.prim? g = some (ar, f) → f vs = some w → DeepOK Pg w) :
    ∀ n, CallDeepOK Pg n
  | 0 => fun g vs w h _ => by simp [callDecl] at h
  | n + 1 => fun g vs w h hvs => by
    simp only [callDecl] at h
    split at h
    · rename_i d hd
      split at h
      · rename_i body hbody
        split at h
        · exact evalCode_deepOK n (fun m hm => callDeep_allP hP hprim m) [] _ body w
            (envJ_nil_bindParams hvs) (hP g d body hd hbody) h
        · cases h
      · cases h
    · split at h
      · rename_i ar f hf
        split at h
        · cases hw : f vs with
          | none => rw [hw] at h; simp [PureVeir.Res.ofOption] at h
          | some u =>
            rw [hw] at h; simp [PureVeir.Res.ofOption] at h; subst h
            exact hprim g ar f vs u hf hw
        · cases h
      · cases h
termination_by n => n

open SrcCheck in
theorem primsP_deep (ds : List (Decl .impure)) :
    ∀ g ar f vs w, (IProg.ofDeclsP ds).prim? g = some (ar, f) → f vs = some w →
      DeepOK (IProg.ofDeclsP ds) w := by
  intro g ar f vs w hp hw
  simp only [IProg.ofDeclsP, primsP] at hp
  split at hp
  · rename_i hg
    obtain ⟨b, hb, -, hres⟩ := specPrims_res (by simpa using hg)
    rw [hb] at hp
    cases hp
    rcases hres vs w hw with ⟨v, hv⟩ | ⟨n, rfl⟩
    · exact ofMono_deep hv
    · simp [DeepOK]
  · cases hp

open SrcCheck in
theorem progOK_of_srcProgBP {ds : List (Decl .impure)} (h : srcProgB ds = true) :
    ProgOK (IProg.ofDeclsP ds) := by
  intro g d body hd hb
  obtain ⟨hmem, -⟩ := IProg.ofDeclsP_decl hd
  have := List.all_eq_true.mp h d hmem
  simp only [hb] at this
  exact this

open SrcCheck in
theorem arOK_rtOfP (ds : List (Decl .impure)) (widths : List ((Name × Nat) × Nat)) {N : NatRep} :
    ArOK (rtOfP ds widths N) (IProg.ofDeclsP ds) := by
  intro g ar h
  show ((IProg.ofDeclsP ds).arity? g).getD 0 = ar
  rw [h]; rfl

open SrcCheck in
/-- The semantic conjunct of `CallGuard` holds for programs with builtins that pass the check. -/
theorem guard_srcOKP {ds : List (Decl .impure)} {widths : List ((Name × Nat) × Nat)} {N : NatRep}
    (hsrc : srcProgB ds = true) (s : ByteArray) (args : Array RuntimeValue) (m : MemoryState) :
    ∀ (g : Name) (d : Decl .impure) (body : Code .impure) (ps : List RTy) (rt : RTy) (n : Nat)
      (vs : List IVal) (w : IVal), SigT (IProg.ofDeclsP ds) g d ps rt → sym (mangle (nameStr g)) = s →
      d.value = .code body → RvListT (rtOfP ds widths N) m ps vs args.toList →
      callDecl (IProg.ofDeclsP ds) n g vs = .ok w →
      SrcOK (rtOfP ds widths N) (IProg.ofDeclsP ds) g n (bindParams [] (declParams d) vs) body := by
  intro g d body ps rt n vs w hsig _ hb hrl _
  have hP := progOK_of_srcProgBP hsrc
  exact srcOK_of_check hP (callDeep_allP hP (primsP_deep ds)) n [] _ body
    (envJ_nil_bindParams (rvListT_deepOK (arOK_rtOfP ds widths (N := N)) hrl)) (hP g d body hsig.1 hb)

theorem callGuard_iffP {T : MTy → TypeAttr} {ds : List (Decl .impure)}
    {widths : List ((Name × Nat) × Nat)} {N : NatRep} (hsrc : srcProgB ds = true) (fn : MFunc) (s : ByteArray)
    (a : Array RuntimeValue) (m : MemoryState) :
    CallGuard T (rtOfP ds widths N) (IProg.ofDeclsP ds) fn s a m ↔ GlobalsOK m ∧ ArgsFitM T fn a :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, guard_srcOKP hsrc s a m⟩⟩

theorem knotCallC_eq_SP {T : MTy → TypeAttr} {ds : List (Decl .impure)}
    {widths : List ((Name × Nat) × Nat)} {N : NatRep} (hsrc : srcProgB ds = true) (fns : List MFunc) :
    ∀ k, knotCallC T (rtOfP ds widths N) (IProg.ofDeclsP ds) fns k = knotCallS T fns k
  | 0 => by funext s a m; simp [knotCallC, knotCallS]
  | k + 1 => by
    funext s a m
    have ih := knotCallC_eq_SP (T := T) (widths := widths) (N := N) hsrc fns k
    simp only [knotCallC, knotCallS, ih]
    by_cases hs : s = sym "pg_alloc"
    · simp [hs]
    · simp only [hs, ite_false]
      cases hf : fns.find? (fun fn => sym fn.name == s) with
      | none => rfl
      | some fn =>
        have hg := callGuard_iffP (T := T) (widths := widths) (N := N) hsrc fn s a m
        by_cases hc : GlobalsOK m ∧ ArgsFitM T fn a
        · simp only [hc, hg.mpr hc, and_self, ite_true] <;> rfl
        · have hc' : ¬ CallGuard T (rtOfP ds widths N) (IProg.ofDeclsP ds) fn s a m :=
            fun h => hc (hg.mp h)
          simp only [hc, hc', ite_false]

end PureVeir.Proof
