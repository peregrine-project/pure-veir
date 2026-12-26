module

public import PureVeir.Proof.KnotPrimMask
public import PureVeir.Proof.ApplyAgree

/-!
# The main theorem with closures and builtins

The whole-program model with closures, `knotCall2C` (and `knotCall2S` once the guard is reduced), run on the
emitted declarations, their companions and the emitted builtins (`fns2P`). The knot (`knot2CP`)
is the whole-program `knot2C` with the builtin case of `knotCallC_prim`; the companion case no longer needs
that the program has no builtins: a companion found by the symbol of `f` is the companion of a
declaration of `f` (`KnotLinked2P.clo`), and a builtin has no companion.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The functions of the knot with closures are the compiled declarations, the companions of
    declarations with object signatures, and emitted builtins with their specifications. -/
structure KnotLinked2P (R : RtCtx) (Pg : IProg) (fns : List MFunc) : Prop where
  find : ∀ g d fn, Pg.decl? g = some d →
    fns.find? (fun fn => sym fn.name == sym (mangle (nameStr g))) = some fn →
    d.name = g ∧ DeclOK R Pg d ∧ ∃ ms ms', Compiler.compileDecl Pg ms d false R.bitTag = .ok (fn, ms')
  clo : ∀ f fn, ((∃ d, Pg.decl? f = some d) ∨ (Pg.prim? f).isSome) →
    fns.find? (fun fn => sym fn.name == R.cloSym f) = some fn → ∃ d, Pg.decl? f = some d ∧ ObjSig Pg f d ∧ ∃ ms ms', Compiler.compileClo Pg ms f = .ok (fn, ms')
  notAlloc : ∀ g d, Pg.decl? g = some d → mangle (nameStr g) ≠ "pg_alloc" ∧
    mangle (nameStr g) ≠ "pg_apply_1"
  cloNot : ∀ f, ((∃ d, Pg.decl? f = some d) ∨ (Pg.prim? f).isSome) →
    R.cloSym f ≠ sym "pg_alloc" ∧ R.cloSym f ≠ sym "pg_apply_1"
  notUnsupported : ∀ fn ∈ fns, fn.name ≠ "pg_unsupported"
  /-- No function has the symbol of a runtime entry point. -/
  notRt : ∀ fn ∈ fns, fn.name ∉ rtNames
  prim : ∀ g ps rt, PrimSig Pg g ps rt → Pg.prim? g = impurePrims false g ∧
    mangle (nameStr g) ≠ "pg_alloc" ∧ mangle (nameStr g) ≠ "pg_apply_1" ∧
    ∀ fn, fns.find? (fun fn => sym fn.name == sym (mangle (nameStr g))) = some fn →
      fn.ret = rt.mty ∧ ∀ T, PrimFnSpec R T g ps rt fn

theorem callDecl_decl_or_prim {Pg : IProg} {n : Nat} {f : Name} {vs : List IVal} {w : IVal}
    (h : callDecl Pg n f vs = .ok w) : (∃ d, Pg.decl? f = some d) ∨ (Pg.prim? f).isSome := by
  match n, h with
  | 0, h => simp [callDecl] at h
  | n + 1, h =>
    cases hd : Pg.decl? f with
    | some d => exact .inl ⟨d, rfl⟩
    | none =>
      right
      cases hp : Pg.prim? f with
      | some p => rfl
      | none => simp [callDecl, hd, hp] at h

theorem knotCall2C_unsupported {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    (hnu : ∀ fn ∈ fns, fn.name ≠ "pg_unsupported") (k : Nat) (a : Array RuntimeValue)
    (m : MemoryState) : ∃ op, knotCall2C T R Pg fns k (sym "pg_unsupported") a m = .fail op := by
  have hne : sym "pg_unsupported" ≠ sym "pg_alloc" := sym_ne (by decide)
  have hne2 : sym "pg_unsupported" ≠ sym "pg_apply_1" := sym_ne (by decide)
  cases k with
  | zero => exact ⟨none, by simp [knotCall2C, hne]⟩
  | succ k =>
    simp only [knotCall2C, hne, hne2, ite_false]
    split
    · rename_i fn hfn
      obtain ⟨hmem, hp⟩ := find?_some_mem hfn
      simp only [beq_iff_eq] at hp
      exact absurd (sym_inj hp) (hnu fn hmem)
    · exact ⟨none, rfl⟩

/-- The model `knotCall2C` fails at the runtime entry points. -/
theorem knotCall2C_rt {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    (hnr : ∀ fn ∈ fns, fn.name ∉ rtNames) (k : Nat) :
    ∀ s ∈ rtNames, ∀ a m, ∃ op, knotCall2C T R Pg fns k (sym s) a m = .fail op := by
  intro s hs a m
  have hne : sym s ≠ sym "pg_alloc" := fun h => by
    have := sym_inj h; subst this; simp [rtNames, rtExterns] at hs
  have hne2 : sym s ≠ sym "pg_apply_1" := fun h => by
    have := sym_inj h; subst this; simp [rtNames, rtExterns] at hs
  cases k with
  | zero => exact ⟨none, by simp [knotCall2C, hne]⟩
  | succ k =>
    simp only [knotCall2C, hne, hne2, ite_false]
    split
    · rename_i fn hfn
      obtain ⟨hmem, hp⟩ := find?_some_mem hfn
      simp only [beq_iff_eq] at hp
      exact absurd (by rw [sym_inj hp]; exact hs) (hnr fn hmem)
    · exact ⟨none, rfl⟩

/-- The specification of a builtin at the model with closures. -/
theorem knotCall2C_prim {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hL : KnotLinked2P R Pg fns) {g : Name} {ps : List RTy} {rt : RTy} (hp : PrimSig Pg g ps rt)
    (j k : Nat) : CallSpecT R Pg (knotCall2C T R Pg fns k) g ps rt j := by
  intro m vs args w hinv hrl hcd
  obtain ⟨hpp, hna, hna2, hfn⟩ := hL.prim g ps rt hp
  have hres := callDecl_prim hp.1 hpp hcd
  have hne : sym (mangle (nameStr g)) ≠ sym "pg_alloc" := sym_ne hna
  have hne2 : sym (mangle (nameStr g)) ≠ sym "pg_apply_1" := sym_ne hna2
  cases k with
  | zero => exact .inl ⟨none, by simp [knotCall2C, hne]⟩
  | succ k =>
    simp only [knotCall2C, hne, hne2, ite_false]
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
        exact hspec T hTi _ (knotCall2C_unsupported hL.notUnsupported k)
          (RtModels.ofFailRt _ (knotCall2C_rt hL.notRt k)) k m vs args w hinv hrl hres
      · exact .inl ⟨none, rfl⟩
    · exact .inl ⟨none, rfl⟩

/-- The knot with closures, checked results and builtins. -/
theorem knot2CP {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (harAll : ∀ g ar, Pg.arity? g = some ar → ar < 2 ^ 16)
    (hL : KnotLinked2P R Pg fns) :
    ∀ n, (∀ k g d ps rt, SigT Pg g d ps rt → CallSpecT R Pg (knotCall2C T R Pg fns k) g ps rt n) ∧
      (∀ k f, CloSpecT R Pg (knotCall2C T R Pg fns k) f n) := by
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
    have hap : ∀ k j, j < n → ApplySpec R Pg (knotCall2C T R Pg fns k) j := by
      intro k j hj m f us v w c x hinv hc hx hlt hP hsrc
      have hne : sym "pg_apply_1" ≠ sym "pg_alloc" := fun h => by
        have := sym_inj h; simp at this
      cases k with
      | zero => exact .inl ⟨none, by simp [knotCall2C, hne]⟩
      | succ k =>
        simp only [knotCall2C, hne, ite_false, ite_true]
        have har : R.arity f < 2 ^ 16 := harAll f _ hP
        refine OkOrFail.check ((pg_apply_1_total hT16 hT hinv hc hx hlt har hP ((ih j hj).2 k f) hsrc).mono
          fun r ⟨he, hi, q, hq, hr⟩ => ⟨he, hi, .addr (.val q), hq, hr⟩) ?_
        rintro ⟨m', rs⟩ ⟨-, -, rv, hrs, hrv⟩
        simp only at hrs; subst hrs
        obtain ⟨p, rfl⟩ := rv_obj_addr hrv
        exact rsConform_addr hT p
    have hA : ∀ k g d ps rt, SigT Pg g d ps rt → CallSpecT R Pg (knotCall2C T R Pg fns k) g ps rt n := by
      intro k g d ps rt hsig m vs args w hinv hrl hcd
      obtain ⟨hd, ⟨b0, hb0⟩, hps, hrt⟩ := hsig
      have hne : sym (mangle (nameStr g)) ≠ sym "pg_alloc" := fun h =>
        (hL.notAlloc g d hd).1 (sym_inj h)
      have hne2 : sym (mangle (nameStr g)) ≠ sym "pg_apply_1" := fun h =>
        (hL.notAlloc g d hd).2 (sym_inj h)
      cases k with
      | zero => exact .inl ⟨none, by simp [knotCall2C, hne]⟩
      | succ k =>
        simp only [knotCall2C, hne, hne2, ite_false]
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
            have hcall := knotCall2C_alloc T R Pg fns k
            have hcsT : ∀ g' d' ps' rt'', FSig Pg g' d' ps' rt'' → ∀ j, j < n →
                CallSpecT R Pg (knotCall2C T R Pg fns k) g' ps' rt'' j :=
              fun g' d' ps' rt'' hs j hj => hs.elim (fun hs => (ih j hj).1 k g' d' ps' rt'' hs)
                (fun hp => knotCall2C_prim hT hTi hL hp j k)
            have hcs : ∀ g' d', ObjSig Pg g' d' → ∀ j, j < n →
                CallSpec R Pg (knotCall2C T R Pg fns k) g' j :=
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
        · exact .inl ⟨none, rfl⟩
    refine ⟨hA, ?_⟩
    intro k f m₀ arr vs w hinv hl hargs hcd
    have hdp := callDecl_decl_or_prim hcd
    have ⟨hn1, hn2⟩ := hL.cloNot f hdp
    suffices h : OkOrFail (knotCall2C T R Pg fns k (R.cloSym f) #[.addr (.val arr)] m₀)
        fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ p, r.2 = #[.addr (.val p)] ∧
          RObj R r.1 w p.address.toNat by
      refine ⟨h.noUB, fun m₁ rs hr => ?_⟩
      rcases h with ⟨op, hf⟩ | ⟨a, ha, hq⟩
      · rw [hr] at hf; cases hf
      · rw [hr] at ha; cases ha; exact hq
    cases k with
    | zero => exact .inl ⟨none, by simp [knotCall2C, hn1]⟩
    | succ k =>
      simp only [knotCall2C, hn1, hn2, ite_false]
      split
      · rename_i fn hfn
        obtain ⟨d, hd, hsig, ms, ms', hc⟩ := hL.clo f fn hdp hfn
        split
        · have hp : Pg.arity? f = some d.params.size := by simp [IProg.arity?, hd]
          have hlen : vs.length = d.params.size := by rw [hl, hRar f _ hp]
          have hcs : CallSpec R Pg (knotCall2C T R Pg fns k) f n :=
            callSpec_of_T hsig (hA k f d _ _ (SigT.of_obj hsig))
          refine OkOrFail.check (clo_run hT hsig hc hinv hlen hargs hcs hcd k) ?_
          rintro ⟨m', rs⟩ ⟨-, -, p, hrs, -⟩
          simp only at hrs; subst hrs
          rw [compileClo_ret hc]; exact rsConform_addr hT p
        · exact .inl ⟨none, rfl⟩
      · exact .inl ⟨none, rfl⟩

/-! ## The masked link with closures and builtins -/

/-- The result types of the masked oracle with closures and builtins. -/
def tyOf2P (fns : List MFunc) (s : ByteArray) : Option MTy :=
  if s = sym "pg_unsupported" then some .ptr else
  match rtTy s with
  | some t => some t
  | none => tyOf2 fns s

theorem knotCall2C_le_maskP {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {R : RtCtx} {Pg : IProg} {fns : List MFunc} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (happ : ApplyLinkC M T) (hnu : ∀ fn ∈ fns, fn.name ≠ "pg_unsupported")
    (hnr : ∀ fn ∈ fns, fn.name ∉ rtNames)
    (hlink : ∀ fn ∈ fns, FuncLinkMask M T (tyOf2P fns) fn) :
    ∀ k, OracleLe (knotCall2C T R Pg fns k) (maskOracle M T (tyOf2P fns)) := by
  have hau : sym "pg_alloc" ≠ sym "pg_unsupported" := sym_ne (by decide)
  have hpu : sym "pg_apply_1" ≠ sym "pg_unsupported" := sym_ne (by decide)
  have hra : rtTy (sym "pg_alloc") = none := rtTy_none fun n hn h => by
    have := sym_inj h; subst this; simp [rtNames, rtExterns] at hn
  have hrp : rtTy (sym "pg_apply_1") = none := rtTy_none fun n hn h => by
    have := sym_inj h; subst this; simp [rtNames, rtExterns] at hn
  have hmask : ∀ s a m m' rs, interpretSym M s a m = .ok (m', rs) →
      (∀ t, tyOf2P fns s = some t → RsConform T t rs) →
      maskOracle M T (tyOf2P fns) s a m = .ok (m', rs) := by
    intro s a m m' rs hI hc
    unfold maskOracle; rw [hI]; simp only; rw [if_pos hc]
  have halloc : ∀ a m r, pgAlloc a m = .ok r →
      maskOracle M T (tyOf2P fns) (sym "pg_alloc") a m = .ok r := by
    intro a m r h
    obtain ⟨m', rs⟩ := r
    refine hmask _ a m m' rs (by rw [hcall, h]) fun t ht => ?_
    simp only [tyOf2P, hau, hra, tyOf2, true_or, ite_true, ite_false, Option.some.injEq] at ht
    subst ht; exact pgAlloc_conforms hT h
  intro k
  induction k with
  | zero =>
    intro s a m r h
    simp only [knotCall2C] at h
    split at h
    · rename_i hs; subst hs; exact halloc a m r h
    · cases h
  | succ k ih =>
    intro s a m r h
    simp only [knotCall2C] at h
    split at h
    · rename_i hs; subst hs; exact halloc a m r h
    · rename_i hs0
      split at h
      · rename_i hs; subst hs
        cases hrun : applyOneFn (knotCall2C T R Pg fns k) (T (.i 16)) (T .ptr) a m with
        | ok v =>
          obtain ⟨m', rs⟩ := v
          rw [hrun] at h
          simp only at h
          split at h
          · rename_i hc
            cases h
            have h1 := applyOneFn_le (mask_oracleLe M T _) _ _ a m _ (applyOneFn_le ih _ _ a m _ hrun)
            refine hmask _ a m m' rs (happ a m _ h1 hc) fun t ht => ?_
            simp only [tyOf2P, hpu, hrp, tyOf2, or_true, ite_true, ite_false, Option.some.injEq] at ht
            subst ht; exact hc
          · cases h
        | ub op => rw [hrun] at h; cases h
        | fail op => rw [hrun] at h; cases h
      · rename_i hs1
        split at h
        · rename_i fn hfn
          obtain ⟨hmem, hp⟩ := find?_some_mem hfn
          simp only [beq_iff_eq] at hp
          have hsu : s ≠ sym "pg_unsupported" := by rw [← hp]; exact sym_ne (hnu fn hmem)
          have hrn : rtTy s = none := rtTy_none fun n hn h => by
            rw [← hp] at h; exact hnr fn hmem (by rw [sym_inj h]; exact hn)
          split at h
          · rename_i hg
            cases hrun : runFuncCFG T (knotCall2C T R Pg fns k) k fn a m with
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
                simp only [tyOf2P, hsu, hrn, tyOf2, hn, ite_false, hfn, Option.map_some,
                  Option.some.injEq] at ht
                subst ht; exact hc
              · cases h
            | ub op => rw [hrun] at h; cases h
            | fail op => rw [hrun] at h; cases h
          · cases h
        · cases h

/-- **The main theorem with closures and builtins, for the model `knotCall2C`.** -/
theorem pure_veir_correct2CP {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {R : RtCtx} {Pg : IProg} {fns : List MFunc} {m₀ : MemoryState}
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hrar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hrclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (harAll : ∀ g ar, Pg.arity? g = some ar → ar < 2 ^ 16)
    (hL : KnotLinked2P R Pg fns)
    (hsh : ∀ fn ∈ fns, FuncShapedC M T (tyOf2P fns) fn)
    (happ : ApplyLinkC M T)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT Pg main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl Pg n main = .ok v) :
    (∀ k, OkOrFail (knotCall2C T R Pg fns k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv) ∧
    (∀ k r, knotCall2C T R Pg fns k (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv) := by
  obtain ⟨pa, hT⟩ := hptr
  have hcd : callDecl Pg (n + 1) main [] = .ok v := by
    obtain ⟨hd, ⟨b, hb⟩, hps, -⟩ := hsig
    have hp : d.params.size = 0 := by
      have := mapM_rtyOf_length _ _ hps; simp at this; exact this.symm
    exact callDecl_of_evalDecl hd hb hp h
  have hrl : RvListT R m₀ [] [] [] := ⟨rfl, rfl, fun j h1 => absurd h1 (Nat.not_lt_zero _)⟩
  have hspec : ∀ k, OkOrFail (knotCall2C T R Pg fns k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv := fun k =>
    (knot2CP hT hint hrar hrclo harAll hL (n + 1)).1 k main d [] rt hsig m₀ [] [] v hheap hrl hcd
  have hle := knotCall2C_le_maskP (R := R) (Pg := Pg) hT halloc happ hL.notUnsupported hL.notRt
    (fun fn h => funcLinkMask_of_shaped (hsh fn h))
  refine ⟨hspec, fun k r hr => ⟨mask_oracleLe M T _ _ _ _ _ (hle k _ _ _ _ hr), ?_⟩⟩
  rcases hspec k with ⟨op, hf⟩ | ⟨a, ha, hq⟩
  · rw [hr] at hf; cases hf
  · rw [hr] at ha; cases ha; exact hq

/-! ## The checks of a program with closures and builtins -/

/-- The functions of the knot with closures and builtins. -/
def fns2P (Pg : IProg) (ds : List (Decl .impure)) (ns cs ps : List Name) (N : Bool := false) :
    List MFunc :=
  fns2 Pg ds ns cs N ++ primFns ps

/-- The names of a program with closures and builtins: `namesB2`; no declaration or companion is
    `pg_unsupported`; the symbols of the builtins of `specPrims` are distinct, are not
    `pg_alloc`, `pg_apply_1`, `pg_unsupported`, differ from the symbols of the declarations and
    of their companions, and their companion symbols are not `pg_alloc`, `pg_apply_1`, nor the
    symbol of a builtin, a declaration or a companion. -/
def namesP2 (ds : List (Decl .impure)) : Bool :=
  namesB2 ds &&
  ds.all (fun d => decide (mangle (nameStr d.name) ≠ "pg_unsupported") &&
    decide (mangle (nameStr d.name) ++ "._clo" ≠ "pg_unsupported")) &&
  decide ((specPrims.map fun g => mangle (nameStr g)).Nodup) &&
  specPrims.all (fun g => decide (mangle (nameStr g) ≠ "pg_alloc") &&
    decide (mangle (nameStr g) ≠ "pg_apply_1") && decide (mangle (nameStr g) ≠ "pg_unsupported") &&
    decide (mangle (nameStr g) ++ "._clo" ≠ "pg_alloc") &&
    decide (mangle (nameStr g) ++ "._clo" ≠ "pg_apply_1") &&
    specPrims.all (fun g' => decide (mangle (nameStr g') ≠ mangle (nameStr g) ++ "._clo")) &&
    ds.all fun d => decide (mangle (nameStr d.name) ≠ mangle (nameStr g)) &&
      decide (mangle (nameStr d.name) ++ "._clo" ≠ mangle (nameStr g)) &&
      decide (mangle (nameStr d.name) ≠ mangle (nameStr g) ++ "._clo") &&
      decide (mangle (nameStr d.name) ++ "._clo" ≠ mangle (nameStr g) ++ "._clo")) &&
  ds.all (fun d => decide (mangle (nameStr d.name) ∉ rtNames) &&
    decide (mangle (nameStr d.name) ++ "._clo" ∉ rtNames)) &&
  specPrims.all (fun g => decide (mangle (nameStr g) ∉ rtNames) &&
    decide (mangle (nameStr g) ++ "._clo" ∉ rtNames))

theorem rtOfP_arAll {ds : List (Decl .impure)} (h : arB ds = true) : ∀ g ar, (IProg.ofDeclsP ds).arity? g = some ar → ar < 2 ^ 16 := by
  intro g ar hg
  simp only [IProg.arity?] at hg
  split at hg
  · rename_i d hd
    cases hg
    obtain ⟨hmem, -⟩ := IProg.ofDeclsP_decl hd
    simp only [arB, List.all_eq_true, decide_eq_true_eq] at h
    exact h d hmem
  · simp only [IProg.ofDeclsP, primsP] at hg
    split at hg
    · rename_i hg'
      obtain ⟨b, hb, hb2, -⟩ := specPrims_res (by simpa using hg')
      rw [hb] at hg
      have hab : b.1 = ar := by simpa using hg
      omega
    · cases hg

/-- The knot's functions for a program with closures and builtins, from the checks. -/
theorem knotLinked2P_ds {ds : List (Decl .impure)} {ns cs ps : List Name}
    {widths : List ((Name × Nat) × Nat)} {N : NatRep} (hrt : PlatformSpec ps)
    (hfrag : InFragment (rtOfP ds widths) (IProg.ofDeclsP ds) ds = true)
    (hnames : namesP2 ds = true) (hcs : closB ds cs = true) :
    KnotLinked2P (rtOfP ds widths N) (IProg.ofDeclsP ds) (fns2P (IProg.ofDeclsP ds) ds ns cs ps) := by
  simp only [namesP2, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hnames
  obtain ⟨⟨⟨⟨⟨hnB, hnu⟩, hnd⟩, hsp⟩, hrd⟩, hrp⟩ := hnames
  have hnB' := hnB
  simp only [namesB2, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hnB'
  obtain ⟨hnd2, hall⟩ := hnB'
  rw [List.nodup_append] at hnd2
  obtain ⟨hndA, hndB, hdisj⟩ := hnd2
  -- the emitted builtin found by a symbol `mangle (nameStr g)` of a builtin `g` is `g`'s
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
  -- no emitted builtin has a symbol other than that of its builtin
  have hprimname : ∀ (s : String), (∀ g ∈ specPrims, s ≠ mangle (nameStr g)) →
      (primFns ps).find? (fun fn => sym fn.name == sym s) = none := by
    intro s hs
    rw [List.find?_eq_none]
    intro fn hfn hp
    simp only [beq_iff_eq] at hp
    obtain ⟨g', -, hg'⟩ := mem_primFns hfn
    exact hs g' (primLit_mem hg') ((primLit_name hg').symm.trans (sym_inj hp)).symm
  have hrclo : ∀ f, (rtOfP ds widths N).cloSym f = sym (mangle (nameStr f) ++ "._clo") := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- find
    intro g d fn hd hfn
    obtain ⟨hmem, rfl⟩ := IProg.ofDeclsP_decl hd
    rcases find?_append_some hfn with h0 | ⟨-, h2⟩
    · obtain ⟨hfm, hp⟩ := find?_some_mem h0
      simp only [beq_iff_eq] at hp
      have hname := sym_inj hp
      rcases List.mem_append.mp hfm with h1 | h1
      · obtain ⟨d', hd', ms', hc⟩ := mem_declFns h1
        have hn : mangle (nameStr d'.name) = mangle (nameStr d.name) := by
          rw [← compileDecl_name hc]; exact hname
        have hdd : d' = d := nodup_map_inj hndA hd' hmem hn
        subst hdd
        exact ⟨rfl, DeclOK.congrW (R := rtOfP ds widths) (R' := rtOfP ds widths N) rfl (InFragment.sound hfrag d' hmem), {}, ms', hc⟩
      · obtain ⟨d', hd', dd, -, ms', hc⟩ := mem_cloFns hcs h1
        exfalso
        refine hdisj (mangle (nameStr d.name)) (List.mem_map_of_mem hmem)
          (mangle (nameStr d'.name) ++ "._clo") (List.mem_map.mpr ⟨d', hd', rfl⟩) ?_
        rw [← hname, compileClo_name hc]
    · rw [hprimname _ (fun g hg => (hsp g hg).2 d hmem |>.1.1.1)] at h2; cases h2
  · -- clo
    intro f fn hdp hfn
    rw [hrclo] at hfn
    rcases find?_append_some hfn with h0 | ⟨-, h2⟩
    · obtain ⟨hfm, hp⟩ := find?_some_mem h0
      simp only [beq_iff_eq] at hp
      have hname := sym_inj hp
      rcases hdp with ⟨d, hd⟩ | hpr
      · obtain ⟨hmem, rfl⟩ := IProg.ofDeclsP_decl hd
        rcases List.mem_append.mp hfm with h1 | h1
        · obtain ⟨d', hd', ms', hc⟩ := mem_declFns h1
          exfalso
          refine hdisj (mangle (nameStr d'.name)) (List.mem_map_of_mem hd')
            (mangle (nameStr d.name) ++ "._clo") (List.mem_map.mpr ⟨d, hmem, rfl⟩) ?_
          rw [← hname, compileDecl_name hc]
        · obtain ⟨d', hd', dd, hdd, ms', hc⟩ := mem_cloFns hcs h1
          have hn : mangle (nameStr d'.name) ++ "._clo" = mangle (nameStr d.name) ++ "._clo" := by
            rw [← compileClo_name hc]; exact hname
          have he : d' = d :=
            nodup_map_inj (f := fun d => mangle (nameStr d.name) ++ "._clo") hndB hd' hmem hn
          subst he
          have hsig := objSigB_sound hdd
          have : dd = d' := by
            have h2 := hsig.1; rw [hd] at h2; exact (Option.some.inj h2).symm
          subst this
          exact ⟨_, hd, hsig, {}, ms', hc⟩
      · exfalso
        have hg : f ∈ specPrims := by
          simp only [IProg.ofDeclsP, primsP] at hpr
          split at hpr
          · rename_i h; simpa using h
          · cases hpr
        rcases List.mem_append.mp hfm with h1 | h1
        · obtain ⟨d', hd', ms', hc⟩ := mem_declFns h1
          exact (hsp f hg).2 d' hd' |>.1.2 (by rw [← compileDecl_name hc]; exact hname)
        · obtain ⟨d', hd', dd, hdd, ms', hc⟩ := mem_cloFns hcs h1
          exact (hsp f hg).2 d' hd' |>.2 (by rw [← compileClo_name hc]; exact hname)
    · rcases hdp with ⟨d, hd⟩ | hpr
      · obtain ⟨hmem, rfl⟩ := IProg.ofDeclsP_decl hd
        rw [hprimname _ (fun g hg => fun h => (hsp g hg).2 d hmem |>.1.1.2 h)] at h2; cases h2
      · exfalso
        have hg : f ∈ specPrims := by
          simp only [IProg.ofDeclsP, primsP] at hpr
          split at hpr
          · rename_i h; simpa using h
          · cases hpr
        rw [hprimname _ (fun g' hg' h => (hsp f hg).1.2 g' hg' h.symm)] at h2; cases h2
  · -- notAlloc
    intro g d hd
    obtain ⟨hmem, rfl⟩ := IProg.ofDeclsP_decl hd
    exact ⟨(hall d hmem).1.1.1, (hall d hmem).1.1.2⟩
  · -- cloNot
    intro f hdp
    rw [hrclo]
    rcases hdp with ⟨d, hd⟩ | hpr
    · obtain ⟨hmem, rfl⟩ := IProg.ofDeclsP_decl hd
      exact ⟨sym_ne (hall d hmem).1.2, sym_ne (hall d hmem).2⟩
    · have hg : f ∈ specPrims := by
        simp only [IProg.ofDeclsP, primsP] at hpr
        split at hpr
        · rename_i h; simpa using h
        · cases hpr
      exact ⟨sym_ne (hsp f hg).1.1.1.2, sym_ne (hsp f hg).1.1.2⟩
  · -- notUnsupported
    intro fn hfn
    rcases List.mem_append.mp hfn with h | h
    · rcases List.mem_append.mp h with h1 | h1
      · obtain ⟨d', hd', ms', hc⟩ := mem_declFns h1
        rw [compileDecl_name hc]; exact (hnu d' hd').1
      · obtain ⟨d', hd', dd, -, ms', hc⟩ := mem_cloFns hcs h1
        rw [compileClo_name hc]; exact (hnu d' hd').2
    · obtain ⟨g', -, hg'⟩ := mem_primFns h
      rw [primLit_name hg']; exact (hsp g' (primLit_mem hg')).1.1.1.1.2
  · -- notRt
    intro fn hfn
    rcases List.mem_append.mp hfn with h | h
    · rcases List.mem_append.mp h with h1 | h1
      · obtain ⟨d', hd', ms', hc⟩ := mem_declFns h1
        rw [compileDecl_name hc]; exact (hrd d' hd').1
      · obtain ⟨d', hd', dd, -, ms', hc⟩ := mem_cloFns hcs h1
        rw [compileClo_name hc]; exact (hrd d' hd').2
    · obtain ⟨g', -, hg'⟩ := mem_primFns h
      rw [primLit_name hg']; exact (hrp g' (primLit_mem hg')).1
  · -- prim
    intro g pps rt hp
    obtain ⟨hd, hg, hb⟩ := hp
    refine ⟨by simp [IProg.ofDeclsP, primsP, hg], (hsp g hg).1.1.1.1.1.1,
      (hsp g hg).1.1.1.1.1.2, fun fn hfn => ?_⟩
    rcases find?_append_some hfn with h0 | ⟨-, h2⟩
    · obtain ⟨hfm, hp⟩ := find?_some_mem h0
      simp only [beq_iff_eq] at hp
      have hname := sym_inj hp
      exfalso
      rcases List.mem_append.mp hfm with h1 | h1
      · obtain ⟨d', hd', ms', hc⟩ := mem_declFns h1
        exact (hsp g hg).2 d' hd' |>.1.1.1 (by rw [← compileDecl_name hc]; exact hname)
      · obtain ⟨d', hd', dd, -, ms', hc⟩ := mem_cloFns hcs h1
        exact (hsp g hg).2 d' hd' |>.1.1.2 (by rw [← compileClo_name hc]; exact hname)
    · have hl := hprimfind g fn hg h2
      obtain ⟨ps', rt', hb', -, hret, hspec⟩ := primSpecs hrt g fn hl.1 hl.2
      rw [hb] at hb'; cases hb'
      exact ⟨hret, fun T => hspec _ T⟩

theorem knotCall2C_eq_SP {T : MTy → TypeAttr} {ds : List (Decl .impure)}
    {widths : List ((Name × Nat) × Nat)} (hsrc : srcProgB ds = true) (fns : List MFunc) :
    ∀ k, knotCall2C T (rtOfP ds widths) (IProg.ofDeclsP ds) fns k = knotCall2S T fns k
  | 0 => by funext s a m; simp [knotCall2C, knotCall2S]
  | k + 1 => by
    funext s a m
    have ih := knotCall2C_eq_SP (T := T) (widths := widths) hsrc fns k
    simp only [knotCall2C, knotCall2S, ih]
    by_cases hs : s = sym "pg_alloc"
    · simp [hs]
    · by_cases hs2 : s = sym "pg_apply_1"
      · subst hs2; simp only [if_neg hs, ite_true]; rfl
      · simp only [hs, hs2, ite_false]
        cases hf : fns.find? (fun fn => sym fn.name == s) with
        | none => rfl
        | some fn =>
          have hg := callGuard_iffP (T := T) (widths := widths) (N := NatRep.none) hsrc fn s a m
          by_cases hc : GlobalsOK m ∧ ArgsFitM T fn a
          · simp only [hc, hg.mpr hc, and_self, ite_true] <;> rfl
          · have hc' : ¬ CallGuard T (rtOfP ds widths) (IProg.ofDeclsP ds) fn s a m :=
              fun h => hc (hg.mp h)
            simp only [hc, hc', ite_false]

/-- **The main theorem with closures and builtins**, for a program given by its declarations with
    the builtins of `specPrims`, and the model `knotCall2S` run on the emitted declarations, their
    companions and the emitted builtins `ps`. Hypotheses: those of `pure_veir_correct2S` (with
    `namesP2` for `namesB2`, the shapes of the emitted builtins in `shapesB`) and `RuntimeSpec`. -/
theorem pure_veir_correct2SP {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ds : List (Decl .impure)} {ns cs ps : List Name}
    {widths : List ((Name × Nat) × Nat)} {m₀ : MemoryState}
    (hrt : PlatformSpec ps)
    (hfrag : InFragment (rtOfP ds widths) (IProg.ofDeclsP ds) ds = true)
    (hsrc : srcProgB ds = true)
    (hnames : namesP2 ds = true) (hcs : closB ds cs = true) (har : arB ds = true)
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hsh : shapesB M T (tyOf2P (fns2P (IProg.ofDeclsP ds) ds ns cs ps))
      (fns2P (IProg.ofDeclsP ds) ds ns cs ps) = true)
    (hshA : funcShapedA M T tyPtrAll applyFnLit (vmList M applyFnLit) (ptrList M applyFnLit) = true)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT (IProg.ofDeclsP ds) main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl (IProg.ofDeclsP ds) n main = .ok v) :
    (∀ k, OkOrFail (knotCall2S T (fns2P (IProg.ofDeclsP ds) ds ns cs ps) k
        (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths) r.1 rt v rv) ∧
    (∀ k r, knotCall2S T (fns2P (IProg.ofDeclsP ds) ds ns cs ps) k
        (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths) r.1 rt v rv) := by
  have e := knotCall2C_eq_SP (T := T) (widths := widths) hsrc (fns2P (IProg.ofDeclsP ds) ds ns cs ps)
  have := pure_veir_correct2CP (M := M) (m₀ := m₀) hptr hint (rtOfP_rar ds widths)
    (fun _ _ _ => rfl) (rtOfP_arAll har) (knotLinked2P_ds (N := NatRep.none) hrt hfrag hnames hcs) (shapesB_sound hsh)
    (applyLinkC_lit hptr.choose_spec halloc hshA) halloc hheap hsig h
  simp only [e] at this
  exact this

end PureVeir.Proof
