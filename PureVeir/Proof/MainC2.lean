module

public import PureVeir.Proof.MainC
public import PureVeir.Proof.MainProgClo

/-!
# The main theorem with closures and the masked link

`knotCall2C`: `knotCall2` with the results of the emitted functions and of `pg_apply_1` checked
against their declared result types. `pure_veir_correct2C`: the main theorem with closures, with
the link of each emitted function given by `FuncShapedC` (no hypothesis on VeIR's call
results); the link of `pg_apply_1` (`ApplyLinkC`, `MainB.lean`) remains.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The result types of the masked oracle with closures: `pg_alloc` and `pg_apply_1` return
    pointers, an emitted function its declared type. -/
def tyOf2 (fns : List MFunc) (s : ByteArray) : Option MTy :=
  if s = sym "pg_alloc" ∨ s = sym "pg_apply_1" then some .ptr
  else (fns.find? (fun fn => sym fn.name == s)).map (·.ret)

open Classical in
/-- `knotCall2` with checked results. -/
noncomputable def knotCall2C (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (fns : List MFunc) :
    Nat → CallOracle
  | 0 => fun s a m => if s = sym "pg_alloc" then pgAlloc a m else .fail none
  | k + 1 => fun s a m =>
    if s = sym "pg_alloc" then pgAlloc a m
    else if s = sym "pg_apply_1" then
      match applyOneFn (knotCall2C T R Pg fns k) (T (.i 16)) (T .ptr) a m with
      | .ok (m', rs) => if RsConform T .ptr rs then .ok (m', rs) else .fail none
      | x => x
    else match fns.find? (fun fn => sym fn.name == s) with
      | some fn =>
        if CallGuard T R Pg fn s a m then
          match runFuncCFG T (knotCall2C T R Pg fns k) k fn a m with
          | .ok (m', rs) => if RsConform T fn.ret rs then .ok (m', rs) else .fail none
          | x => x
        else .fail none
      | none => .fail none

theorem knotCall2C_alloc (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (fns : List MFunc)
    (k : Nat) : ∀ a m, knotCall2C T R Pg fns k (sym "pg_alloc") a m = pgAlloc a m := by
  intro a m; cases k <;> simp [knotCall2C]

theorem compileClo_ret {Pg : IProg} {ms ms' : ModState} {f : Name} {fn : MFunc}
    (h : Compiler.compileClo Pg ms f = .ok (fn, ms')) : fn.ret = .ptr := by
  unfold Compiler.compileClo at h
  simp only [runFn, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl

theorem rsConform_addr {T : MTy → TypeAttr} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa) (p : Pointer) :
    RsConform T .ptr #[.addr (.val p)] := by
  intro rv hrv; simp at hrv; subst hrv; exact conforms_addrT hT _

/-- The knot with closures and checked results. -/
theorem knot2C {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (harAll : ∀ g ar, Pg.arity? g = some ar → ar < 2 ^ 16)
    (hL : KnotLinked2 R Pg fns) :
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
                (fun hp => callSpecT_noPrim hp.1 (hL.noPrim g') ps' rt'' j)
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
    obtain ⟨d, hd⟩ := callDecl_decl hL.noPrim hcd
    have ⟨hn1, hn2⟩ := hL.cloNot f d hd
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
        obtain ⟨hsig, ms, ms', hc⟩ := hL.clo f d fn hd hfn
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

theorem mask_oracleLe {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr)
    (ty : ByteArray → Option MTy) : OracleLe (maskOracle M T ty) (interpretSym M) := by
  intro s a m r h
  have := mask_le M T ty s a m
  rw [h] at this
  rcases Interp.rel_iff.mp this with h1 | h1
  · cases h1
  · exact h1.symm

/-- A result of `knotCall2C` is a result of the masked oracle. -/
theorem knotCall2C_le_mask {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {R : RtCtx} {Pg : IProg} {fns : List MFunc} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (happ : ApplyLinkC M T) (hlink : ∀ fn ∈ fns, FuncLinkMask M T (tyOf2 fns) fn) :
    ∀ k, OracleLe (knotCall2C T R Pg fns k) (maskOracle M T (tyOf2 fns)) := by
  have hne : sym "pg_apply_1" ≠ sym "pg_alloc" := fun h => by
    have := sym_inj h; simp at this
  have hmask : ∀ s a m m' rs, interpretSym M s a m = .ok (m', rs) →
      (∀ t, tyOf2 fns s = some t → RsConform T t rs) →
      maskOracle M T (tyOf2 fns) s a m = .ok (m', rs) := by
    intro s a m m' rs hI hc
    unfold maskOracle; rw [hI]; simp only; rw [if_pos hc]
  have halloc : ∀ a m r, pgAlloc a m = .ok r → maskOracle M T (tyOf2 fns) (sym "pg_alloc") a m = .ok r := by
    intro a m r h
    obtain ⟨m', rs⟩ := r
    refine hmask _ a m m' rs (by rw [hcall, h]) fun t ht => ?_
    simp only [tyOf2, true_or, ite_true, Option.some.injEq] at ht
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
            simp only [tyOf2, or_true, ite_true, Option.some.injEq] at ht
            subst ht; exact hc
          · cases h
        | ub op => rw [hrun] at h; cases h
        | fail op => rw [hrun] at h; cases h
      · rename_i hs1
        split at h
        · rename_i fn hfn
          obtain ⟨hmem, hp⟩ := find?_some_mem hfn
          simp only [beq_iff_eq] at hp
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
                simp only [tyOf2, hn, ite_false, hfn, Option.map_some, Option.some.injEq] at ht
                subst ht; exact hc
              · cases h
            | ub op => rw [hrun] at h; cases h
            | fail op => rw [hrun] at h; cases h
          · cases h
        · cases h

/-- The hypotheses of `pure_veir_correct2C`. -/
structure MainHyps2C {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr)
    (R : RtCtx) (Pg : IProg) (fns : List MFunc) (m₀ : MemoryState) : Prop where
  tptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa
  tint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩
  rar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar
  rclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo")
  arAll : ∀ g ar, Pg.arity? g = some ar → ar < 2 ^ 16
  linked : KnotLinked2 R Pg fns
  shaped : ∀ fn ∈ fns, FuncShapedC M T (tyOf2 fns) fn
  apply : ApplyLinkC M T
  alloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m
  heap : HeapInv m₀
  globals : GlobalsOK m₀

/-- **The main theorem with closures and the masked link.** -/
theorem pure_veir_correct2C {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {R : RtCtx} {Pg : IProg} {fns : List MFunc} {m₀ : MemoryState}
    (H : MainHyps2C M T R Pg fns m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT Pg main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl Pg n main = .ok v) :
    (∀ k, OkOrFail (knotCall2C T R Pg fns k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv) ∧
    (∀ k r, knotCall2C T R Pg fns k (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv) := by
  obtain ⟨pa, hT⟩ := H.tptr
  have hcd : callDecl Pg (n + 1) main [] = .ok v := by
    obtain ⟨hd, ⟨b, hb⟩, hps, -⟩ := hsig
    have hp : d.params.size = 0 := by
      have := mapM_rtyOf_length _ _ hps; simp at this; exact this.symm
    exact callDecl_of_evalDecl hd hb hp h
  have hrl : RvListT R m₀ [] [] [] := ⟨rfl, rfl, fun j h1 => absurd h1 (Nat.not_lt_zero _)⟩
  have hspec : ∀ k, OkOrFail (knotCall2C T R Pg fns k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv := fun k =>
    (knot2C hT H.tint H.rar H.rclo H.arAll H.linked (n + 1)).1 k main d [] rt hsig m₀ [] [] v
      H.heap hrl hcd
  have hle := knotCall2C_le_mask (R := R) (Pg := Pg) hT H.alloc H.apply
    (fun fn h => funcLinkMask_of_shaped (H.shaped fn h))
  refine ⟨hspec, fun k r hr => ⟨mask_oracleLe M T _ _ _ _ _ (hle k _ _ _ _ hr), ?_⟩⟩
  rcases hspec k with ⟨op, hf⟩ | ⟨a, ha, hq⟩
  · rw [hr] at hf; cases hf
  · rw [hr] at ha; cases ha; exact hq

/-- **The main theorem with closures and the masked link, for a program given by its
    declarations.** -/
theorem pure_veir_correct2C_ds {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ds : List (Decl .impure)} {ns cs : List Name}
    {widths : List ((Name × Nat) × Nat)} {m₀ : MemoryState}
    (hfrag : InFragment (rtOf ds widths) (IProg.ofDecls ds) ds = true)
    (hnames : namesB2 ds = true) (hcs : closB ds cs = true) (har : arB ds = true)
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hsh : ∀ fn ∈ fns2 (IProg.ofDecls ds) ds ns cs,
      FuncShapedC M T (tyOf2 (fns2 (IProg.ofDecls ds) ds ns cs)) fn)
    (happ : ApplyLinkC M T)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀) (hglob : GlobalsOK m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT (IProg.ofDecls ds) main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl (IProg.ofDecls ds) n main = .ok v) :
    (∀ k, OkOrFail (knotCall2C T (rtOf ds widths) (IProg.ofDecls ds) (fns2 (IProg.ofDecls ds) ds ns cs) k
        (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOf ds widths) r.1 rt v rv) ∧
    (∀ k r, knotCall2C T (rtOf ds widths) (IProg.ofDecls ds) (fns2 (IProg.ofDecls ds) ds ns cs) k
        (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOf ds widths) r.1 rt v rv) :=
  pure_veir_correct2C
    { tptr := hptr, tint := hint, rar := rtOf_rar ds widths, rclo := fun _ _ _ => rfl,
      arAll := rtOf_arAll har, linked := knotLinked2_of_checks hfrag hnames hcs (fun _ => rfl),
      shaped := hsh, apply := happ, alloc := halloc, heap := hheap, globals := hglob } hsig h

end PureVeir.Proof
