module

public import PureVeir.Proof.KnotRt
public import PureVeir.Proof.KnotApplyN
import Std.Data.String.ToNat

/-!
# The knot with `pg_apply_n`

`knotCallNE` is the Lean-runtime `knotCall2CE` for modules of the protocol `FnCtx.applyN`: at
`@"pg_apply_n"` it runs the model `applyNFnM` and at the wrappers `@"pg_apply_w<j>"` the model
`applyWrapM j`, each with its result checked to be a pointer, as `knotCall2CE` runs `applyOneFn` at
`@"pg_apply_1"`. `knotNE` proves, by strong induction on the fuel, the specification of every
declaration (`CallSpecT`) and of every companion (`CloSpecT`): `ApplyNSpec` (the hypothesis of
`sim_fvarN`) at a fuel follows from `ApplyNCoreSpec` at that fuel (`applyWrap_total`), and
`ApplyNCoreSpec` from `CloSpecT` at that fuel and `ApplyNCoreSpec` one fuel lower
(`pg_apply_n_total`). `KnotLinkedN` is `KnotLinked2P` with the declarations compiled under
`applyN := true` and the symbols of the protocol excluded.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## The names of the protocol -/

theorem wrapName_take (j : Nat) : (applyWrapName j).toList.take 10 = "pg_apply_w".toList := by
  simp only [applyWrapName, String.toList_append]
  rw [show (toString "pg_apply_w") = "pg_apply_w" from rfl]
  exact List.take_left' (by decide)

theorem applyWrapName_inj {i j : Nat} (h : applyWrapName i = applyWrapName j) : i = j := by
  simpa [applyWrapName] using h

theorem ne_wrap_of_take {s : String} (hs : s.toList.take 10 ≠ "pg_apply_w".toList) (j : Nat) :
    s ≠ applyWrapName j := fun h => hs (by rw [h, wrapName_take])

/-- The symbol `s` is that of a wrapper `pg_apply_w<j>` with `j` among the arities `ws` of the
    module's wrappers. -/
def WrapIn (ws : List Nat) (s : ByteArray) (j : Nat) : Prop :=
  0 < j ∧ s = sym (applyWrapName j) ∧ j ∈ ws

theorem not_wrap_sym {ws : List Nat} {s : String} (hs : s.toList.take 10 ≠ "pg_apply_w".toList) :
    ¬ ∃ j, WrapIn ws (sym s) j :=
  fun ⟨j, _, h, _⟩ => ne_wrap_of_take hs j (sym_inj h)

theorem not_wrap_sym' {ws : List Nat} {s : String} (hs : ∀ j, s ≠ applyWrapName j) :
    ¬ ∃ j, WrapIn ws (sym s) j :=
  fun ⟨j, _, h, _⟩ => hs j (sym_inj h)

theorem rt_take {s : String} (hs : s ∈ rtNames) : s.toList.take 10 ≠ "pg_apply_w".toList := by
  have h : rtNames.all (fun s => decide (s.toList.take 10 ≠ "pg_apply_w".toList)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- A name that is none of `pg_alloc`, `pg_apply_n`, `pg_apply_w<j>`. -/
def ApplyNFree (s : String) : Prop := s ≠ "pg_alloc" ∧ s ≠ "pg_apply_n" ∧ ∀ j, s ≠ applyWrapName j

/-- The functions of the knot with `pg_apply_n`: the declarations compiled under `applyN := true`,
    the companions, the emitted builtins; the symbols of declarations, companions and builtins are
    not those of the protocol. -/
structure KnotLinkedN (R : RtCtx) (Pg : IProg) (fns : List MFunc) : Prop where
  find : ∀ g d fn, Pg.decl? g = some d →
    fns.find? (fun fn => sym fn.name == sym (mangle (nameStr g))) = some fn →
    d.name = g ∧ DeclOK R Pg d ∧ ∃ ms ms', Compiler.compileDecl Pg ms d true R.bitTag = .ok (fn, ms')
  clo : ∀ f fn, ((∃ d, Pg.decl? f = some d) ∨ (Pg.prim? f).isSome) →
    fns.find? (fun fn => sym fn.name == R.cloSym f) = some fn → ∃ d, Pg.decl? f = some d ∧ ObjSig Pg f d ∧ ∃ ms ms', Compiler.compileClo Pg ms f = .ok (fn, ms')
  notAlloc : ∀ g d, Pg.decl? g = some d → ApplyNFree (mangle (nameStr g))
  cloNot : ∀ f, ((∃ d, Pg.decl? f = some d) ∨ (Pg.prim? f).isSome) →
    R.cloSym f ≠ sym "pg_alloc" ∧ R.cloSym f ≠ sym "pg_apply_n" ∧
      ¬ ∃ j, 0 < j ∧ R.cloSym f = sym (applyWrapName j)
  notUnsupported : ∀ fn ∈ fns, fn.name ≠ "pg_unsupported"
  notRt : ∀ fn ∈ fns, fn.name ∉ rtNames
  /-- No function of the knot has the name of a wrapper. -/
  notWrap : ∀ fn ∈ fns, ∀ j, fn.name ≠ applyWrapName j
  prim : ∀ g ps rt, PrimSig Pg g ps rt → Pg.prim? g = impurePrims false g ∧
    ApplyNFree (mangle (nameStr g)) ∧
    ∀ fn, fns.find? (fun fn => sym fn.name == sym (mangle (nameStr g))) = some fn →
      fn.ret = rt.mty ∧ ∀ T, PrimFnSpec R T g ps rt fn

open Classical in
/-- `knotCall2CE` for the protocol `applyN`: `applyNFnM` at `@"pg_apply_n"`, `applyWrapM j` at
    `@"pg_apply_w<j>"`. -/
noncomputable def knotCallNE (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (E : CallOracle)
    (fns : List MFunc) (ws : List Nat) : Nat → CallOracle
  | 0 => fun s a m => if s = sym "pg_alloc" then pgAlloc a m else .fail none
  | k + 1 => fun s a m =>
    if s = sym "pg_alloc" then pgAlloc a m
    else if s = sym "pg_apply_n" then
      match applyNFnM (knotCallNE T R Pg E fns ws k) (T (.i 16)) (T .ptr) a m with
      | .ok (m', rs) => if RsConform T .ptr rs then .ok (m', rs) else .fail none
      | x => x
    else if h : ∃ j, WrapIn ws s j then
      match applyWrapM (knotCallNE T R Pg E fns ws k) (Classical.choose h) a m with
      | .ok (m', rs) => if RsConform T .ptr rs then .ok (m', rs) else .fail none
      | x => x
    else match fns.find? (fun fn => sym fn.name == s) with
      | some fn =>
        if CallGuard T R Pg fn s a m then
          match runFuncCFG T (knotCallNE T R Pg E fns ws k) k fn a m with
          | .ok (m', rs) => if RsConform T fn.ret rs then .ok (m', rs) else .fail none
          | x => x
        else .fail none
      | none => rtCall T E s a m

theorem knotCallNE_alloc (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (E : CallOracle)
    (fns : List MFunc) (ws : List Nat) (k : Nat) :
    ∀ a m, knotCallNE T R Pg E fns ws k (sym "pg_alloc") a m = pgAlloc a m := by
  intro a m; cases k <;> simp [knotCallNE]

theorem knotCallNE_unsupported {ws : List Nat} {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {E : CallOracle}
    {fns : List MFunc} (hnu : ∀ fn ∈ fns, fn.name ≠ "pg_unsupported") (k : Nat)
    (a : Array RuntimeValue) (m : MemoryState) :
    ∃ op, knotCallNE T R Pg E fns ws k (sym "pg_unsupported") a m = .fail op := by
  have hne : sym "pg_unsupported" ≠ sym "pg_alloc" := sym_ne (by decide)
  have hnn : sym "pg_unsupported" ≠ sym "pg_apply_n" := sym_ne (by decide)
  have hnw := not_wrap_sym (ws := ws) (s := "pg_unsupported") (by decide)
  cases k with
  | zero => exact ⟨none, by simp [knotCallNE, hne]⟩
  | succ k =>
    simp only [knotCallNE, hne, hnn, ite_false, dif_neg hnw]
    split
    · rename_i fn hfn
      obtain ⟨hmem, hp⟩ := find?_some_mem hfn
      simp only [beq_iff_eq] at hp
      exact absurd (sym_inj hp) (hnu fn hmem)
    · exact ⟨none, rtCall_none (rtTy_sym (by simp [rtNames, rtExterns]))⟩

theorem knotCallNE_models {ws : List Nat} {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {E : CallOracle}
    {fns : List MFunc} {N : NatRep} (hm : RtModels N E) (hnr : ∀ fn ∈ fns, fn.name ∉ rtNames)
    (k : Nat) : RtModels N (knotCallNE T R Pg E fns ws k) := by
  cases k with
  | zero =>
    refine RtModels.ofFailRt N fun s hs a m => ⟨none, ?_⟩
    have hne : sym s ≠ sym "pg_alloc" := fun h => by
      have := sym_inj h; subst this; simp [rtNames, rtExterns] at hs
    simp [knotCallNE, hne]
  | succ k =>
    refine hm.of_okOrFail fun s hs a m Q h => ?_
    have hne : sym s ≠ sym "pg_alloc" := fun h => by
      have := sym_inj h; subst this; simp [rtNames, rtExterns] at hs
    have hnn : sym s ≠ sym "pg_apply_n" := fun h => by
      have := sym_inj h; subst this; simp [rtNames, rtExterns] at hs
    have hnw := not_wrap_sym (ws := ws) (rt_take hs)
    simp only [knotCallNE, hne, hnn, ite_false, dif_neg hnw, notRt_find hnr hs]
    exact rtCall_okOrFail h



/-- The specification of a builtin at the model with closures. -/
theorem knotCallNE_prim {ws : List Nat} {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hL : KnotLinkedN R Pg fns) (hN : RtNamesOK R Pg) {E : CallOracle} (hm : RtModels R.nat E) {g : Name} {ps : List RTy} {rt : RTy} (hp : PrimSig Pg g ps rt)
    (j k : Nat) : CallSpecT R Pg (knotCallNE T R Pg E fns ws k) g ps rt j := by
  intro m vs args w hinv hrl hcd
  obtain ⟨hpp, ⟨hna, hna2, hna3⟩, hfn⟩ := hL.prim g ps rt hp
  have hres := callDecl_prim hp.1 hpp hcd
  have hne : sym (mangle (nameStr g)) ≠ sym "pg_alloc" := sym_ne hna
  have hne2 : sym (mangle (nameStr g)) ≠ sym "pg_apply_n" := sym_ne hna2
  have hnw := not_wrap_sym' (ws := ws) hna3
  cases k with
  | zero => exact .inl ⟨none, by simp [knotCallNE, hne]⟩
  | succ k =>
    simp only [knotCallNE, hne, hne2, ite_false, dif_neg hnw]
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
        exact hspec T hTi _ (knotCallNE_unsupported hL.notUnsupported k)
          (knotCallNE_models hm hL.notRt k) k m vs args w hinv hrl hres
      · exact .inl ⟨none, rfl⟩
    · exact .inl ⟨none, rtCall_none (rtTy_sym (hN.prim g ps rt hp))⟩


/-- **The knot with `pg_apply_n`**: the specifications of the declarations and the companions at
    every fuel, for the protocol `applyN`. -/
theorem knotNE {ws : List Nat} {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (harAll : ∀ g ar, Pg.arity? g = some ar → ar < 2 ^ 16)
    (hL : KnotLinkedN R Pg fns) (hN : RtNamesOK R Pg) (hC : RtCloOK R Pg) {E : CallOracle}
    (hm : RtModels R.nat E) :
    ∀ n, (∀ k g d ps rt, SigT Pg g d ps rt → CallSpecT R Pg (knotCallNE T R Pg E fns ws k) g ps rt n) ∧
      (∀ k f, CloSpecT R Pg (knotCallNE T R Pg E fns ws k) f n) := by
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
    have hcore : ∀ k j, j < n → ApplyNCoreSpec R Pg (knotCallNE T R Pg E fns ws k) j := by
      intro k
      induction k with
      | zero =>
        intro j hj m v vs w c a hinv hc hargs hne hsrc
        exact .inl ⟨none, by simp [knotCallNE, sym_ne (show "pg_apply_n" ≠ "pg_alloc" by decide)]⟩
      | succ k ihk =>
        intro j hj m v vs w c a hinv hc hargs hne hsrc
        simp only [knotCallNE, sym_ne (show "pg_apply_n" ≠ "pg_alloc" by decide), ite_false, ite_true]
        refine OkOrFail.check (pg_apply_n_total hT16 hT hRar harAll (fun g => (ih j hj).2 k g)
          (fun j' hj' => ihk j' (by omega)) hinv hc hargs hne hsrc) ?_
        rintro ⟨m', rs⟩ ⟨-, -, q, hrs, -⟩
        simp only at hrs; subst hrs
        exact rsConform_addr hT q
    have hap : ∀ k j, j < n → ApplySpecM true R Pg (knotCallNE T R Pg E fns ws k) j := by
      intro k j hj m v vs w c xs hinv hc hxs hne _ hsrc
      have hpos : 0 < vs.length := List.length_pos_iff.mpr hne
      have hna : sym (applyWrapName vs.length) ≠ sym "pg_alloc" :=
        sym_ne (Ne.symm (ne_wrap_of_take (by decide) _))
      have hnn : sym (applyWrapName vs.length) ≠ sym "pg_apply_n" :=
        sym_ne (Ne.symm (ne_wrap_of_take (by decide) _))
      cases k with
      | zero => exact .inl ⟨none, by simp [knotCallNE, hna]⟩
      | succ k =>
        by_cases hin : vs.length ∈ ws
        · have hw : ∃ j', WrapIn ws (sym (applyWrapName vs.length)) j' :=
            ⟨vs.length, hpos, rfl, hin⟩
          simp only [knotCallNE, hna, hnn, ite_false, dif_pos hw]
          have hch : Classical.choose hw = vs.length :=
            (applyWrapName_inj (sym_inj (Classical.choose_spec hw).2.1)).symm
          rw [hch]
          refine OkOrFail.check (applyWrap_total (hcore k j hj) hinv hc hxs hne hsrc) ?_
          rintro ⟨m', rs⟩ ⟨-, -, rv, hrs, hrv⟩
          simp only at hrs; subst hrs
          obtain ⟨p, rfl⟩ := rv_obj_addr hrv
          exact rsConform_addr hT p
        · have hw : ¬ ∃ j', WrapIn ws (sym (applyWrapName vs.length)) j' :=
            fun ⟨j', _, hs, hfn⟩ => hin (by rw [applyWrapName_inj (sym_inj hs)]; exact hfn)
          simp only [knotCallNE, hna, hnn, ite_false, dif_neg hw]
          have hf : fns.find? (fun fn => sym fn.name == sym (applyWrapName vs.length)) = none := by
            rw [List.find?_eq_none]
            intro fn hfn hp
            simp only [beq_iff_eq] at hp
            exact hL.notWrap fn hfn _ (sym_inj hp)
          rw [hf]
          exact .inl ⟨none, rtCall_none (rtTy_none fun n hn h => rt_take hn
            (by rw [← sym_inj h, wrapName_take]))⟩
    have hA : ∀ k g d ps rt, SigT Pg g d ps rt → CallSpecT R Pg (knotCallNE T R Pg E fns ws k) g ps rt n := by
      intro k g d ps rt hsig m vs args w hinv hrl hcd
      obtain ⟨hd, ⟨b0, hb0⟩, hps, hrt⟩ := hsig
      have hne : sym (mangle (nameStr g)) ≠ sym "pg_alloc" := sym_ne (hL.notAlloc g d hd).1
      have hne2 : sym (mangle (nameStr g)) ≠ sym "pg_apply_n" := sym_ne (hL.notAlloc g d hd).2.1
      have hnw := not_wrap_sym' (ws := ws) (hL.notAlloc g d hd).2.2
      cases k with
      | zero => exact .inl ⟨none, by simp [knotCallNE, hne]⟩
      | succ k =>
        simp only [knotCallNE, hne, hne2, ite_false, dif_neg hnw]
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
            have hcall := knotCallNE_alloc T R Pg E fns ws k
            have hcsT : ∀ g' d' ps' rt'', FSig Pg g' d' ps' rt'' → ∀ j, j < n →
                CallSpecT R Pg (knotCallNE T R Pg E fns ws k) g' ps' rt'' j :=
              fun g' d' ps' rt'' hs j hj => hs.elim (fun hs => (ih j hj).1 k g' d' ps' rt'' hs)
                (fun hp => knotCallNE_prim hT hTi hL hN hm hp j k)
            have hcs : ∀ g' d', ObjSig Pg g' d' → ∀ j, j < n →
                CallSpec R Pg (knotCallNE T R Pg E fns ws k) g' j :=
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
        · exact .inl ⟨none, rtCall_none (rtTy_sym (hN.decl g d hd))⟩
    refine ⟨hA, ?_⟩
    intro k f m₀ arr vs w hinv hl hargs hcd
    have hdp := callDecl_decl_or_prim hcd
    have ⟨hn1, hn2, hn3⟩ := hL.cloNot f hdp
    suffices h : OkOrFail (knotCallNE T R Pg E fns ws k (R.cloSym f) #[.addr (.val arr)] m₀)
        fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ p, r.2 = #[.addr (.val p)] ∧
          RObj R r.1 w p.address.toNat by
      refine ⟨h.noUB, fun m₁ rs hr => ?_⟩
      rcases h with ⟨op, hf⟩ | ⟨a, ha, hq⟩
      · rw [hr] at hf; cases hf
      · rw [hr] at ha; cases ha; exact hq
    cases k with
    | zero => exact .inl ⟨none, by simp [knotCallNE, hn1]⟩
    | succ k =>
      have hn3' : ¬ ∃ j, WrapIn ws (R.cloSym f) j := fun ⟨j, h0, h1, _⟩ => hn3 ⟨j, h0, h1⟩
      simp only [knotCallNE, hn1, hn2, ite_false, dif_neg hn3']
      split
      · rename_i fn hfn
        obtain ⟨d, hd, hsig, ms, ms', hc⟩ := hL.clo f fn hdp hfn
        split
        · have hp : Pg.arity? f = some d.params.size := by simp [IProg.arity?, hd]
          have hlen : vs.length = d.params.size := by rw [hl, hRar f _ hp]
          have hcs : CallSpec R Pg (knotCallNE T R Pg E fns ws k) f n :=
            callSpec_of_T hsig (hA k f d _ _ (SigT.of_obj hsig))
          refine OkOrFail.check (clo_run hT hsig hc hinv hlen hargs hcs hcd k) ?_
          rintro ⟨m', rs⟩ ⟨-, -, p, hrs, -⟩
          simp only at hrs; subst hrs
          rw [compileClo_ret hc]; exact rsConform_addr hT p
        · exact .inl ⟨none, rfl⟩
      · exact .inl ⟨none, rtCall_none (hC f hdp)⟩



/-! ## The transfer to VeIR -/

/-- The type of the result at a symbol for the mask of the protocol `applyN`: as `tyOf2P`, with
    `pg_apply_n` instead of `pg_apply_1`. -/
def tyOfNP (fns : List MFunc) (ws : List Nat) (s : ByteArray) : Option MTy :=
  if s = sym "pg_unsupported" then some .ptr else
  match rtTy s with
  | some t => some t
  | none =>
    if s = sym "pg_alloc" ∨ s = sym "pg_apply_n" ∨
      ws.any (fun j => decide (0 < j) && s == sym (applyWrapName j)) then some .ptr
    else (fns.find? (fun fn => sym fn.name == s)).map (·.ret)

theorem wrapAny_iff {ws : List Nat} {s : ByteArray} :
    ws.any (fun j => decide (0 < j) && s == sym (applyWrapName j)) = true ↔ ∃ j, WrapIn ws s j := by
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun ⟨j, hj, h0, hs⟩ => ⟨j, h0, hs, hj⟩, fun ⟨j, h0, hs, hj⟩ => ⟨j, hj, h0, hs⟩⟩

/-! ## Monotonicity in the oracle -/

/-- `x` returns what `y` returns. -/
def ILe {α : Type} (x y : Interp α) : Prop := ∀ r, x = .ok r → y = .ok r

theorem ILe.refl {α : Type} (x : Interp α) : ILe x x := fun _ h => h

theorem ILe.bind {α β : Type} {x y : Interp α} {f g : α → Interp β} (hx : ILe x y)
    (hf : ∀ a, ILe (f a) (g a)) : ILe (x >>= f) (y >>= g) := by
  intro r h
  obtain ⟨a, h1, h2⟩ := Interp.bind_eq_ok h
  rw [hx a h1, Interp.bind_ok]
  exact hf a r h2

theorem ILe.ite {α : Type} {c : Prop} [Decidable c] {x y x' y' : Interp α} (h1 : ILe x x')
    (h2 : ILe y y') : ILe (if c then x else y) (if c then x' else y') := by
  split <;> assumption

theorem applyNBody_le {c₁ c₂ : CallOracle} (hle : OracleLe c₁ c₂) (ty16 tyPtr : TypeAttr)
    (c : Pointer) (n : Nat) (a : Pointer) (m : MemoryState) :
    ILe (applyNBody c₁ ty16 tyPtr c n a m) (applyNBody c₂ ty16 tyPtr c n a m) := by
  have hc : ∀ s a m, ILe (c₁ s a m) (c₂ s a m) := fun s a m r h => hle s a m r h
  unfold applyNBody
  dsimp only
  repeat (first
    | exact ILe.refl _
    | exact hc _ _ _
    | refine ILe.ite ?_ ?_
    | refine ILe.bind ?_ fun _ => ?_
    | split)

theorem applyNFnM_le {c₁ c₂ : CallOracle} (hle : OracleLe c₁ c₂) (ty16 tyPtr : TypeAttr) :
    OracleLe (fun _ a m => applyNFnM c₁ ty16 tyPtr a m) (fun _ a m => applyNFnM c₂ ty16 tyPtr a m) := by
  intro _ args m r h
  dsimp only at h ⊢
  unfold applyNFnM at h ⊢
  split at h
  · exact ILe.bind (applyNBody_le hle _ _ _ _ _ _) (fun _ => ILe.refl _) r h
  · exact h

theorem applyWrapM_le {c₁ c₂ : CallOracle} (hle : OracleLe c₁ c₂) (j : Nat) :
    OracleLe (fun _ a m => applyWrapM c₁ j a m) (fun _ a m => applyWrapM c₂ j a m) := by
  intro _ args m r h
  dsimp only at h ⊢
  unfold applyWrapM at h ⊢
  split at h
  · split at h
    · refine ILe.ite (ILe.bind (ILe.refl _) fun v1 => ILe.bind (ILe.refl _) fun v2 =>
        ILe.bind (fun r h => hle _ _ _ r h) fun v3 => ILe.refl _) (ILe.refl _) r h
    · exact h
  · exact h

theorem rtCall_le_maskN {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {fns : List MFunc} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue}
    (h : rtCall T (interpretSym M) s a m = .ok r) :
    maskOracle M T (tyOfNP fns ws) s a m = .ok r := by
  unfold rtCall at h
  split at h
  · rename_i t ht
    have hsu : s ≠ sym "pg_unsupported" := by
      rintro rfl
      rw [rtTy_sym (by simp [rtNames, rtExterns])] at ht; cases ht
    cases hI : interpretSym M s a m with
    | ok v =>
      obtain ⟨m', rs⟩ := v
      rw [hI] at h
      simp only at h
      split at h
      · rename_i hc
        cases h
        unfold maskOracle
        rw [hI]
        simp only
        rw [if_pos]
        intro t' ht'
        simp only [tyOfNP, hsu, ht, ite_false, Option.some.injEq] at ht'
        subst ht'; exact hc
      · cases h
    | ub op => rw [hI] at h; cases h
    | fail op => rw [hI] at h; cases h
  · cases h


/-- **The links of the protocol** (open): a run of the model `applyNFnM`
    (`applyWrapM j`) with VeIR's oracle that returns pointers is VeIR's run of the parsed
    `pg_apply_n` (`pg_apply_w<j>`), as the whole-program `ApplyLinkC` for `pg_apply_1`. -/
structure ApplyNLink {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr)
    (ws : List Nat) : Prop where
  worker : ∀ args m r, applyNFnM (interpretSym M) (T (.i 16)) (T .ptr) args m = .ok r →
    (∀ rv ∈ r.2.toList, rv.Conforms (T .ptr)) → interpretSym M (sym "pg_apply_n") args m = .ok r
  wrap : ∀ j, 0 < j → j ∈ ws →
    ∀ args m r, applyWrapM (interpretSym M) j args m = .ok r →
    (∀ rv ∈ r.2.toList, rv.Conforms (T .ptr)) → interpretSym M (sym (applyWrapName j)) args m = .ok r

/-- A result of `knotCallNE` is a result of the masked oracle. -/
theorem knotCallNE_le_mask {ws : List Nat} {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {R : RtCtx} {Pg : IProg} {fns : List MFunc} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (happ : ApplyNLink M T ws) (hnu : ∀ fn ∈ fns, fn.name ≠ "pg_unsupported")
    (hnr : ∀ fn ∈ fns, fn.name ∉ rtNames)
    (hlink : ∀ fn ∈ fns, FuncLinkMask M T (tyOfNP fns ws) fn) :
    ∀ k, OracleLe (knotCallNE T R Pg (interpretSym M) fns ws k) (maskOracle M T (tyOfNP fns ws)) := by
  have hau : sym "pg_alloc" ≠ sym "pg_unsupported" := sym_ne (by decide)
  have hpu : sym "pg_apply_n" ≠ sym "pg_unsupported" := sym_ne (by decide)
  have hra : rtTy (sym "pg_alloc") = none := rtTy_none fun n hn h => by
    have := sym_inj h; subst this; simp [rtNames, rtExterns] at hn
  have hrp : rtTy (sym "pg_apply_n") = none := rtTy_none fun n hn h => by
    have := sym_inj h; subst this; simp [rtNames, rtExterns] at hn
  have hmask : ∀ s a m m' rs, interpretSym M s a m = .ok (m', rs) →
      (∀ t, tyOfNP fns ws s = some t → RsConform T t rs) →
      maskOracle M T (tyOfNP fns ws) s a m = .ok (m', rs) := by
    intro s a m m' rs hI hc
    unfold maskOracle; rw [hI]; simp only; rw [if_pos hc]
  have halloc : ∀ a m r, pgAlloc a m = .ok r →
      maskOracle M T (tyOfNP fns ws) (sym "pg_alloc") a m = .ok r := by
    intro a m r h
    obtain ⟨m', rs⟩ := r
    refine hmask _ a m m' rs (by rw [hcall, h]) fun t ht => ?_
    simp only [tyOfNP, hau, hra, true_or, ite_true, ite_false, Option.some.injEq] at ht
    subst ht; exact pgAlloc_conforms hT h
  intro k
  induction k with
  | zero =>
    intro s a m r h
    simp only [knotCallNE] at h
    split at h
    · rename_i hs; subst hs; exact halloc a m r h
    · cases h
  | succ k ih =>
    intro s a m r h
    have hle := (mask_oracleLe M T (tyOfNP fns ws))
    simp only [knotCallNE] at h
    split at h
    · rename_i hs; subst hs; exact halloc a m r h
    · rename_i hs0
      split at h
      · rename_i hs; subst hs
        cases hrun : applyNFnM (knotCallNE T R Pg (interpretSym M) fns ws k) (T (.i 16)) (T .ptr) a m with
        | ok v =>
          obtain ⟨m', rs⟩ := v
          rw [hrun] at h
          simp only at h
          split at h
          · rename_i hc
            cases h
            have h1 := applyNFnM_le hle _ _ (sym "pg_apply_n") a m _
              (applyNFnM_le ih _ _ (sym "pg_apply_n") a m _ hrun)
            refine hmask _ a m m' rs (happ.worker a m _ h1 hc) fun t ht => ?_
            simp only [tyOfNP, hpu, hrp, true_or, or_true, ite_true, ite_false, Option.some.injEq] at ht
            subst ht; exact hc
          · cases h
        | ub op => rw [hrun] at h; cases h
        | fail op => rw [hrun] at h; cases h
      · rename_i hs1
        split at h
        · rename_i hw
          have hj := Classical.choose_spec hw
          generalize Classical.choose hw = j at h hj
          obtain ⟨hj0, rfl, hjfn⟩ := hj
          cases hrun : applyWrapM (knotCallNE T R Pg (interpretSym M) fns ws k) j a m with
          | ok v =>
            obtain ⟨m', rs⟩ := v
            rw [hrun] at h
            simp only at h
            split at h
            · rename_i hc
              cases h
              have h1 := applyWrapM_le hle j (sym (applyWrapName j)) a m _
                (applyWrapM_le ih j (sym (applyWrapName j)) a m _ hrun)
              refine hmask _ a m m' rs (happ.wrap j hj0 hjfn a m _ h1 hc) fun t ht => ?_
              have hsu : sym (applyWrapName j) ≠ sym "pg_unsupported" :=
                sym_ne (Ne.symm (ne_wrap_of_take (by decide) j))
              have hrw : rtTy (sym (applyWrapName j)) = none := rtTy_none fun n hn h => by
                exact rt_take hn (by rw [← sym_inj h, wrapName_take])
              have hany := wrapAny_iff.mpr ⟨j, hj0, rfl, hjfn⟩
              simp only [tyOfNP, hsu, hrw, hany, or_true, ite_false, ite_true, Option.some.injEq] at ht
              subst ht; exact hc
            · cases h
          | ub op => rw [hrun] at h; cases h
          | fail op => rw [hrun] at h; cases h
        · rename_i hs2
          split at h
          · rename_i fn hfn
            obtain ⟨hmem, hp⟩ := find?_some_mem hfn
            simp only [beq_iff_eq] at hp
            have hsu : s ≠ sym "pg_unsupported" := by rw [← hp]; exact sym_ne (hnu fn hmem)
            have hrn : rtTy s = none := rtTy_none fun n hn h => by
              rw [← hp] at h; exact hnr fn hmem (by rw [sym_inj h]; exact hn)
            split at h
            · rename_i hg
              cases hrun : runFuncCFG T (knotCallNE T R Pg (interpretSym M) fns ws k) k fn a m with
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
                  have hany : (ws.any fun j => decide (0 < j) && s == sym (applyWrapName j)) = false := by
                    cases h' : ws.any fun j => decide (0 < j) && s == sym (applyWrapName j) with
                    | false => rfl
                    | true => exact absurd (wrapAny_iff.mp h') hs2
                  have hn : ¬ (s = sym "pg_alloc" ∨ s = sym "pg_apply_n" ∨
                      (ws.any fun j => decide (0 < j) && s == sym (applyWrapName j)) = true) := by
                    rw [hany]; simp [hs0, hs1]
                  rw [hp] at ht
                  simp only [tyOfNP, hsu, hrn, hn, ite_false, hfn, Option.map_some,
                    Option.some.injEq] at ht
                  subst ht; exact hc
                · cases h
              | ub op => rw [hrun] at h; cases h
              | fail op => rw [hrun] at h; cases h
            · cases h
          · exact rtCall_le_maskN h


/-- **The main theorem for the protocol `applyN`, for the model `knotCallNE`**: the Lean-runtime
    `pure_veir_correct2CE` with `pg_apply_n` and the wrappers; the links of the protocol
    (`ApplyNLink`) are a hypothesis. -/
theorem pure_veir_correctNE {ws : List Nat} {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {R : RtCtx} {Pg : IProg} {fns : List MFunc} {m₀ : MemoryState}
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hrar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hrclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (harAll : ∀ g ar, Pg.arity? g = some ar → ar < 2 ^ 16)
    (hL : KnotLinkedN R Pg fns) (hN : RtNamesOK R Pg) (hC : RtCloOK R Pg)
    (hm : RtModels R.nat (interpretSym M))
    (hsh : ∀ fn ∈ fns, FuncShapedC M T (tyOfNP fns ws) fn)
    (happ : ApplyNLink M T ws)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT Pg main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl Pg n main = .ok v) :
    (∀ k, OkOrFail (knotCallNE T R Pg (interpretSym M) fns ws k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv) ∧
    (∀ k r, knotCallNE T R Pg (interpretSym M) fns ws k (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv) := by
  obtain ⟨pa, hT⟩ := hptr
  have hcd : callDecl Pg (n + 1) main [] = .ok v := by
    obtain ⟨hd, ⟨b, hb⟩, hps, -⟩ := hsig
    have hp : d.params.size = 0 := by
      have := mapM_rtyOf_length _ _ hps; simp at this; exact this.symm
    exact callDecl_of_evalDecl hd hb hp h
  have hrl : RvListT R m₀ [] [] [] := ⟨rfl, rfl, fun j h1 => absurd h1 (Nat.not_lt_zero _)⟩
  have hspec : ∀ k, OkOrFail (knotCallNE T R Pg (interpretSym M) fns ws k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv := fun k =>
    (knotNE hT hint hrar hrclo harAll hL hN hC hm (n + 1)).1 k main d [] rt hsig m₀ [] [] v hheap hrl hcd
  have hle := knotCallNE_le_mask (R := R) (Pg := Pg) hT halloc happ hL.notUnsupported hL.notRt
    (fun fn h => funcLinkMask_of_shaped (hsh fn h))
  refine ⟨hspec, fun k r hr => ⟨mask_oracleLe M T _ _ _ _ _ (hle k _ _ _ _ hr), ?_⟩⟩
  rcases hspec k with ⟨op, hf⟩ | ⟨a, ha, hq⟩
  · rw [hr] at hf; cases hf
  · rw [hr] at ha; cases ha; exact hq


end PureVeir.Proof
