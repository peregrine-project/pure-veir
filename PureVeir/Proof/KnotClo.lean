module

public import PureVeir.Proof.Companion
public import PureVeir.Proof.Main

/-!
# The knot with closures

`knotCall` (`Knot.lean`) fails at `@"pg_apply_1"`, so a program that applies a closure has no
terminating model run, and part (ii) of the main theorem says nothing about it. `knotCall2`
runs the run-time model model of `pg_apply_1` (`applyOneFn`) there and the emitted companions `f._clo` (by
`runFuncCFG`, like the declarations). The knot then proves, by strong induction on the fuel, the
specification of every declaration (`CallSpecT`) and of every companion (the run-time model `CloSpecT`):
`ApplySpec` at a fuel follows from `CloSpecT` at that fuel (`pg_apply_1_total`, the run-time model development), and
`CloSpecT` at a fuel from `CallSpec` of the callee at that fuel (`clo_run`).

The transfer to VeIR needs, besides the link of each emitted function, the link of
`pg_apply_1` (`ApplyLink`): VeIR's run of the parsed `pg_apply_1` agrees with `applyOneFn`
(the run-time model `RuntimeLink.apply_one`, left open there). `pg_apply_1` uses a dynamic
`getelementptr` and `memcpy`, which are outside the model of the emitted operations, so this is
not reduced to the shapes of the parsed operations.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

open Classical in
/-- The oracle of the knot with closures. -/
noncomputable def knotCall2 (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (fns : List MFunc) :
    Nat → CallOracle
  | 0 => fun s a m => if s = sym "pg_alloc" then pgAlloc a m else .fail none
  | k + 1 => fun s a m =>
    if s = sym "pg_alloc" then pgAlloc a m
    else if s = sym "pg_apply_1" then applyOneFn (knotCall2 T R Pg fns k) (T (.i 16)) (T .ptr) a m
    else match fns.find? (fun fn => sym fn.name == s) with
      | some fn =>
        if CallGuard T R Pg fn s a m then runFuncCFG T (knotCall2 T R Pg fns k) k fn a m
        else .fail none
      | none => .fail none

theorem knotCall2_alloc (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (fns : List MFunc)
    (k : Nat) : ∀ a m, knotCall2 T R Pg fns k (sym "pg_alloc") a m = pgAlloc a m := by
  intro a m; cases k <;> simp [knotCall2]

/-- The emitted functions are the compiled declarations of the fragment and the companions of
    declarations with object signatures. -/
structure KnotLinked2 (R : RtCtx) (Pg : IProg) (fns : List MFunc) : Prop where
  find : ∀ g d fn, Pg.decl? g = some d →
    fns.find? (fun fn => sym fn.name == sym (mangle (nameStr g))) = some fn →
    d.name = g ∧ DeclOK R Pg d ∧ ∃ ms ms', Compiler.compileDecl Pg ms d false R.bitTag = .ok (fn, ms')
  clo : ∀ f d fn, Pg.decl? f = some d → fns.find? (fun fn => sym fn.name == R.cloSym f) = some fn →
    ObjSig Pg f d ∧ ∃ ms ms', Compiler.compileClo Pg ms f = .ok (fn, ms')
  notAlloc : ∀ g d, Pg.decl? g = some d → mangle (nameStr g) ≠ "pg_alloc" ∧
    mangle (nameStr g) ≠ "pg_apply_1"
  cloNot : ∀ f d, Pg.decl? f = some d → R.cloSym f ≠ sym "pg_alloc" ∧ R.cloSym f ≠ sym "pg_apply_1"
  noPrim : ∀ f, Pg.prim? f = none

theorem OkOrFail.noUB {α : Type} {x : Interp α} {Q : α → Prop} (h : OkOrFail x Q) : NoUB x := by
  rcases h with ⟨op, rfl⟩ | ⟨a, rfl, -⟩ <;> intro op' h <;> cases h

theorem callDecl_decl {Pg : IProg} (hp : ∀ f, Pg.prim? f = none) {n : Nat} {f : Name}
    {vs : List IVal} {w : IVal} (h : callDecl Pg n f vs = .ok w) : ∃ d, Pg.decl? f = some d := by
  match n, h with
  | 0, h => simp [callDecl] at h
  | n + 1, h =>
    cases hd : Pg.decl? f with
    | some d => exact ⟨d, rfl⟩
    | none => simp [callDecl, hd, hp f] at h

/-- The knot with closures: every declaration satisfies `CallSpecT` and every companion
    `CloSpecT`, at every fuel and nesting bound. -/
theorem knot2 {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    {sg64 : IntegerType.Signedness} (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {sg32 : IntegerType.Signedness} (hT32 : (T (.i 32)).val = .integerType ⟨32, sg32⟩)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (harAll : ∀ g ar, Pg.arity? g = some ar → ar < 2 ^ 16)
    (hL : KnotLinked2 R Pg fns) :
    ∀ n, (∀ k g d ps rt, SigT Pg g d ps rt → CallSpecT R Pg (knotCall2 T R Pg fns k) g ps rt n) ∧
      (∀ k f, CloSpecT R Pg (knotCall2 T R Pg fns k) f n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16 := fun f d hs => by
      have hp : Pg.arity? f = some d.params.size := by simp [IProg.arity?, hs.1]
      rw [hRar f _ hp]; exact harAll f _ hp
    -- `ApplySpec` below `n`, from `CloSpecT` below `n`
    have hap : ∀ k j, j < n → ApplySpec R Pg (knotCall2 T R Pg fns k) j := by
      intro k j hj m f us v w c x hinv hc hx hlt hP hsrc
      have hne : sym "pg_apply_1" ≠ sym "pg_alloc" := fun h => by
        have := sym_inj h; simp at this
      cases k with
      | zero => exact .inl ⟨none, by simp [knotCall2, hne]⟩
      | succ k =>
        simp only [knotCall2, hne, ite_false, ite_true]
        have har : R.arity f < 2 ^ 16 := harAll f _ hP
        exact (pg_apply_1_total hT16 hT hinv hc hx hlt har hP ((ih j hj).2 k f) hsrc).mono
          fun r ⟨he, hi, q, hq, hr⟩ => ⟨he, hi, .addr (.val q), hq, hr⟩
    -- part A: `CallSpecT` at `n`
    have hA : ∀ k g d ps rt, SigT Pg g d ps rt → CallSpecT R Pg (knotCall2 T R Pg fns k) g ps rt n := by
      intro k g d ps rt hsig m vs args w hinv hrl hcd
      obtain ⟨hd, ⟨b0, hb0⟩, hps, hrt⟩ := hsig
      have hne : sym (mangle (nameStr g)) ≠ sym "pg_alloc" := fun h =>
        (hL.notAlloc g d hd).1 (sym_inj h)
      have hne2 : sym (mangle (nameStr g)) ≠ sym "pg_apply_1" := fun h =>
        (hL.notAlloc g d hd).2 (sym_inj h)
      cases k with
      | zero => exact .inl ⟨none, by simp [knotCall2, hne]⟩
      | succ k =>
        simp only [knotCall2, hne, hne2, ite_false]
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
            have hsok : ∀ n', callDecl Pg n' g vs = .ok w →
                SrcOK R Pg d.name n' (bindParams [] (declParams d) vs) body := fun n' h => by
              rw [hname]
              exact hsrcok g d body tys rt' n' vs w ⟨hd, ⟨b0, hb0⟩, hps, hrt⟩ rfl hbody
                (by simpa using hrl) h
            have hpm : PapMem R Pg m := papMem_of_globalsOK hgl
            have hlen : vs.length = d.params.size := by
              obtain ⟨j', hj', hl, -⟩ := callDecl_inv' hd hbody hcd; exact hl
            have hargs : args.length = d.params.size := by rw [← hrl.1]; exact hlen
            have hcall := knotCall2_alloc T R Pg fns k
            have hcsT : ∀ g' d' ps' rt'', FSig Pg g' d' ps' rt'' → ∀ j, j < n →
                CallSpecT R Pg (knotCall2 T R Pg fns k) g' ps' rt'' j :=
              fun g' d' ps' rt'' hs j hj => hs.elim (fun hs => (ih j hj).1 k g' d' ps' rt'' hs)
                (fun hp => callSpecT_noPrim hp.1 (hL.noPrim g') ps' rt'' j)
            have hcs : ∀ g' d', ObjSig Pg g' d' → ∀ j, j < n →
                CallSpec R Pg (knotCall2 T R Pg fns k) g' j :=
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
    -- part B: `CloSpecT` at `n`, from `CallSpec` at `n`
    intro k f m₀ arr vs w hinv hl hargs hcd
    obtain ⟨d, hd⟩ := callDecl_decl hL.noPrim hcd
    have ⟨hn1, hn2⟩ := hL.cloNot f d hd
    suffices h : OkOrFail (knotCall2 T R Pg fns k (R.cloSym f) #[.addr (.val arr)] m₀)
        fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ p, r.2 = #[.addr (.val p)] ∧
          RObj R r.1 w p.address.toNat by
      refine ⟨h.noUB, fun m₁ rs hr => ?_⟩
      rcases h with ⟨op, hf⟩ | ⟨a, ha, hq⟩
      · rw [hr] at hf; cases hf
      · rw [hr] at ha; cases ha; exact hq
    cases k with
    | zero => exact .inl ⟨none, by simp [knotCall2, hn1]⟩
    | succ k =>
      simp only [knotCall2, hn1, hn2, ite_false]
      split
      · rename_i fn hfn
        obtain ⟨hsig, ms, ms', hc⟩ := hL.clo f d fn hd hfn
        split
        · have hp : Pg.arity? f = some d.params.size := by simp [IProg.arity?, hd]
          have hlen : vs.length = d.params.size := by rw [hl, hRar f _ hp]
          have hcs : CallSpec R Pg (knotCall2 T R Pg fns k) f n :=
            callSpec_of_T hsig (hA k f d _ _ (SigT.of_obj hsig))
          exact clo_run hT hsig hc hinv hlen hargs hcs hcd k
        · exact .inl ⟨none, rfl⟩
      · exact .inl ⟨none, rfl⟩

end PureVeir.Proof

namespace PureVeir.Proof
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

theorem applyOneBody_le {c₁ c₂ : CallOracle} (hle : OracleLe c₁ c₂) (ty16 tyPtr : TypeAttr)
    (c x : Pointer) (m : MemoryState) (r : MemoryState × RuntimeValue)
    (h : applyOneBody c₁ ty16 tyPtr c x m = .ok r) : applyOneBody c₂ ty16 tyPtr c x m = .ok r := by
  unfold applyOneBody at h ⊢
  obtain ⟨v1, h1, h⟩ := Interp.bind_eq_ok h
  rw [h1, Interp.bind_ok]
  split at h <;> try cases h
  obtain ⟨v2, h2, h⟩ := Interp.bind_eq_ok h
  rw [h2, Interp.bind_ok]
  split at h <;> try cases h
  split at h
  · rename_i hlt; rw [if_pos hlt]; exact h
  · rename_i hlt; rw [if_neg hlt]
    obtain ⟨⟨m3, arr⟩, h3, h⟩ := Interp.bind_eq_ok h
    rw [h3, Interp.bind_ok]
    dsimp only at h ⊢
    obtain ⟨v4, h4, h⟩ := Interp.bind_eq_ok h
    rw [h4, Interp.bind_ok]
    obtain ⟨v5, h5, h⟩ := Interp.bind_eq_ok h
    rw [h5, Interp.bind_ok]
    obtain ⟨v6, h6, h⟩ := Interp.bind_eq_ok h
    rw [h6, Interp.bind_ok]
    split at h <;> try cases h
    split at h <;> try cases h
    obtain ⟨⟨m7, rs⟩, h7, h⟩ := Interp.bind_eq_ok h
    rw [hle _ _ _ _ h7, Interp.bind_ok]
    exact h

theorem applyOneFn_le {c₁ c₂ : CallOracle} (hle : OracleLe c₁ c₂) (ty16 tyPtr : TypeAttr)
    (args : Array RuntimeValue) (m : MemoryState) (r : MemoryState × Array RuntimeValue)
    (h : applyOneFn c₁ ty16 tyPtr args m = .ok r) : applyOneFn c₂ ty16 tyPtr args m = .ok r := by
  unfold applyOneFn at h ⊢
  split at h
  · rename_i c x hargs
    obtain ⟨v, h1, h⟩ := Interp.bind_eq_ok h
    rw [applyOneBody_le hle _ _ _ _ _ _ h1, Interp.bind_ok]
    exact h
  · cases h

end PureVeir.Proof

namespace PureVeir.Proof
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The open link of `pg_apply_1` (the run-time model `RuntimeLink.apply_one`, in the direction the
    transfer uses): a result of the run-time model model `applyOneFn`, with VeIR's oracle, is VeIR's result. -/
def ApplyLink {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr) : Prop :=
  ∀ args m r, applyOneFn (interpretSym M) (T (.i 16)) (T .ptr) args m = .ok r →
    interpretSym M (sym "pg_apply_1") args m = .ok r

/-- `ApplyLink` for results that are pointers. `ApplyLink` itself fails for a memory
    in which a closure's function pointer points to a function that returns an integer:
    `applyOneFn` passes the integer on, VeIR's `pg_apply_1` fails to set its pointer-typed
    result. The model with checked results (`knotCall2C`) only needs this form. -/
def ApplyLinkC {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr) : Prop :=
  ∀ args m r, applyOneFn (interpretSym M) (T (.i 16)) (T .ptr) args m = .ok r →
    (∀ rv ∈ r.2.toList, rv.Conforms (T .ptr)) →
    interpretSym M (sym "pg_apply_1") args m = .ok r

theorem ApplyLink.toC {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    (h : ApplyLink M T) : ApplyLinkC M T := fun args m r hr _ => h args m r hr

theorem ApplyLink.of_runtimeLink {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} (L : RuntimeLink M (T (.i 16)) (T .ptr)) : ApplyLink M T := by
  intro args m r h
  unfold applyOneFn at h
  split at h
  · rename_i c x hargs
    have hag := L.apply_one c x m
    have ha : args = #[.addr (.val c), .addr (.val x)] := by
      apply Array.ext'; simpa using hargs
    subst ha
    have h' : applyOneFn (interpretSym M) (T (.i 16)) (T .ptr)
        #[.addr (.val c), .addr (.val x)] m = .ok r := by
      unfold applyOneFn; simpa using h
    rw [h'] at hag
    cases hi : interpretSym M (sym "pg_apply_1") #[.addr (.val c), .addr (.val x)] m with
    | ok b => rw [hi] at hag; exact congrArg Interp.ok hag
    | ub _ => rw [hi] at hag; exact hag.elim
    | fail _ => rw [hi] at hag; exact hag.elim
  · cases h

/-- A result of `knotCall2` is a result of VeIR's `interpretSym`. -/
theorem knotCall2_le {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    (hcall : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (happ : ApplyLink M T) (hlink : ∀ fn ∈ fns, FuncLinkCFG M T fn) :
    ∀ k, OracleLe (knotCall2 T R Pg fns k) (interpretSym M) := by
  intro k
  induction k with
  | zero =>
    intro s a m r h
    simp only [knotCall2] at h
    split at h
    · rename_i hs; subst hs; rw [hcall]; exact h
    · cases h
  | succ k ih =>
    intro s a m r h
    simp only [knotCall2] at h
    split at h
    · rename_i hs; subst hs; rw [hcall]; exact h
    · split at h
      · rename_i hs; subst hs; exact happ a m r (applyOneFn_le ih _ _ a m r h)
      · split at h
        · rename_i fn hfn
          obtain ⟨hmem, hp⟩ := find?_some_mem hfn
          simp only [beq_iff_eq] at hp
          split at h
          · rename_i hg
            subst hp
            exact hlink fn hmem a m k r hg.2.1 (runFuncCFG_le ih k fn a m r h)
          · cases h
        · cases h

/-- The hypotheses of the main theorem with closures. -/
structure MainHyps2 {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr)
    (R : RtCtx) (Pg : IProg) (fns : List MFunc) (m₀ : MemoryState) : Prop where
  tptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa
  tint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩
  rar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar
  rclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo")
  arAll : ∀ g ar, Pg.arity? g = some ar → ar < 2 ^ 16
  linked : KnotLinked2 R Pg fns
  link : ∀ fn ∈ fns, FuncLinkCFG M T fn
  apply : ApplyLink M T
  alloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m
  heap : HeapInv m₀
  globals : GlobalsOK m₀

/-- **The main theorem with closures**: as `pure_veir_correct`, for the oracle `knotCall2` that
    runs `pg_apply_1` and the companions, under the link of `pg_apply_1`. -/
theorem pure_veir_correct2 {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {R : RtCtx} {Pg : IProg} {fns : List MFunc} {m₀ : MemoryState}
    (H : MainHyps2 M T R Pg fns m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT Pg main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl Pg n main = .ok v) :
    (∀ k, OkOrFail (knotCall2 T R Pg fns k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv) ∧
    (∀ k r, knotCall2 T R Pg fns k (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv) := by
  obtain ⟨pa, hT⟩ := H.tptr
  obtain ⟨sg8, hT8⟩ := H.tint 8
  obtain ⟨sg16, hT16⟩ := H.tint 16
  obtain ⟨sg32, hT32⟩ := H.tint 32
  obtain ⟨sg64, hT64⟩ := H.tint 64
  have hcd : callDecl Pg (n + 1) main [] = .ok v := by
    obtain ⟨hd, ⟨b, hb⟩, hps, -⟩ := hsig
    have hp : d.params.size = 0 := by
      have := mapM_rtyOf_length _ _ hps; simp at this; exact this.symm
    exact callDecl_of_evalDecl hd hb hp h
  have hrl : RvListT R m₀ [] [] [] := ⟨rfl, rfl, fun j h1 => absurd h1 (Nat.not_lt_zero _)⟩
  have hspec : ∀ k, OkOrFail (knotCall2 T R Pg fns k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv := fun k =>
    (knot2 hT hT8 hT64 hT16 hT32 H.rar H.rclo H.arAll H.linked (n + 1)).1 k main d [] rt hsig m₀
      [] [] v H.heap hrl hcd
  refine ⟨hspec, fun k r hr => ⟨knotCall2_le H.alloc H.apply H.link k _ _ _ _ hr, ?_⟩⟩
  rcases hspec k with ⟨op, hf⟩ | ⟨a, ha, hq⟩
  · rw [hr] at hf; cases hf
  · rw [hr] at ha; cases ha; exact hq

end PureVeir.Proof
