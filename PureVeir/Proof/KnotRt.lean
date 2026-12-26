module

public import PureVeir.Proof.KnotPrimClo
public import PureVeir.RtHandlers.ApplyModel

/-!
# The model with Lean's runtime

The builtin-specification models (`knotCallC`, `knotCallS`, and with closures `knotCall2C`, `knotCall2S`) fail
at a symbol that is not an emitted function, so the slow path of a builtin, which calls a runtime
entry point (`lean_nat_big_add`, …), fails there. The models of this file, `knotCallCE`,
`knotCallSE` (and `knotCall2CE`, `knotCall2SE`), call the runtime `E` at the runtime entry points
(`rtCall`: the symbols of `rtExterns`, the result checked against the entry point's result type,
as the result of an emitted function is), and fail at every other symbol without a function. The
main theorems instantiate `E` with VeIR's interpretation of the module, `interpretSym M`, whose
externals are the runtime's functions: part (ii) relates terminating model runs to VeIR's runs
with no assumption on `E`, and part (i) assumes that the runtime functions implement their models
(`RuntimeSpec`, field `models`). `knotCall2CE` and `knotCall2SE` model `pg_apply_1` by `applyOneFnP`
(the second argument any pointer value, as VeIR's `pg_apply_1` takes it; the handler development), which
is `applyOneFn` on pointers that are not poison (`applyOneFnP_val`), so the simulation `knot2CE` is
unchanged; the forward link is `ApplyLinkCP` (`applyLinkCP_lit`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

open Classical in
/-- The runtime part of the model: at a runtime entry point (`rtTy s = some t`), the runtime's
    function `E`, its result checked against the entry point's result type `t`; elsewhere it
    fails. -/
noncomputable def rtCall (T : MTy → TypeAttr) (E : CallOracle) (s : ByteArray) (a : Array RuntimeValue)
    (m : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  match rtTy s with
  | some t =>
    match E s a m with
    | .ok (m', rs) => if RsConform T t rs then .ok (m', rs) else .fail none
    | x => x
  | none => .fail none

theorem rtCall_none {T : MTy → TypeAttr} {E : CallOracle} {s : ByteArray} {a : Array RuntimeValue}
    {m : MemoryState} (h : rtTy s = none) : rtCall T E s a m = .fail none := by
  simp [rtCall, h]

theorem rtTy_sym {n : String} (h : n ∉ rtNames) : rtTy (sym n) = none :=
  rtTy_none fun n' hn' e => h (by rw [sym_inj e]; exact hn')

theorem rtCall_okOrFail {T : MTy → TypeAttr} {E : CallOracle} {s : ByteArray} {a : Array RuntimeValue}
    {m : MemoryState} {Q : MemoryState × Array RuntimeValue → Prop} (h : OkOrFail (E s a m) Q) :
    OkOrFail (rtCall T E s a m) Q := by
  unfold rtCall
  split
  · rcases h with ⟨e, he⟩ | ⟨⟨m', rs⟩, he, hq⟩
    · exact .inl ⟨e, by rw [he]⟩
    · rw [he]; simp only
      split
      · exact .inr ⟨_, rfl, hq⟩
      · exact .inl ⟨none, rfl⟩
  · exact .inl ⟨none, rfl⟩

/-- The models transfer to an oracle that, at the runtime entry points, fails or returns as `E`. -/
theorem RtModels.of_okOrFail {N : NatRep} {E E' : CallOracle} (h : RtModels N E)
    (h' : ∀ s ∈ rtNames, ∀ a m (Q : MemoryState × Array RuntimeValue → Prop),
      OkOrFail (E (sym s) a m) Q → OkOrFail (E' (sym s) a m) Q) : RtModels N E' := by
  have hs : ∀ s, s ∈ rtNames → s ∈ rtNames := fun _ h => h
  exact ⟨
    fun x0 x1 x2 x3 x4 x5 x6 x7 x8 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.add x0 x1 x2 x3 x4 x5 x6 x7 x8),
    fun x0 x1 x2 x3 x4 x5 x6 x7 x8 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.sub x0 x1 x2 x3 x4 x5 x6 x7 x8),
    fun x0 x1 x2 x3 x4 x5 x6 x7 x8 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.mul x0 x1 x2 x3 x4 x5 x6 x7 x8),
    fun x0 x1 x2 x3 x4 x5 x6 x7 x8 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.div x0 x1 x2 x3 x4 x5 x6 x7 x8),
    fun x0 x1 x2 x3 x4 x5 x6 x7 x8 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.mod x0 x1 x2 x3 x4 x5 x6 x7 x8),
    fun x0 x1 x2 x3 x4 x5 x6 x7 x8 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.land x0 x1 x2 x3 x4 x5 x6 x7 x8),
    fun x0 x1 x2 x3 x4 x5 x6 x7 x8 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.lor x0 x1 x2 x3 x4 x5 x6 x7 x8),
    fun x0 x1 x2 x3 x4 x5 x6 x7 x8 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.xor x0 x1 x2 x3 x4 x5 x6 x7 x8),
    fun x0 x1 x2 x3 x4 x5 x6 x7 x8 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.shiftr x0 x1 x2 x3 x4 x5 x6 x7 x8),
    fun x0 x1 x2 x3 x4 x5 x6 x7 x8 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.eq x0 x1 x2 x3 x4 x5 x6 x7 x8),
    fun x0 x1 x2 x3 x4 x5 x6 x7 x8 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.lt x0 x1 x2 x3 x4 x5 x6 x7 x8),
    fun x0 x1 x2 x3 x4 x5 x6 x7 x8 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.le x0 x1 x2 x3 x4 x5 x6 x7 x8),
    fun x0 x1 x2 x3 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.overflowMul x0 x1 x2 x3),
    fun x0 x1 x2 x3 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.usizeToNat x0 x1 x2 x3),
    fun x0 x1 x2 x3 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.uint64ToNat x0 x1 x2 x3),
    fun x0 x1 x2 x3 x4 x5 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.uint8OfNat x0 x1 x2 x3 x4 x5),
    fun x0 x1 x2 x3 x4 x5 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.uint16OfNat x0 x1 x2 x3 x4 x5),
    fun x0 x1 x2 x3 x4 x5 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.uint32OfNat x0 x1 x2 x3 x4 x5),
    fun x0 x1 x2 x3 x4 x5 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.uint64OfNat x0 x1 x2 x3 x4 x5),
    fun x0 x1 x2 x3 x4 x5 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.usizeOfNat x0 x1 x2 x3 x4 x5),
    fun x0 x1 x2 x3 x4 x5 x6 x7 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.pow x0 x1 x2 x3 x4 x5 x6 x7),
    fun x0 x1 x2 x3 x4 x5 x6 x7 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.shiftl x0 x1 x2 x3 x4 x5 x6 x7),
    fun x0 x1 x2 x3 x4 x5 x6 x7 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.gcd x0 x1 x2 x3 x4 x5 x6 x7),
    fun x0 x1 x2 x3 x4 => h' _ (by simp [rtNames, rtExterns]) _ _ _ (h.log2 x0 x1 x2 x3 x4)⟩

/-- The names of a program are not runtime entry points: the symbols of its declarations and
    builtins. -/
structure RtNamesOK (R : RtCtx) (Pg : IProg) : Prop where
  decl : ∀ g d, Pg.decl? g = some d → mangle (nameStr g) ∉ rtNames
  prim : ∀ g ps rt, PrimSig Pg g ps rt → mangle (nameStr g) ∉ rtNames

/-- The companion symbols are not runtime entry points. -/
def RtCloOK (R : RtCtx) (Pg : IProg) : Prop :=
  ∀ f, ((∃ d, Pg.decl? f = some d) ∨ (Pg.prim? f).isSome) → rtTy (R.cloSym f) = none

open Classical in
/-- `knotCallC` with the runtime `E` at the runtime entry points (`rtCall`). -/
noncomputable def knotCallCE (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (E : CallOracle)
    (fns : List MFunc) : Nat → CallOracle
  | 0 => fun s a m => if s = sym "pg_alloc" then pgAlloc a m else .fail none
  | k + 1 => fun s a m =>
    if s = sym "pg_alloc" then pgAlloc a m else
    match fns.find? (fun fn => sym fn.name == s) with
    | some fn =>
      if CallGuard T R Pg fn s a m then
        match runFuncCFG T (knotCallCE T R Pg E fns k) k fn a m with
        | .ok (m', rs) => if RsConform T fn.ret rs then .ok (m', rs) else .fail none
        | x => x
      else .fail none
    | none => rtCall T E s a m

theorem knotCallCE_alloc (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (E : CallOracle)
    (fns : List MFunc) (k : Nat) : ∀ a m, knotCallCE T R Pg E fns k (sym "pg_alloc") a m = pgAlloc a m := by
  intro a m; cases k <;> simp [knotCallCE]

theorem notRt_find {fns : List MFunc} (hnr : ∀ fn ∈ fns, fn.name ∉ rtNames) {s : String}
    (hs : s ∈ rtNames) : fns.find? (fun fn => sym fn.name == sym s) = none := by
  rw [List.find?_eq_none]
  intro fn hfn hp
  simp only [beq_iff_eq] at hp
  exact hnr fn hfn (by rw [sym_inj hp]; exact hs)

/-- `knotCallCE` fails at a symbol without a function that is not a runtime entry point. -/
theorem knotCallCE_noFn {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {E : CallOracle}
    {fns : List MFunc} {s : ByteArray} (hna : s ≠ sym "pg_alloc") (hr : rtTy s = none)
    (hf : ∀ fn ∈ fns, sym fn.name ≠ s) (k : Nat) (a : Array RuntimeValue) (m : MemoryState) :
    ∃ op, knotCallCE T R Pg E fns k s a m = .fail op := by
  cases k with
  | zero => exact ⟨none, by simp [knotCallCE, hna]⟩
  | succ k =>
    simp only [knotCallCE, hna, ite_false]
    split
    · rename_i fn hfn
      obtain ⟨hmem, hp⟩ := find?_some_mem hfn
      simp only [beq_iff_eq] at hp
      exact absurd hp (hf fn hmem)
    · exact ⟨none, rtCall_none hr⟩

theorem knotCallCE_apply {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {E : CallOracle}
    {fns : List MFunc} (hna : ∀ fn ∈ fns, fn.name ≠ "pg_apply_1") (k : Nat) (a : Array RuntimeValue)
    (m : MemoryState) : ∃ op, knotCallCE T R Pg E fns k (sym "pg_apply_1") a m = .fail op :=
  knotCallCE_noFn (sym_ne (by decide)) (rtTy_sym (by simp [rtNames, rtExterns]))
    (fun fn h e => hna fn h (sym_inj e)) k a m

theorem knotCallCE_unsupported {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {E : CallOracle}
    {fns : List MFunc} (hnu : ∀ fn ∈ fns, fn.name ≠ "pg_unsupported") (k : Nat)
    (a : Array RuntimeValue) (m : MemoryState) :
    ∃ op, knotCallCE T R Pg E fns k (sym "pg_unsupported") a m = .fail op :=
  knotCallCE_noFn (sym_ne (by decide)) (rtTy_sym (by simp [rtNames, rtExterns]))
    (fun fn h e => hnu fn h (sym_inj e)) k a m

/-- The model's runtime entry points meet their models when `E`'s do. -/
theorem knotCallCE_models {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {E : CallOracle}
    {fns : List MFunc} {N : NatRep} (hm : RtModels N E) (hnr : ∀ fn ∈ fns, fn.name ∉ rtNames)
    (k : Nat) : RtModels N (knotCallCE T R Pg E fns k) := by
  cases k with
  | zero =>
    refine RtModels.ofFailRt N fun s hs a m => ⟨none, ?_⟩
    have hne : sym s ≠ sym "pg_alloc" := fun h => by
      have := sym_inj h; subst this; simp [rtNames, rtExterns] at hs
    simp [knotCallCE, hne]
  | succ k =>
    refine hm.of_okOrFail fun s hs a m Q h => ?_
    have hne : sym s ≠ sym "pg_alloc" := fun h => by
      have := sym_inj h; subst this; simp [rtNames, rtExterns] at hs
    simp only [knotCallCE, hne, ite_false, notRt_find hnr hs]
    exact rtCall_okOrFail h

/-- A result of the runtime part of the model is a result of the masked oracle (`E` is the
    module's interpretation). -/
theorem rtCall_le_mask {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {fns : List MFunc} {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : rtCall T (interpretSym M) s a m = .ok r) :
    maskOracle M T (tyOfP fns) s a m = .ok r := by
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
        simp only [tyOfP, hsu, ht, ite_false, Option.some.injEq] at ht'
        subst ht'; exact hc
      · cases h
    | ub op => rw [hI] at h; cases h
    | fail op => rw [hI] at h; cases h
  · cases h

/-- The specification of a builtin at the model: the emitted function's run meets the builtin's
    meaning, and its result conforms to the declared type. -/
theorem knotCallCE_prim {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hL : KnotLinkedP R Pg fns) (hN : RtNamesOK R Pg) {E : CallOracle} (hm : RtModels R.nat E) {g : Name} {ps : List RTy} {rt : RTy} (hp : PrimSig Pg g ps rt)
    (j k : Nat) : CallSpecT R Pg (knotCallCE T R Pg E fns k) g ps rt j := by
  intro m vs args w hinv hrl hcd
  obtain ⟨hpp, hna, hfn⟩ := hL.prim g ps rt hp
  have hres := callDecl_prim hp.1 hpp hcd
  have hne : sym (mangle (nameStr g)) ≠ sym "pg_alloc" := fun h => hna (sym_inj h)
  cases k with
  | zero => exact .inl ⟨none, by simp [knotCallCE, hne]⟩
  | succ k =>
    simp only [knotCallCE, hne, ite_false]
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
        exact hspec T hTi _ (knotCallCE_unsupported hL.notUnsupported k)
          (knotCallCE_models hm hL.notRt k) k m vs args w hinv hrl hres
      · exact .inl ⟨none, rfl⟩
    · exact .inl ⟨none, rtCall_none (rtTy_sym (hN.prim g ps rt hp))⟩

/-- The knot for `knotCallCE`: builtins whose slow paths call the runtime `E`. -/
theorem knotCE {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16)
    (hL : KnotLinkedP R Pg fns) (hN : RtNamesOK R Pg) {E : CallOracle} (hm : RtModels R.nat E) :
    ∀ n k g d ps rt, SigT Pg g d ps rt → CallSpecT R Pg (knotCallCE T R Pg E fns k) g ps rt n := by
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
    | zero => exact .inl ⟨none, by simp [knotCallCE, hne]⟩
    | succ k =>
      simp only [knotCallCE, hne, ite_false]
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
          have hcall := knotCallCE_alloc T R Pg E fns k
          have hap : ∀ j, j < n → ApplySpec R Pg (knotCallCE T R Pg E fns k) j :=
            fun j _ m' f us v w' c x _ _ _ _ _ _ => .inl (knotCallCE_apply hL.notApply k _ _)
          have hcsT : ∀ g' d' ps' rt'', FSig Pg g' d' ps' rt'' → ∀ j, j < n →
              CallSpecT R Pg (knotCallCE T R Pg E fns k) g' ps' rt'' j :=
            fun g' d' ps' rt'' hs j hj => hs.elim (fun hs => ih j hj k g' d' ps' rt'' hs)
              (fun hp => knotCallCE_prim hT hTi hL hN hm hp j k)
          have hcs : ∀ g' d', ObjSig Pg g' d' → ∀ j, j < n →
              CallSpec R Pg (knotCallCE T R Pg E fns k) g' j :=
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
      · exact .inl ⟨none, rtCall_none (rtTy_sym (hN.decl g d hd))⟩

/-- A result of `knotCallCE` with the module's runtime functions is a result of the masked oracle for
    `tyOfP`. -/
theorem knotCallCE_le_mask {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {R : RtCtx} {Pg : IProg} {fns : List MFunc} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hnu : ∀ fn ∈ fns, fn.name ≠ "pg_unsupported")
    (hnr : ∀ fn ∈ fns, fn.name ∉ rtNames)
    (hlink : ∀ fn ∈ fns, FuncLinkMask M T (tyOfP fns) fn) :
    ∀ k, OracleLe (knotCallCE T R Pg (interpretSym M) fns k) (maskOracle M T (tyOfP fns)) := by
  have hau : sym "pg_alloc" ≠ sym "pg_unsupported" := sym_ne (by decide)
  have halloc : ∀ a m r, pgAlloc a m = .ok r →
      maskOracle M T (tyOfP fns) (sym "pg_alloc") a m = .ok r := by
    intro a m r h
    obtain ⟨m', rs⟩ := r
    unfold maskOracle
    rw [hcall, h]
    simp only
    rw [if_pos]
    intro t ht
    have hrn : rtTy (sym "pg_alloc") = none := rtTy_none fun n hn h => by
      have := sym_inj h; subst this; simp [rtNames, rtExterns] at hn
    simp only [tyOfP, hau, hrn, tyOf, ite_true, ite_false, Option.some.injEq] at ht
    subst ht
    exact pgAlloc_conforms hT h
  intro k
  induction k with
  | zero =>
    intro s a m r h
    simp only [knotCallCE] at h
    split at h
    · rename_i hs; subst hs; exact halloc a m r h
    · cases h
  | succ k ih =>
    intro s a m r h
    simp only [knotCallCE] at h
    split at h
    · rename_i hs; subst hs; exact halloc a m r h
    · rename_i hs
      split at h
      · rename_i fn hfn
        obtain ⟨hmem, hp⟩ := find?_some_mem hfn
        simp only [beq_iff_eq] at hp
        have hsu : s ≠ sym "pg_unsupported" := by rw [← hp]; exact sym_ne (hnu fn hmem)
        have hrn : rtTy s = none := rtTy_none fun n hn h => by
          rw [← hp] at h; exact hnr fn hmem (by rw [sym_inj h]; exact hn)
        split at h
        · rename_i hg
          cases hrun : runFuncCFG T (knotCallCE T R Pg (interpretSym M) fns k) k fn a m with
          | ok v =>
            obtain ⟨m', rs⟩ := v
            rw [hrun] at h
            simp only at h
            split at h
            · rename_i hc
              cases h
              have hI := hlink fn hmem a m k (m', rs) hg.2.1 (runFuncCFG_le ih k fn a m _ hrun)
              unfold maskOracle
              rw [← hp, hI]
              simp only
              rw [if_pos]
              intro t ht
              rw [hp] at ht
              simp only [tyOfP, hsu, hrn, tyOf, hs, ite_false, hfn, Option.map_some,
                Option.some.injEq] at ht
              subst ht; exact hc
            · cases h
          | ub op => rw [hrun] at h; cases h
          | fail op => rw [hrun] at h; cases h
        · cases h
      · exact rtCall_le_mask hT h

/-- **The main theorem with builtins and the runtime, for the model `knotCallCE`.** As
    `pure_veir_correctCP`, the runtime entry points run by the module's functions, with
    the functions of the knot linked by `KnotLinkedP` (builtins included) and their shapes checked
    against `tyOfP`. -/
theorem pure_veir_correctCE {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {R : RtCtx} {Pg : IProg} {fns : List MFunc} {m₀ : MemoryState}
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hrar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hrclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16)
    (hL : KnotLinkedP R Pg fns) (hN : RtNamesOK R Pg) (hm : RtModels R.nat (interpretSym M))
    (hsh : ∀ fn ∈ fns, FuncShapedC M T (tyOfP fns) fn)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT Pg main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl Pg n main = .ok v) :
    (∀ k, OkOrFail (knotCallCE T R Pg (interpretSym M) fns k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv) ∧
    (∀ k r, knotCallCE T R Pg (interpretSym M) fns k (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv) := by
  obtain ⟨pa, hT⟩ := hptr
  have hcd : callDecl Pg (n + 1) main [] = .ok v := by
    obtain ⟨hd, ⟨b, hb⟩, hps, -⟩ := hsig
    have hp : d.params.size = 0 := by
      have := mapM_rtyOf_length _ _ hps; simp at this; exact this.symm
    exact callDecl_of_evalDecl hd hb hp h
  have hrl : RvListT R m₀ [] [] [] := ⟨rfl, rfl, fun j h1 => absurd h1 (Nat.not_lt_zero _)⟩
  have hspec : ∀ k, OkOrFail (knotCallCE T R Pg (interpretSym M) fns k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv := fun k =>
    knotCE hT hint hrar hrclo har16 hL hN hm (n + 1) k main d [] rt hsig m₀ [] [] v hheap hrl hcd
  have hle := knotCallCE_le_mask (R := R) (Pg := Pg) hT halloc hL.notUnsupported hL.notRt
    (fun fn h => funcLinkMask_of_shaped (hsh fn h))
  refine ⟨hspec, fun k r hr => ⟨?_, ?_⟩⟩
  · have hm := hle (k) _ _ _ _ hr
    have := mask_le M T (tyOfP fns) (sym (mangle (nameStr main))) #[] m₀
    rw [hm] at this
    rcases Interp.rel_iff.mp this with h1 | h1
    · cases h1
    · exact h1.symm
  · rcases hspec k with ⟨op, hf⟩ | ⟨a, ha, hq⟩
    · rw [hr] at hf; cases hf
    · rw [hr] at ha; cases ha; exact hq

open Classical in
/-- `knotCallCE` with the guard `GlobalsOK m ∧ ArgsFitM T fn a`. -/
noncomputable def knotCallSE (T : MTy → TypeAttr) (E : CallOracle) (fns : List MFunc) :
    Nat → CallOracle
  | 0 => fun s a m => if s = sym "pg_alloc" then pgAlloc a m else .fail none
  | k + 1 => fun s a m =>
    if s = sym "pg_alloc" then pgAlloc a m else
    match fns.find? (fun fn => sym fn.name == s) with
    | some fn =>
      if GlobalsOK m ∧ ArgsFitM T fn a then
        match runFuncCFG T (knotCallSE T E fns k) k fn a m with
        | .ok (m', rs) => if RsConform T fn.ret rs then .ok (m', rs) else .fail none
        | x => x
      else .fail none
    | none => rtCall T E s a m

theorem knotCallCE_eq_SE {T : MTy → TypeAttr} {ds : List (Decl .impure)}
    {widths : List ((Name × Nat) × Nat)} {N : NatRep} (hsrc : srcProgB ds = true) (E : CallOracle) (fns : List MFunc) :
    ∀ k, knotCallCE T (rtOfP ds widths N) (IProg.ofDeclsP ds) E fns k = knotCallSE T E fns k
  | 0 => by funext s a m; simp [knotCallCE, knotCallSE]
  | k + 1 => by
    funext s a m
    have ih := knotCallCE_eq_SE (T := T) (widths := widths) (N := N) hsrc E fns k
    simp only [knotCallCE, knotCallSE, ih]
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

/-- The names of a program that passes `namesP` are not runtime entry points. -/
theorem rtNamesOK_ds {ds : List (Decl .impure)} {widths : List ((Name × Nat) × Nat)} {N : NatRep}
    (hnames : namesP ds = true) : RtNamesOK (rtOfP ds widths N) (IProg.ofDeclsP ds) := by
  simp only [namesP, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hnames
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hrd⟩, hrp⟩ := hnames
  refine ⟨fun g d hd => ?_, fun g ps rt hp => hrp g hp.2.1⟩
  obtain ⟨hmem, rfl⟩ := IProg.ofDeclsP_decl hd
  exact hrd d hmem

/-- **The main theorem with builtins and Lean's runtime (no closures applied)**, for a program
    given by its declarations with the builtins of `specPrims`, and the model `knotCallSE` run on
    the emitted declarations and the emitted builtins `ps`, with VeIR's interpretation of the
    module at the runtime entry points. Hypotheses: those of `pure_veir_correctSP`, with
    `RuntimeSpec N (interpretSym M) ps` (the platform condition and the models of the runtime entry
    points, for the representation `N` of runtime numbers) as the only hypothesis on the runtime;
    the relation is `Rv` for the context `rtOfP ds widths N`, in which a number of `2^63` or more is
    a runtime number object. -/
theorem pure_veir_correctSR {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ds : List (Decl .impure)} {ns ps : List Name}
    {widths : List ((Name × Nat) × Nat)} {m₀ : MemoryState}
    (N : NatRep) (hrt : RuntimeSpec N (interpretSym M) ps)
    (hfrag : InFragment (rtOfP ds widths) (IProg.ofDeclsP ds) ds = true)
    (hsrc : srcProgB ds = true)
    (hnames : namesP ds = true) (har : arB ds = true)
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hsh : shapesB M T (tyOfP (fnsP (IProg.ofDeclsP ds) ds ns ps))
      (fnsP (IProg.ofDeclsP ds) ds ns ps) = true)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT (IProg.ofDeclsP ds) main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl (IProg.ofDeclsP ds) n main = .ok v) :
    (∀ k, OkOrFail (knotCallSE T (interpretSym M) (fnsP (IProg.ofDeclsP ds) ds ns ps) k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths N) r.1 rt v rv) ∧
    (∀ k r, knotCallSE T (interpretSym M) (fnsP (IProg.ofDeclsP ds) ds ns ps) k (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths N) r.1 rt v rv) := by
  have e := knotCallCE_eq_SE (T := T) (widths := widths) (N := N) hsrc (interpretSym M)
    (fnsP (IProg.ofDeclsP ds) ds ns ps)
  have := pure_veir_correctCE (M := M) (m₀ := m₀) (R := rtOfP ds widths N) hptr hint (rtOfP_rar ds widths)
    (fun _ _ _ => rfl) (rtOfP_ar16 har) (knotLinkedP_ds (R := rtOfP ds widths N) (R' := rtOfP ds widths) hrt.toPlatform rfl hfrag hnames)
    (rtNamesOK_ds hnames) hrt.models (shapesB_sound hsh)
    halloc hheap hsig h
  simp only [e] at this
  exact this

/-! ## With closures -/

open Classical in
/-- `knotCall2C` with the runtime `E` at the runtime entry points (`rtCall`). -/
noncomputable def knotCall2CE (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (E : CallOracle)
    (fns : List MFunc) : Nat → CallOracle
  | 0 => fun s a m => if s = sym "pg_alloc" then pgAlloc a m else .fail none
  | k + 1 => fun s a m =>
    if s = sym "pg_alloc" then pgAlloc a m
    else if s = sym "pg_apply_1" then
      match RtHandlers.applyOneFnP (knotCall2CE T R Pg E fns k) (T (.i 16)) (T .ptr) a m with
      | .ok (m', rs) => if RsConform T .ptr rs then .ok (m', rs) else .fail none
      | x => x
    else match fns.find? (fun fn => sym fn.name == s) with
      | some fn =>
        if CallGuard T R Pg fn s a m then
          match runFuncCFG T (knotCall2CE T R Pg E fns k) k fn a m with
          | .ok (m', rs) => if RsConform T fn.ret rs then .ok (m', rs) else .fail none
          | x => x
        else .fail none
      | none => rtCall T E s a m

theorem knotCall2CE_alloc (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (E : CallOracle)
    (fns : List MFunc) (k : Nat) : ∀ a m, knotCall2CE T R Pg E fns k (sym "pg_alloc") a m = pgAlloc a m := by
  intro a m; cases k <;> simp [knotCall2CE]

theorem knotCall2CE_unsupported {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {E : CallOracle}
    {fns : List MFunc} (hnu : ∀ fn ∈ fns, fn.name ≠ "pg_unsupported") (k : Nat)
    (a : Array RuntimeValue) (m : MemoryState) :
    ∃ op, knotCall2CE T R Pg E fns k (sym "pg_unsupported") a m = .fail op := by
  have hne : sym "pg_unsupported" ≠ sym "pg_alloc" := sym_ne (by decide)
  have hne2 : sym "pg_unsupported" ≠ sym "pg_apply_1" := sym_ne (by decide)
  cases k with
  | zero => exact ⟨none, by simp [knotCall2CE, hne]⟩
  | succ k =>
    simp only [knotCall2CE, hne, hne2, ite_false]
    split
    · rename_i fn hfn
      obtain ⟨hmem, hp⟩ := find?_some_mem hfn
      simp only [beq_iff_eq] at hp
      exact absurd (sym_inj hp) (hnu fn hmem)
    · exact ⟨none, rtCall_none (rtTy_sym (by simp [rtNames, rtExterns]))⟩

theorem knotCall2CE_models {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {E : CallOracle}
    {fns : List MFunc} {N : NatRep} (hm : RtModels N E) (hnr : ∀ fn ∈ fns, fn.name ∉ rtNames)
    (k : Nat) : RtModels N (knotCall2CE T R Pg E fns k) := by
  cases k with
  | zero =>
    refine RtModels.ofFailRt N fun s hs a m => ⟨none, ?_⟩
    have hne : sym s ≠ sym "pg_alloc" := fun h => by
      have := sym_inj h; subst this; simp [rtNames, rtExterns] at hs
    simp [knotCall2CE, hne]
  | succ k =>
    refine hm.of_okOrFail fun s hs a m Q h => ?_
    have hne : sym s ≠ sym "pg_alloc" := fun h => by
      have := sym_inj h; subst this; simp [rtNames, rtExterns] at hs
    have hne2 : sym s ≠ sym "pg_apply_1" := fun h => by
      have := sym_inj h; subst this; simp [rtNames, rtExterns] at hs
    simp only [knotCall2CE, hne, hne2, ite_false, notRt_find hnr hs]
    exact rtCall_okOrFail h

/-- `rtCall_le_mask` for the masked oracle with closures (`tyOf2P`). -/
theorem rtCall_le_mask2 {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {fns : List MFunc} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue}
    (h : rtCall T (interpretSym M) s a m = .ok r) :
    maskOracle M T (tyOf2P fns) s a m = .ok r := by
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
        simp only [tyOf2P, hsu, ht, ite_false, Option.some.injEq] at ht'
        subst ht'; exact hc
      · cases h
    | ub op => rw [hI] at h; cases h
    | fail op => rw [hI] at h; cases h
  · cases h

/-- The specification of a builtin at the model with closures. -/
theorem knotCall2CE_prim {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hL : KnotLinked2P R Pg fns) (hN : RtNamesOK R Pg) {E : CallOracle} (hm : RtModels R.nat E) {g : Name} {ps : List RTy} {rt : RTy} (hp : PrimSig Pg g ps rt)
    (j k : Nat) : CallSpecT R Pg (knotCall2CE T R Pg E fns k) g ps rt j := by
  intro m vs args w hinv hrl hcd
  obtain ⟨hpp, hna, hna2, hfn⟩ := hL.prim g ps rt hp
  have hres := callDecl_prim hp.1 hpp hcd
  have hne : sym (mangle (nameStr g)) ≠ sym "pg_alloc" := sym_ne hna
  have hne2 : sym (mangle (nameStr g)) ≠ sym "pg_apply_1" := sym_ne hna2
  cases k with
  | zero => exact .inl ⟨none, by simp [knotCall2CE, hne]⟩
  | succ k =>
    simp only [knotCall2CE, hne, hne2, ite_false]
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
        exact hspec T hTi _ (knotCall2CE_unsupported hL.notUnsupported k)
          (knotCall2CE_models hm hL.notRt k) k m vs args w hinv hrl hres
      · exact .inl ⟨none, rfl⟩
    · exact .inl ⟨none, rtCall_none (rtTy_sym (hN.prim g ps rt hp))⟩

/-- The knot with closures, checked results, builtins and the runtime `E`. -/
theorem knot2CE {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (harAll : ∀ g ar, Pg.arity? g = some ar → ar < 2 ^ 16)
    (hL : KnotLinked2P R Pg fns) (hN : RtNamesOK R Pg) (hC : RtCloOK R Pg) {E : CallOracle}
    (hm : RtModels R.nat E) :
    ∀ n, (∀ k g d ps rt, SigT Pg g d ps rt → CallSpecT R Pg (knotCall2CE T R Pg E fns k) g ps rt n) ∧
      (∀ k f, CloSpecT R Pg (knotCall2CE T R Pg E fns k) f n) := by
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
    have hap : ∀ k j, j < n → ApplySpec R Pg (knotCall2CE T R Pg E fns k) j := by
      intro k j hj m f us v w c x hinv hc hx hlt hP hsrc
      have hne : sym "pg_apply_1" ≠ sym "pg_alloc" := fun h => by
        have := sym_inj h; simp at this
      cases k with
      | zero => exact .inl ⟨none, by simp [knotCall2CE, hne]⟩
      | succ k =>
        simp only [knotCall2CE, hne, ite_false, ite_true, RtHandlers.applyOneFnP_val]
        have har : R.arity f < 2 ^ 16 := harAll f _ hP
        refine OkOrFail.check ((pg_apply_1_total hT16 hT hinv hc hx hlt har hP ((ih j hj).2 k f) hsrc).mono
          fun r ⟨he, hi, q, hq, hr⟩ => ⟨he, hi, .addr (.val q), hq, hr⟩) ?_
        rintro ⟨m', rs⟩ ⟨-, -, rv, hrs, hrv⟩
        simp only at hrs; subst hrs
        obtain ⟨p, rfl⟩ := rv_obj_addr hrv
        exact rsConform_addr hT p
    have hA : ∀ k g d ps rt, SigT Pg g d ps rt → CallSpecT R Pg (knotCall2CE T R Pg E fns k) g ps rt n := by
      intro k g d ps rt hsig m vs args w hinv hrl hcd
      obtain ⟨hd, ⟨b0, hb0⟩, hps, hrt⟩ := hsig
      have hne : sym (mangle (nameStr g)) ≠ sym "pg_alloc" := fun h =>
        (hL.notAlloc g d hd).1 (sym_inj h)
      have hne2 : sym (mangle (nameStr g)) ≠ sym "pg_apply_1" := fun h =>
        (hL.notAlloc g d hd).2 (sym_inj h)
      cases k with
      | zero => exact .inl ⟨none, by simp [knotCall2CE, hne]⟩
      | succ k =>
        simp only [knotCall2CE, hne, hne2, ite_false]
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
            have hcall := knotCall2CE_alloc T R Pg E fns k
            have hcsT : ∀ g' d' ps' rt'', FSig Pg g' d' ps' rt'' → ∀ j, j < n →
                CallSpecT R Pg (knotCall2CE T R Pg E fns k) g' ps' rt'' j :=
              fun g' d' ps' rt'' hs j hj => hs.elim (fun hs => (ih j hj).1 k g' d' ps' rt'' hs)
                (fun hp => knotCall2CE_prim hT hTi hL hN hm hp j k)
            have hcs : ∀ g' d', ObjSig Pg g' d' → ∀ j, j < n →
                CallSpec R Pg (knotCall2CE T R Pg E fns k) g' j :=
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
    have ⟨hn1, hn2⟩ := hL.cloNot f hdp
    suffices h : OkOrFail (knotCall2CE T R Pg E fns k (R.cloSym f) #[.addr (.val arr)] m₀)
        fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ p, r.2 = #[.addr (.val p)] ∧
          RObj R r.1 w p.address.toNat by
      refine ⟨h.noUB, fun m₁ rs hr => ?_⟩
      rcases h with ⟨op, hf⟩ | ⟨a, ha, hq⟩
      · rw [hr] at hf; cases hf
      · rw [hr] at ha; cases ha; exact hq
    cases k with
    | zero => exact .inl ⟨none, by simp [knotCall2CE, hn1]⟩
    | succ k =>
      simp only [knotCall2CE, hn1, hn2, ite_false]
      split
      · rename_i fn hfn
        obtain ⟨d, hd, hsig, ms, ms', hc⟩ := hL.clo f fn hdp hfn
        split
        · have hp : Pg.arity? f = some d.params.size := by simp [IProg.arity?, hd]
          have hlen : vs.length = d.params.size := by rw [hl, hRar f _ hp]
          have hcs : CallSpec R Pg (knotCall2CE T R Pg E fns k) f n :=
            callSpec_of_T hsig (hA k f d _ _ (SigT.of_obj hsig))
          refine OkOrFail.check (clo_run hT hsig hc hinv hlen hargs hcs hcd k) ?_
          rintro ⟨m', rs⟩ ⟨-, -, p, hrs, -⟩
          simp only at hrs; subst hrs
          rw [compileClo_ret hc]; exact rsConform_addr hT p
        · exact .inl ⟨none, rfl⟩
      · exact .inl ⟨none, rtCall_none (hC f hdp)⟩

theorem knotCall2CE_le_mask {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {R : RtCtx} {Pg : IProg} {fns : List MFunc} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (happ : RtHandlers.ApplyLinkCP M T) (hnu : ∀ fn ∈ fns, fn.name ≠ "pg_unsupported")
    (hnr : ∀ fn ∈ fns, fn.name ∉ rtNames)
    (hlink : ∀ fn ∈ fns, FuncLinkMask M T (tyOf2P fns) fn) :
    ∀ k, OracleLe (knotCall2CE T R Pg (interpretSym M) fns k) (maskOracle M T (tyOf2P fns)) := by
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
    simp only [knotCall2CE] at h
    split at h
    · rename_i hs; subst hs; exact halloc a m r h
    · cases h
  | succ k ih =>
    intro s a m r h
    simp only [knotCall2CE] at h
    split at h
    · rename_i hs; subst hs; exact halloc a m r h
    · rename_i hs0
      split at h
      · rename_i hs; subst hs
        cases hrun : RtHandlers.applyOneFnP (knotCall2CE T R Pg (interpretSym M) fns k) (T (.i 16)) (T .ptr) a m with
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
            cases hrun : runFuncCFG T (knotCall2CE T R Pg (interpretSym M) fns k) k fn a m with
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
        · exact rtCall_le_mask2 h

/-- **The main theorem with closures, builtins and the runtime, for the model `knotCall2CE`.** -/
theorem pure_veir_correct2CE {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {R : RtCtx} {Pg : IProg} {fns : List MFunc} {m₀ : MemoryState}
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hrar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hrclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (harAll : ∀ g ar, Pg.arity? g = some ar → ar < 2 ^ 16)
    (hL : KnotLinked2P R Pg fns) (hN : RtNamesOK R Pg) (hC : RtCloOK R Pg)
    (hm : RtModels R.nat (interpretSym M))
    (hsh : ∀ fn ∈ fns, FuncShapedC M T (tyOf2P fns) fn)
    (happ : RtHandlers.ApplyLinkCP M T)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT Pg main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl Pg n main = .ok v) :
    (∀ k, OkOrFail (knotCall2CE T R Pg (interpretSym M) fns k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv) ∧
    (∀ k r, knotCall2CE T R Pg (interpretSym M) fns k (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv) := by
  obtain ⟨pa, hT⟩ := hptr
  have hcd : callDecl Pg (n + 1) main [] = .ok v := by
    obtain ⟨hd, ⟨b, hb⟩, hps, -⟩ := hsig
    have hp : d.params.size = 0 := by
      have := mapM_rtyOf_length _ _ hps; simp at this; exact this.symm
    exact callDecl_of_evalDecl hd hb hp h
  have hrl : RvListT R m₀ [] [] [] := ⟨rfl, rfl, fun j h1 => absurd h1 (Nat.not_lt_zero _)⟩
  have hspec : ∀ k, OkOrFail (knotCall2CE T R Pg (interpretSym M) fns k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv := fun k =>
    (knot2CE hT hint hrar hrclo harAll hL hN hC hm (n + 1)).1 k main d [] rt hsig m₀ [] [] v hheap hrl hcd
  have hle := knotCall2CE_le_mask (R := R) (Pg := Pg) hT halloc happ hL.notUnsupported hL.notRt
    (fun fn h => funcLinkMask_of_shaped (hsh fn h))
  refine ⟨hspec, fun k r hr => ⟨mask_oracleLe M T _ _ _ _ _ (hle k _ _ _ _ hr), ?_⟩⟩
  rcases hspec k with ⟨op, hf⟩ | ⟨a, ha, hq⟩
  · rw [hr] at hf; cases hf
  · rw [hr] at ha; cases ha; exact hq

open Classical in
/-- `knotCall2CE` with the guard `GlobalsOK m ∧ ArgsFitM T fn a`. -/
noncomputable def knotCall2SE (T : MTy → TypeAttr) (E : CallOracle) (fns : List MFunc) :
    Nat → CallOracle
  | 0 => fun s a m => if s = sym "pg_alloc" then pgAlloc a m else .fail none
  | k + 1 => fun s a m =>
    if s = sym "pg_alloc" then pgAlloc a m
    else if s = sym "pg_apply_1" then
      match RtHandlers.applyOneFnP (knotCall2SE T E fns k) (T (.i 16)) (T .ptr) a m with
      | .ok (m', rs) => if RsConform T .ptr rs then .ok (m', rs) else .fail none
      | x => x
    else match fns.find? (fun fn => sym fn.name == s) with
      | some fn =>
        if GlobalsOK m ∧ ArgsFitM T fn a then
          match runFuncCFG T (knotCall2SE T E fns k) k fn a m with
          | .ok (m', rs) => if RsConform T fn.ret rs then .ok (m', rs) else .fail none
          | x => x
        else .fail none
      | none => rtCall T E s a m

theorem knotCall2CE_eq_SE {T : MTy → TypeAttr} {ds : List (Decl .impure)}
    {widths : List ((Name × Nat) × Nat)} {N : NatRep} (hsrc : srcProgB ds = true) (E : CallOracle)
    (fns : List MFunc) :
    ∀ k, knotCall2CE T (rtOfP ds widths N) (IProg.ofDeclsP ds) E fns k = knotCall2SE T E fns k
  | 0 => by funext s a m; simp [knotCall2CE, knotCall2SE]
  | k + 1 => by
    funext s a m
    have ih := knotCall2CE_eq_SE (T := T) (widths := widths) (N := N) hsrc E fns k
    simp only [knotCall2CE, knotCall2SE, ih]
    by_cases hs : s = sym "pg_alloc"
    · simp [hs]
    · by_cases hs2 : s = sym "pg_apply_1"
      · subst hs2; simp only [if_neg hs, ite_true]
      · simp only [hs, hs2, ite_false]
        cases hf : fns.find? (fun fn => sym fn.name == s) with
        | none => rfl
        | some fn =>
          have hg := callGuard_iffP (T := T) (widths := widths) (N := N) hsrc fn s a m
          by_cases hc : GlobalsOK m ∧ ArgsFitM T fn a
          · simp only [hc, hg.mpr hc, and_self, ite_true] <;> rfl
          · have hc' : ¬ CallGuard T (rtOfP ds widths N) (IProg.ofDeclsP ds) fn s a m :=
              fun h => hc (hg.mp h)
            simp only [hc, hc', ite_false]

/-- The names of a program that passes `namesP2` are not runtime entry points. -/
theorem rtNamesOK2_ds {ds : List (Decl .impure)} {widths : List ((Name × Nat) × Nat)} {N : NatRep}
    (hnames : namesP2 ds = true) :
    RtNamesOK (rtOfP ds widths N) (IProg.ofDeclsP ds) ∧ RtCloOK (rtOfP ds widths N) (IProg.ofDeclsP ds) := by
  simp only [namesP2, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hnames
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hrd⟩, hrp⟩ := hnames
  refine ⟨⟨fun g d hd => ?_, fun g ps rt hp => (hrp g hp.2.1).1⟩, fun f hf => ?_⟩
  · obtain ⟨hmem, rfl⟩ := IProg.ofDeclsP_decl hd
    exact (hrd d hmem).1
  · show rtTy (sym (mangle (nameStr f) ++ "._clo")) = none
    rcases hf with ⟨d, hd⟩ | hp
    · obtain ⟨hmem, rfl⟩ := IProg.ofDeclsP_decl hd
      exact rtTy_sym (hrd d hmem).2
    · have hg : f ∈ specPrims := by
        simp only [IProg.ofDeclsP, primsP] at hp
        split at hp
        · rename_i h; simpa using h
        · cases hp
      exact rtTy_sym (hrp f hg).2

/-- **The main theorem with closures, builtins and Lean's runtime**, for a program given by its
    declarations with the builtins of `specPrims`, and the model `knotCall2SE` run on the emitted
    declarations, their companions and the emitted builtins `ps`, with VeIR's interpretation of the
    module at the runtime entry points. Hypotheses: those of `pure_veir_correct2SP`, with
    `RuntimeSpec N (interpretSym M) ps` as the only hypothesis on the runtime. -/
theorem pure_veir_correct2SR {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ds : List (Decl .impure)} {ns cs ps : List Name}
    {widths : List ((Name × Nat) × Nat)} {m₀ : MemoryState}
    (N : NatRep) (hrt : RuntimeSpec N (interpretSym M) ps)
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
    (∀ k, OkOrFail (knotCall2SE T (interpretSym M) (fns2P (IProg.ofDeclsP ds) ds ns cs ps) k
        (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths N) r.1 rt v rv) ∧
    (∀ k r, knotCall2SE T (interpretSym M) (fns2P (IProg.ofDeclsP ds) ds ns cs ps) k
        (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths N) r.1 rt v rv) := by
  have e := knotCall2CE_eq_SE (T := T) (widths := widths) (N := N) hsrc (interpretSym M)
    (fns2P (IProg.ofDeclsP ds) ds ns cs ps)
  have := pure_veir_correct2CE (M := M) (m₀ := m₀) (R := rtOfP ds widths N) hptr hint (rtOfP_rar ds widths)
    (fun _ _ _ => rfl) (rtOfP_arAll har) (knotLinked2P_ds hrt.toPlatform hfrag hnames hcs)
    (rtNamesOK2_ds hnames).1 (rtNamesOK2_ds hnames).2 hrt.models (shapesB_sound hsh)
    (RtHandlers.applyLinkCP_lit hptr.choose_spec halloc hshA) halloc hheap hsig h
  simp only [e] at this
  exact this

end PureVeir.Proof
