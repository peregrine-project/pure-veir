module

public import PureVeir.Proof.SimDeclCfg
public import PureVeir.Proof.SimDeclCfgT
public import PureVeir.Proof.SimProg

/-!
# The link of functions of several blocks

The straight-line simulation development left `FuncLink` (VeIR's `interpretSym` agrees with `runFunc`, one block) open and did not
state its multi-block form. `FuncLinkCFG M T fn` is that form for `runFuncCFG`, for terminating
model runs: a run of the emitted function by `runFuncCFG` at some fuel that returns `r` is VeIR's
run of the parsed function.

Why only terminating runs: VeIR's `interpretBlockCFG` is a `partial_fixpoint` whose least element
is `ub none` (`Interp`'s order: a run that never terminates is UB), while `runFrom` maps the
exhaustion of its fuel to `fail none`. The simulation theorems of this file hold at every fuel
(`OkOrFail`, failure allowed), so they say nothing about the termination of the target run; an
unconditional link `∀ fuel, OkOrFail (runFuncCFG …) Q → OkOrFail (interpretSym …) Q` is false
for a diverging function. `compileDecl_cfg_interp` and `compileDecl_loop_interp` therefore
transfer the result to `interpretSym` for every terminating model run.

`FuncLinkCFG` is not proved: it needs (1) the correspondence between the printed `MModule` and
VeIR's parsed `ModuleEnv` (blocks, block arguments, operations: the same open step as the straight-line simulation
`FuncLink`), and (2) that VeIR's `interpretBlockCFG` unfolds one block at a time as `runFrom`
does, which follows from its fixpoint equation once (1) gives the block of a label.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The parameter types of the compiled function are the representations of the declaration's
    parameter types. -/
theorem compileDecl_params {Pg : IProg} {ms ms' : ModState} {d : Decl .impure} {fn : MFunc}
    {ps : List RTy} (hps : d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps)
    {N bit : Bool} (h : Compiler.compileDecl Pg ms d N bit = .ok (fn, ms')) : fn.params = ps.map RTy.mty := by
  unfold Compiler.compileDecl at h
  split at h
  · rename_i body hb
    simp only [bind, Except.bind, pure, Except.pure, hps] at h
    split at h
    · cases h
    split at h
    · cases h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  · cases h

/-- `iw` as a VeIR type. -/
theorem conforms_intT {τ : TypeAttr} {w : Nat} {sg : IntegerType.Signedness}
    (h : τ.val = .integerType ⟨w, sg⟩) (x : LLVM.Int w) :
    (RuntimeValue.int w x).Conforms τ := by
  obtain ⟨val, pf⟩ := τ
  simp only at h; subst h
  simp [RuntimeValue.Conforms]

/-- `!llvm.ptr` as a VeIR type. -/
theorem conforms_addrT {τ : TypeAttr} {pa : LLVM.PointerType}
    (h : τ.val = .llvmPointerType pa) (p : LLVM.Ptr) : (RuntimeValue.addr p).Conforms τ := by
  obtain ⟨val, pf⟩ := τ
  simp only at h; subst h
  simp [RuntimeValue.Conforms]

/-- An object value is realised by a pointer, which conforms to `!llvm.ptr`. -/
theorem rv_conforms_obj {R : RtCtx} {m : MemoryState} {T : MTy → TypeAttr}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    {v : IVal} {rv : RuntimeValue} (h : Rv R m .obj v rv) : rv.Conforms (T .ptr) := by
  match rv, h with
  | .addr (.val p), _ => exact conforms_addrT hT _

/-- A value related at a representation conforms to the VeIR type of that representation. -/
theorem rv_conforms {R : RtCtx} {m : MemoryState} {T : MTy → TypeAttr} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    {t : RTy} {v : IVal} {rv : RuntimeValue} (h : Rv R m t v rv) : rv.Conforms (T t.mty) := by
  cases t with
  | obj =>
    match rv, h with
    | .addr (.val p), _ => exact conforms_addrT hT _
  | u w =>
    obtain ⟨sg, hsg⟩ := hTi w
    match v, rv, h with
    | .num n, .int w' (.val b), h =>
      obtain ⟨rfl, -⟩ := h
      exact conforms_intT hsg _
    | .erased, .int w' (.val b), h =>
      obtain ⟨rfl, -⟩ := h
      exact conforms_intT hsg _

/-- The arguments conform to the parameter types of the function. The model's `bindArgs` binds
    any values; VeIR's `setArgumentValues?` rejects values that do not conform to the types of the
    entry block's arguments, so the link of a function holds for arguments of its parameter types
    (which is what a caller of the compiled module passes: `rv_conforms` derives it from the
    value relation `Rv`). -/
def ArgsFitM (T : MTy → TypeAttr) (fn : MFunc) (args : Array RuntimeValue) : Prop :=
  args.size = fn.params.length ∧
    ∀ j (h1 : j < args.size) (h2 : j < fn.params.length), (args[j]).Conforms (T fn.params[j])

/-- `ArgsFitM` for the arguments of a run of a compiled declaration: the parameter types of the
    compiled function are the representations of the declaration's parameter types
    (`compileDecl_params`), so conformance of the arguments at those representations is enough. -/
theorem argsFitM_of_rv {T : MTy → TypeAttr} {Pg : IProg} {ms ms' : ModState} {d : Decl .impure}
    {fn : MFunc} {tys : List RTy} {vs : List IVal} {args : List RuntimeValue}
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    {N bit : Bool} (hc : Compiler.compileDecl Pg ms d N bit = .ok (fn, ms'))
    (hlen : vs.length = d.params.size) (hargs : args.length = d.params.size)
    (hconf : ∀ j (h1 : j < vs.length) (h2 : j < args.length) (h3 : j < tys.length),
      (args[j]).Conforms (T (tys[j]).mty)) :
    ArgsFitM T fn args.toArray := by
  have hp : fn.params = tys.map RTy.mty := compileDecl_params htys hc
  have hl : tys.length = d.params.size := by
    rw [mapM_rtyOf_length _ _ htys]; simp
  refine ⟨by simp [hp, hargs, hl], fun j h1 h2 => ?_⟩
  have h1' : j < args.length := by simpa using h1
  have h3 : j < tys.length := by simpa [hp] using h2
  have hg : fn.params[j] = (tys[j]).mty := by simp [hp]
  rw [show args.toArray[j] = args[j] from by simp, hg]
  exact hconf j (by omega) h1' h3

/-- The open multi-block link of one function of the compiled module, for terminating runs and
    arguments of the function's parameter types. -/
def FuncLinkCFG {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr) (fn : MFunc) :
    Prop :=
  ∀ args m f r, ArgsFitM T fn args → runFuncCFG T (interpretSym M) f fn args m = .ok r →
    interpretSym M (sym fn.name) args m = .ok r

/-- Through VeIR's `interpretSym`: a terminating model run of a compiled declaration of the
    fragment is VeIR's run, and its result is related to the λpure result. -/
theorem compileDecl_cfg_interp {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    {sg64 : IntegerType.Signedness} (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {sg32 : IntegerType.Signedness} (hT32 : (T (.i 32)).val = .integerType ⟨32, sg32⟩)
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {Γ : Ctx} {Δ : FVarId → Option (List RTy)} (hC : CodeOK R Pg none Δ .obj Γ body) (hΓp : ∀ p ∈ d.params.toList, Γ p.fvarId = some .obj) (hself : hasSelfTail d.name body = false)
    (hps : ∀ p ∈ d.params.toList, rtyOf p.type = .ok .obj) (hr : rtyOf d.type = .ok .obj)
    (hc : Compiler.compileDecl Pg ms d false R.bitTag = .ok (fn, ms')) (hlink : FuncLinkCFG M T fn)
    {vs : List IVal} {args : List RuntimeValue} {m : MemoryState} {w : IVal} {kf : Nat}
    (hlen : vs.length = d.params.size) (hargs : args.length = d.params.size)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < args.length), Rv R m .obj vs[j] args[j])
    (hinv : HeapInv m)
    (hsrc : evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w)
    (hsok : SrcOK R Pg d.name kf (bindParams [] (declParams d) vs) body)
    (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < kf → CallSpec R Pg (interpretSym M) g k)
    (hcsT : ∀ g d ps rt', FSig Pg g d ps rt' → ∀ k, k < kf →
      CallSpecT R Pg (interpretSym M) g ps rt' k)
    (hap : ∀ k, k < kf → ApplySpec R Pg (interpretSym M) k)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16) (hpm : PapMem R Pg m)
    {f : Nat} {r : MemoryState × Array RuntimeValue}
    (hrun : runFuncCFG T (interpretSym M) f fn args.toArray m = .ok r) :
    interpretSym M (sym (mangle (nameStr d.name))) args.toArray m = .ok r ∧
      Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 .obj w rv := by
  rw [← compileDecl_name hc]
  refine ⟨hlink _ _ _ _ ?_ hrun, ?_⟩
  · exact argsFitM_of_rv (mapM_rtyOf hps) hc hlen hargs (fun j h1 h2 h3 => by
      rw [show (d.params.toList.map fun _ => RTy.obj)[j] = RTy.obj from by simp]
      exact rv_conforms_obj hT (hrel j h1 h2))
  rcases compileDecl_cfg_correct hT hcall hT8 hT64 hT16 hT32 hbody hC hΓp hself hps hr hc hlen hargs hrel hinv hsrc hsok
    hcs hcsT hap hRar hRclo har16 hpm f with ⟨op, hf⟩ | ⟨a, ha, hq⟩
  · rw [hrun] at hf; cases hf
  · rw [hrun] at ha; cases ha; exact hq

/-- Through VeIR's `interpretSym`, with self tail calls. -/
theorem compileDecl_loop_interp {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    {sg64 : IntegerType.Signedness} (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {sg32 : IntegerType.Signedness} (hT32 : (T (.i 32)).val = .integerType ⟨32, sg32⟩)
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {Γ : Ctx} {rt : RTy} {Δ : FVarId → Option (List RTy)} (hC : CodeOK R Pg (some (d.name, d.params.toList.map fun _ => RTy.obj)) Δ rt Γ body) (hΓp : ∀ p ∈ d.params.toList, Γ p.fvarId = some .obj) (hself : hasSelfTail d.name body = true)
    (hd : Pg.decl? d.name = some d)
    (hps : ∀ p ∈ d.params.toList, rtyOf p.type = .ok .obj) (hr : rtyOf d.type = .ok rt)
    (hc : Compiler.compileDecl Pg ms d false R.bitTag = .ok (fn, ms')) (hlink : FuncLinkCFG M T fn)
    {vs : List IVal} {args : List RuntimeValue} {m : MemoryState} {w : IVal} {kf : Nat}
    (hlen : vs.length = d.params.size) (hargs : args.length = d.params.size)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < args.length), Rv R m .obj vs[j] args[j])
    (hinv : HeapInv m)
    (hsrc : callDecl Pg kf d.name vs = .ok w)
    (hsok : SrcOK R Pg d.name kf (bindParams [] (declParams d) vs) body)
    (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < kf → CallSpec R Pg (interpretSym M) g k)
    (hcsT : ∀ g d ps rt', FSig Pg g d ps rt' → ∀ k, k < kf →
      CallSpecT R Pg (interpretSym M) g ps rt' k)
    (hap : ∀ k, k < kf → ApplySpec R Pg (interpretSym M) k)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16) (hpm : PapMem R Pg m)
    {f : Nat} {r : MemoryState × Array RuntimeValue}
    (hrun : runFuncCFG T (interpretSym M) f fn args.toArray m = .ok r) :
    interpretSym M (sym (mangle (nameStr d.name))) args.toArray m = .ok r ∧
      Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt w rv := by
  rw [← compileDecl_name hc]
  refine ⟨hlink _ _ _ _ ?_ hrun, ?_⟩
  · exact argsFitM_of_rv (mapM_rtyOf hps) hc hlen hargs (fun j h1 h2 h3 => by
      rw [show (d.params.toList.map fun _ => RTy.obj)[j] = RTy.obj from by simp]
      exact rv_conforms_obj hT (hrel j h1 h2))
  rcases compileDecl_loop_correct hT hcall hT8 hT64 hT16 hT32 hbody hC hΓp hself hd hps hr hc hlen hargs hrel hinv hsrc
    hsok hcs hcsT hap hRar hRclo har16 hpm f with ⟨op, hf⟩ | ⟨a, ha, hq⟩
  · rw [hrun] at hf; cases hf
  · rw [hrun] at ha; cases ha; exact hq

/-- `compileDecl_cfg_correctT` (parameters and result of any representation) through VeIR's
    `interpretSym`, for terminating model runs. -/
theorem compileDecl_cfg_interpT {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    {sg64 : IntegerType.Signedness} (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {sg32 : IntegerType.Signedness} (hT32 : (T (.i 32)).val = .integerType ⟨32, sg32⟩)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {Γ : Ctx} {rt : RTy} {Δ : FVarId → Option (List RTy)} (hC : CodeOK R Pg none Δ rt Γ body) {tys : List RTy}
    (hΓp : ∀ j (h1 : j < d.params.size) (h2 : j < tys.length), Γ d.params[j].fvarId = some tys[j])
    (hself : hasSelfTail d.name body = false)
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys) (hr : rtyOf d.type = .ok rt)
    (hc : Compiler.compileDecl Pg ms d false R.bitTag = .ok (fn, ms')) (hlink : FuncLinkCFG M T fn)
    {vs : List IVal} {args : List RuntimeValue} {m : MemoryState} {w : IVal} {kf : Nat}
    (hlen : vs.length = d.params.size) (hargs : args.length = d.params.size)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < args.length) (h3 : j < tys.length), Rv R m tys[j] vs[j] args[j])
    (hinv : HeapInv m)
    (hsrc : evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w)
    (hsok : SrcOK R Pg d.name kf (bindParams [] (declParams d) vs) body)
    (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < kf → CallSpec R Pg (interpretSym M) g k)
    (hcsT : ∀ g d ps rt', FSig Pg g d ps rt' → ∀ k, k < kf →
      CallSpecT R Pg (interpretSym M) g ps rt' k)
    (hap : ∀ k, k < kf → ApplySpec R Pg (interpretSym M) k)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16) (hpm : PapMem R Pg m)
    {f : Nat} {r : MemoryState × Array RuntimeValue}
    (hrun : runFuncCFG T (interpretSym M) f fn args.toArray m = .ok r) :
    interpretSym M (sym (mangle (nameStr d.name))) args.toArray m = .ok r ∧
      Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt w rv := by
  rw [← compileDecl_name hc]
  refine ⟨hlink _ _ _ _ ?_ hrun, ?_⟩
  · exact argsFitM_of_rv htys hc hlen hargs (fun j h1 h2 h3 => by
      exact rv_conforms hT hTi (hrel j h1 h2 h3))
  rcases compileDecl_cfg_correctT hT hcall hT8 hT64 hT16 hT32 hbody hC hΓp hself htys hr hc hlen hargs
    hrel hinv hsrc hsok hcs hcsT hap hRar hRclo har16 hpm f with ⟨op, hf⟩ | ⟨a, ha, hq⟩
  · rw [hrun] at hf; cases hf
  · rw [hrun] at ha; cases ha; exact hq

/-- `compileDecl_loop_correctT` (self tail calls, parameters and result of any representation)
    through VeIR's `interpretSym`, for terminating model runs. -/
theorem compileDecl_loop_interpT {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    {sg64 : IntegerType.Signedness} (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {sg32 : IntegerType.Signedness} (hT32 : (T (.i 32)).val = .integerType ⟨32, sg32⟩)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {Γ : Ctx} {rt : RTy} {rts : List RTy}
    {Δ : FVarId → Option (List RTy)} (hC : CodeOK R Pg (some (d.name, rts)) Δ rt Γ body)
    (hΓp : ∀ j (h1 : j < d.params.size) (h2 : j < rts.length), Γ d.params[j].fvarId = some rts[j])
    (hself : hasSelfTail d.name body = true) (hd : Pg.decl? d.name = some d)
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok rts) (hr : rtyOf d.type = .ok rt)
    (hc : Compiler.compileDecl Pg ms d false R.bitTag = .ok (fn, ms')) (hlink : FuncLinkCFG M T fn)
    {vs : List IVal} {args : List RuntimeValue} {m : MemoryState} {w : IVal} {kf : Nat}
    (hlen : vs.length = d.params.size) (hargs : args.length = d.params.size)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < args.length) (h3 : j < rts.length),
      Rv R m rts[j] vs[j] args[j])
    (hinv : HeapInv m)
    (hsrc : callDecl Pg kf d.name vs = .ok w)
    (hsok : SrcOK R Pg d.name kf (bindParams [] (declParams d) vs) body)
    (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < kf → CallSpec R Pg (interpretSym M) g k)
    (hcsT : ∀ g d ps rt', FSig Pg g d ps rt' → ∀ k, k < kf →
      CallSpecT R Pg (interpretSym M) g ps rt' k)
    (hap : ∀ k, k < kf → ApplySpec R Pg (interpretSym M) k)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16) (hpm : PapMem R Pg m)
    {f : Nat} {r : MemoryState × Array RuntimeValue}
    (hrun : runFuncCFG T (interpretSym M) f fn args.toArray m = .ok r) :
    interpretSym M (sym (mangle (nameStr d.name))) args.toArray m = .ok r ∧
      Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt w rv := by
  rw [← compileDecl_name hc]
  refine ⟨hlink _ _ _ _ ?_ hrun, ?_⟩
  · exact argsFitM_of_rv htys hc hlen hargs (fun j h1 h2 h3 => by
      exact rv_conforms hT hTi (hrel j h1 h2 h3))
  rcases compileDecl_loop_correctT hT hcall hT8 hT64 hT16 hT32 hbody hC hΓp hself hd htys hr hc hlen
    hargs hrel hinv hsrc hsok hcs hcsT hap hRar hRclo har16 hpm f with ⟨op, hf⟩ | ⟨a, ha, hq⟩
  · rw [hrun] at hf; cases hf
  · rw [hrun] at ha; cases ha; exact hq

end PureVeir.Proof
