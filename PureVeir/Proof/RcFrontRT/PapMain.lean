module

public import PureVeir.Proof.RcFrontRT.Pap
public import PureVeir.Proof.RcFrontRT.Prog
public import PureVeir.Proof.RcRlink.Flow
import all PureVeir.Compiler.RC
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# A main function that builds one closure and returns it

* `PapMain`, `papMainB`: the declaration `f` without parameters is `let y := pap g; return y`, and the check of it.
* **`papMain_run`**: the emitted code of such a declaration returns the closure, within `papCost 0`, if the memory has the symbol of `g`.
* `pap_no_symbol`: without the symbol the code of `pap` does not return. So the premise is needed.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet.Tok

open PureVeir.Proof.RcMain.Free
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Live.Reu (isObjTy isObjTy_sound)

attribute [local instance] rankAny

/-- `let y := pap g; init y; return y`. -/
def papBody (d : LetDecl .impure) : Code .impure :=
  .let d (RC.mkInit d.fvarId (RC.initWord cloTag 0 (cloObjOff 0)) (.return d.fvarId))

/-- **The declaration `fd` of `f` has no parameters, builds the closure of `g` and returns it.** -/
structure PapMain (Pg : IProg) (f g : Name) (fd : Decl .impure) (d : LetDecl .impure) : Prop where
  decl : Pg.decl? f = some fd
  val : fd.value = .code (papBody d)
  params : fd.params = #[]
  pap : d.value = .pap g #[]
  ty : rtyOf d.type = .ok .obj

/-- The check of `PapMain`. -/
def papMainB (Pg : IProg) (f g : Name) : Bool :=
  match Pg.decl? f with
  | some fd => fd.params.isEmpty && match fd.value with
    | .code (.let d (.inc y w false true (.return z) _)) => match d.value with
      | .pap g' args _ => decide (g' = g) && args.isEmpty && isObjTy d.type && decide (y = d.fvarId) && decide (z = d.fvarId) &&
          decide (w = RC.initWord cloTag 0 (cloObjOff 0))
      | _ => false
    | _ => false
  | none => false

theorem papMainB_sound {Pg : IProg} {f g : Name} (h : papMainB Pg f g = true) : ∃ fd d, PapMain Pg f g fd d := by
  unfold papMainB at h
  split at h
  · rename_i fd hd
    obtain ⟨h1, h⟩ := Bool.and_eq_true_iff.1 h
    split at h
    · rename_i d y w z _ hv
      split at h
      · rename_i g' args _ hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨rfl, h2⟩, h3⟩, rfl⟩, rfl⟩, rfl⟩ := h
        exact ⟨fd, d, hd, hv, by simpa using h1, by rw [hp, show args = #[] by simpa using h2], isObjTy_sound h3⟩
      · cases h
    · cases h
  · cases h

/-- The value of such a declaration. -/
theorem PapMain.call {Pg : IProg} {f g : Name} {fd : Decl .impure} {d : LetDecl .impure} (h : PapMain Pg f g fd d) {ar : Nat}
    (har : Pg.arity? g = some ar) (h0 : 0 < ar) (n : Nat) : callDecl Pg (n + 5) f [] = .ok (.pap g []) := by
  simp [callDecl, h.decl, h.val, h.params, papBody, RC.mkInit, evalCode, h.pap, evalLet, argVals, har, h0, bindParams, declParams,
    IEnv.find?, Res.ofOption, bind, Res.bind, pure]

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- **Without the symbol the code of `pap` fails**: its first operation after the allocation reads the address of the companion. -/
theorem pap_no_symbol {p s : String} {ar nf n : Nat} {regs : Regs} {m : MemoryState} (h : m.pointerToGlobal (sym s) = none) (Q) :
    ¬ OkOrFail (execOps T call (papHeadOps p s ar nf n) (regs, m)) Q := by
  rintro ⟨a, ha, -⟩
  simp [papHeadOps, execOps_cons, execOp, h] at ha

/-- What `compileDecl` gives for a declaration without parameters. The body is a variable, so that the kernel does not unfold the generator. -/
theorem compileDecl_closed {Pg : IProg} {ms ms' : ModState} {fd : Decl .impure} {fn : MFunc} {c : Code .impure} (hval : fd.value = .code c)
    (hpar : fd.params = #[]) (hr : rtyOf fd.type = .ok .obj) (hself : hasSelfTail fd.name c = false)
    (hc : Compiler.compileDecl Pg ms fd false = .ok (fn, ms')) :
    ∃ (fs' : FnState) (ms'' : ModState), (genCode { vars := {} } c : GenM Unit)
        { prog := Pg, self := fd.name, selfParams := [], selfRet := RTy.obj, loop := none, applyN := false } { curArgs := [] } ms = .ok (((), fs'), ms'') ∧
      fn = { name := mangle (nameStr fd.name), params := [], ret := RTy.obj.mty, blocks := fs'.blocks.toList } := by
  unfold Compiler.compileDecl at hc
  simp only [hval, hpar, hr, hself, Bool.false_eq_true, ite_false, runFn, List.mapM_nil, pure_bind, List.zip_nil_left, List.foldl_nil] at hc
  simp only [bind, Except.bind, pure, Except.pure] at hc
  split at hc
  · cases hc
  rename_i res hres
  simp only [Except.ok.injEq, Prod.mk.injEq] at hc
  obtain ⟨rfl, -⟩ := hc
  split at hres
  · cases hres
  rename_i v0 hv0
  simp only [Except.ok.injEq] at hres
  subst hres
  obtain ⟨⟨u, fs'⟩, ms''⟩ := v0
  exact ⟨fs', ms'', hv0, rfl⟩

/-- **A function without parameters from the rule for its body.** The generator is a variable, so that the kernel does not unfold it. -/
theorem run_closed {g : GenM Unit} {ctx : FnCtx} {ms ms' : ModState} {fs' : FnState} {m : MemoryState}
    {Q : RuntimeValue → MemoryState → Prop} {s : String} {t : MTy}
    (hCT : RcRet.CTriple ctx T call g (fun _ n r m' => n = 0 ∧ r = (fun _ => none) ∧ m' = { m with depth := m.depth + 1 }) Q)
    (h : g ctx { curArgs := [] } ms = .ok (((), fs'), ms')) (n : Nat) :
    OkOrFail (runFuncCFG T call n { name := s, params := [], ret := t, blocks := fs'.blocks.toList } #[] m)
      fun r => ∃ rv m', r = (m'.popFrame m.depth, #[rv]) ∧ Q rv m' := by
  obtain ⟨-, new, term, more, hbk, hl, hs⟩ := hCT _ _ _ _ h
  have hbs : fs'.blocks.toList = closeBlock (FnState.mk 0 #[] "entry" [] #[]) new term :: more := by
    rw [hbk]; simp only [Array.toList_append, Array.toList_push, List.nil_append, List.singleton_append]
  have hs0 := hs fs'.blocks.toList (by rw [hbs]; exact resolves_entry entry_not_new hl) _ _ ⟨rfl, rfl, rfl⟩ n
  simp only [runFuncCFG]
  rw [hbs] at hs0 ⊢
  simp only [closeBlock, bindArgs, Array.toList_append, List.nil_append] at hs0 ⊢
  exact hs0.bind fun s hs => OkOrFail.ok ⟨_, _, rfl, hs⟩

theorem papCost_sub(k : Bud) : k ≤ papCost 0 + k - papCost 0 := by
  constructor
  · rw [Bud.sub_r, Bud.add_r]; omega
  · rw [Bud.sub_b, Bud.add_b]; omega

variable [NumM] [LiveB] [LimB]

/-- The body of such a declaration, as a rule. -/
theorem papMain_body (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) {R : RtCtx} [NoKinds R] {Pg : IProg} {g : Name}
    {d : LetDecl .impure} (hp : d.value = .pap g #[]) (hty : rtyOf d.type = .ok .obj) {ctx : FnCtx} (hcp : ctx.prog = Pg)
    (hcr : ctx.selfRet = .obj)
    {gd : Decl .impure} {ps : List RTy} {rt : RTy} (hsig : SigT Pg g gd ps rt)
    (hclo : R.cloSym g = sym (mangle (nameStr g) ++ "._clo")) (hRg : R.arity g = ps.length) (har : R.arity g < 2 ^ 16)
    (hpos : 0 < ps.length) {K U G : List CEnt} {Tx : List Nat} {k : Bud} {m m₀ : MemoryState} {D : List Nat}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hgl : GlobalsOK m₀) (hsym : (m₀.globals[R.cloSym g]?).isSome)
    (hch : CHeap K U m G Tx) (hcl : CClosed G Tx) (hb : Fits G Tx (papCost 0 + k) m) :
    CTriple ctx T call (genCode { vars := {} } (papBody d))
      (fun _ n r m' => n = 0 ∧ r = (fun _ => none) ∧ m' = { m with depth := m.depth + 1 })
      (CntPostE R K G Tx m₀ Tx k (.pap g [])) := by
  letI : BorB := ⟨[], G, Tx, K⟩
  have h1 := sim_pap_cntJ (ctx := ctx) (T := T) (Φ := fun _ => True) (U := U) (env := { vars := {} }) (ρ := []) (O := []) (V := [])
    (W := []) (Tx := Tx) (B := papCost 0 + k) (k := .return d.fvarId) (xs := []) (vs := [])
    (Q := CntPostE R K G Tx m₀ Tx k (.pap g [])) hal hcp hp hty hsig hclo hRg har hsym rfl .nil (by simp) hpos (by simp) (by simp)
    List.not_mem_nil (by simp) ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩ fun r => CTripleJ.liftU fun U' =>
      CTripleJ.of_CTriple (CTriple.conseq (sim_ret_cnt (ctx := ctx) (q := r) (w := .pap g []) hcr (by simp) (by simp [IEnv.find?]) trivial)
        (fun _ _ _ _ h => h) fun rv m' h => ⟨U', h.budget (papCost_sub k)⟩)
  refine CTriple.conseq h1 ?_ fun _ _ h => h
  rintro bs n r m' ⟨rfl, rfl, rfl⟩
  exact ⟨trivial, fun x q t h => by simp at h, [], [], .nil, .nil, m₀, D, G, K, hv.depth _, hinv,
    ⟨⟨fun x v _ h => by simp [IEnv.find?] at h, fun y hy => by cases hy⟩, Keep.refl _ _ _, hgl, [], .nil, by simp; exact .refl _⟩,
    hch.frame (DFrame.depth [] m _).base (by simp) (by simp), hcl,
    hb.frame (DFrame.depth [] m _) (Nat.le_succ_of_le hb.arena.depth), fun _ h => by cases h⟩

/-- The state after a body gives the state after the return. -/
theorem retOK_post {R : RtCtx} {K G : List CEnt} {Tx : List Nat} {m₀ m' : MemoryState} {dp : Nat} (hdp : LimB.base ≤ dp) {k : Bud} {w : IVal}
    {rv : RuntimeValue} (h : CntPostE R K G Tx m₀ Tx k w rv m') : RetOK R K G Tx m₀ k w (m'.popFrame dp, #[rv]) := by
  obtain ⟨U', p, hp, hplt, m₀', D', G', K', hv', hinv', ⟨hrw, hext, rfl⟩, hch', hcl', hb', -⟩ := h
  have hrw' : RObj R m₀' w p := by
    rw [hp] at hrw
    have e : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hplt)
    have h0 : RObj R m₀' w (UInt64.ofNat p).toNat := hrw
    rwa [e] at h0
  exact ⟨p, by rw [hp], hplt, U', m₀'.popFrame dp, D', G', hv'.popFrame _, heapInv_popFrame hinv' _,
    hext.ext hv' (fun e he => ⟨_, hch'.obj e he⟩) (extends_popFrame _ _), RObj_mono_ext (extends_popFrame _ _) _ p hrw',
    hch'.frame (DFrame.popFrame [] _ _).base (by simp) (by simp), hcl', hb'.frame (DFrame.popFrame [] _ _) hdp⟩

/-- **The emitted code of a main function that returns a closure**, within one reference and the bytes of the closure. -/
theorem papMain_run (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) {R : RtCtx} [NoKinds R] {Pg : IProg} {f g : Name}
    {fd : Decl .impure} {d : LetDecl .impure} (hm : PapMain Pg f g fd d) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name (papBody d) = false)
    {ms ms' : ModState} {fn : MFunc} (hc : Compiler.compileDecl Pg ms fd false = .ok (fn, ms'))
    {gd : Decl .impure} {ps : List RTy} {rt : RTy} (hsig : SigT Pg g gd ps rt)
    (hclo : R.cloSym g = sym (mangle (nameStr g) ++ "._clo")) (hRg : R.arity g = ps.length) (har : R.arity g < 2 ^ 16)
    (hpos : 0 < ps.length) {K U G : List CEnt} {Tx : List Nat} {k : Bud} {m m₀ : MemoryState} {D : List Nat}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hgl : GlobalsOK m₀) (hsym : (m₀.globals[R.cloSym g]?).isSome)
    (hch : CHeap K U m G Tx) (hcl : CClosed G Tx) (hb : Fits G Tx (papCost 0 + k) m) (n : Nat) :
    OkOrFail (runFuncCFG T call n fn #[] m) fun r => RetOK R K G Tx m₀ k (.pap g []) r := by
  obtain ⟨fs', ms'', hv0, rfl⟩ := compileDecl_closed hm.val hm.params hr hself hc
  exact (run_closed (papMain_body hal hm.pap hm.ty rfl rfl hsig hclo hRg har hpos hv hinv hgl hsym hch hcl hb) hv0 n).mono
    fun r ⟨rv, m', e, h⟩ => e ▸ retOK_post hb.arena.depth h

end PureVeir.Proof.RcRet.Tok
