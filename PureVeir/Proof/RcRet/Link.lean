module

public import PureVeir.Proof.RcRet.Shift
public import PureVeir.Proof.RcRet.Bits
public import PureVeir.Proof.RcRet.DivMod
public import PureVeir.Proof.RcRet.Pow
public import PureVeir.Proof.RcRet.Gcd
public import PureVeir.Proof.RcRet.Log2
public import PureVeir.Proof.RcRet.KaraMul
public import PureVeir.Proof.RcEval.Kern
import all Veir.Interpreter.Memory

/-!
# The runtime of a module returns

`lowCalls_module`: the functions of the runtime with counts, **as VeIR's interpreter runs them in the module `M`**, meet
the specifications of `RcRet`. There are no levels of fuel: a function of `M` that calls functions of `M` which return,
returns (`passes_run`). The premises are the shape check `cntShapesB` of the parsed module, the handlers of `pg_alloc` and
`pg_free`, and the kernels (`EvalKernels M B`) in memories below `lim ≤ B`.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open PureVeir.Proof.RcMain.Free (CntObj cntRep)
open PureVeir.Proof.RcMain.Free.CntLink (cntTy cntShapesB cntFns_ty cntFns_noInd)
open PureVeir.Proof.RcLink (TOK ConfL RcHandlers)
open PureVeir.Proof.RcEval (EvalKernels)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Mpn PureVeir.Proof.Mpn.Cnt

variable {T : MTy → TypeAttr} {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {lim B : Nat}

/-! ## Typed values -/

theorem tokP (hT : TOK T) (p : LLVM.Ptr) : (RuntimeValue.addr p).Conforms (T .ptr) := by
  obtain ⟨_, h⟩ := hT.ptr; exact conforms_addrT h p

theorem tokI (hT : TOK T) (w : Nat) (x : LLVM.Int w) : (RuntimeValue.int w x).Conforms (T (.i w)) := by
  obtain ⟨_, h⟩ := hT.int w; exact conforms_intT h x

/-- One result of type `t`. -/
def Res1 (T : MTy → TypeAttr) (t : MTy) (rs : Array RuntimeValue) : Prop := ∃ v, rs = #[v] ∧ v.Conforms (T t)

theorem Res1.conf {t : MTy} {rs : Array RuntimeValue} (h : Res1 T t rs) : RsConform T t rs := by
  obtain ⟨v, rfl, h⟩ := h
  intro rv hrv
  simp only [List.mem_singleton] at hrv
  exact hrv ▸ h

theorem res_p (hT : TOK T) {rs : Array RuntimeValue} {a : Nat} (h : rs = #[argPtr a]) : Res1 T .ptr rs :=
  ⟨_, h, tokP hT _⟩
theorem res_w (hT : TOK T) {rs : Array RuntimeValue} {a : Nat} (h : rs = #[argWord a]) : Res1 T (.i 64) rs :=
  ⟨_, h, tokI hT _ _⟩

/-- What `f` returns on typed arguments, with a typed result, `g` returns. -/
def Passes (T : MTy → TypeAttr) (ps : List MTy) (t : MTy) (f g : Ext) : Prop :=
  ∀ (a : Array RuntimeValue) (m : MemoryState) (Q : MemoryState × Array RuntimeValue → Prop), ConfL T ps a.toList →
    (∀ r, Q r → Res1 T t r.2) → OkOrFail (f a m) Q → OkOrFail (g a m) Q

/-- **A function of the module that returns in the model returns in VeIR's interpreter.** -/
theorem passes_run {ty : ByteArray → Option MTy} {fn : MFunc} (hl : FuncLinkMask M T ty fn)
    (hty : ∀ t, ty (sym fn.name) = some t → t = fn.ret) (F : Nat) :
    Passes T fn.params fn.ret (runFuncCFG T (maskOracle M T ty) F fn) (maskOracle M T ty (sym fn.name)) := by
  rintro a m Q ha hQ ⟨r, h1, h2⟩
  obtain ⟨F', h3⟩ := runFuncCFG_lim h1
  refine ⟨r, RcLink.mask_ok (hl a m F' r ha.fit h3) fun t ht => ?_, h2⟩
  rw [hty t ht]; exact (hQ r h2).conf

theorem mask_interp {ty : ByteArray → Option MTy} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {Q : MemoryState × Array RuntimeValue → Prop} (h : OkOrFail (maskOracle M T ty s a m) Q) :
    OkOrFail (interpretSym M s a m) Q := by
  obtain ⟨r, h1, h2⟩ := h
  exact ⟨r, mask_oracleLe M T ty _ _ _ _ h1, h2⟩

/-! ## Each specification passes -/

section Pass
variable {f g : Ext} (hT : TOK T)
include hT

theorem LenSpecC.pass (hp : Passes T [.ptr] (.i 64) f g) (h : LenSpecC f) : LenSpecC g :=
  fun m a ls h1 h2 h3 h4 => hp _ _ _ ⟨tokP hT _, trivial⟩ (fun _ e => by cases e; exact res_w hT rfl) (h m a ls h1 h2 h3 h4)

theorem LowSpecC.pass (hp : Passes T [.ptr] (.i 64) f g) (h : LowSpecC f) : LowSpecC g :=
  fun m a ls h1 h2 h3 h4 => hp _ _ _ ⟨tokP hT _, trivial⟩ (fun _ e => by cases e; exact res_w hT rfl) (h m a ls h1 h2 h3 h4)

theorem LimbsSpecC.pass (hp : Passes T [.ptr, .ptr] .ptr f g) (h : LimbsSpecC f) : LimbsSpecC g :=
  fun m a buf ls h1 h2 h3 h4 h5 => hp _ _ _ ⟨tokP hT _, tokP hT _, trivial⟩ (fun r e => by
    rcases e with ⟨-, d, e, -⟩ | ⟨e, -⟩ <;> exact res_p hT e) (h m a buf ls h1 h2 h3 h4 h5)

theorem ScanSpec.pass {st : Nat → Nat → Nat × Nat} {P : Nat → Prop}
    (hp : Passes T [.ptr, .ptr, .i 64, .i 64] (.i 64) f g) (h : ScanSpec st P f) : ScanSpec st P g :=
  fun m rp sp n c xs h1 h2 h3 h4 h5 h6 h7 =>
    hp _ _ _ ⟨tokP hT _, tokP hT _, tokI hT _ _, tokI hT _ _, trivial⟩ (fun _ e => res_w hT e.1)
      (h m rp sp n c xs h1 h2 h3 h4 h5 h6 h7)

theorem CmpWordsSpec.pass (hp : Passes T [.ptr, .ptr, .i 64] (.i 64) f g) (h : CmpWordsSpec f) : CmpWordsSpec g :=
  fun m ap bp n as bs h1 h2 h3 h4 h5 h6 => hp _ _ _ ⟨tokP hT _, tokP hT _, tokI hT _ _, trivial⟩
    (fun _ e => by cases e; exact res_w hT rfl) (h m ap bp n as bs h1 h2 h3 h4 h5 h6)

theorem ZeroSpec.pass (hp : Passes T [.ptr, .i 64] (.i 64) f g) (h : ZeroSpec f) : ZeroSpec g :=
  fun m rp n h1 h2 h3 => hp _ _ _ ⟨tokP hT _, tokI hT _ _, trivial⟩ (fun _ e => res_w hT e.1) (h m rp n h1 h2 h3)

theorem Div2Spec.pass (hp : Passes T [.i 64, .i 64, .i 64] (.i 64) f g) (h : Div2Spec f) : Div2Spec g :=
  fun m hi lo d h1 h2 h3 h4 => hp _ _ _ ⟨tokI hT _ _, tokI hT _ _, tokI hT _ _, trivial⟩
    (fun _ e => by cases e; exact res_w hT rfl) (h m hi lo d h1 h2 h3 h4)

theorem ClzSpec.pass (hp : Passes T [.i 64] (.i 64) f g) (h : ClzSpec f) : ClzSpec g :=
  fun m v h1 h2 h3 => hp _ _ _ ⟨tokI hT _ _, trivial⟩ (fun _ e => by cases e; exact res_w hT rfl) (h m v h1 h2 h3)

theorem DivWordSpec.pass (hp : Passes T [.ptr, .ptr, .i 64, .i 64] (.i 64) f g) (h : DivWordSpec f) : DivWordSpec g :=
  fun m qp ap v as h1 h2 h3 h4 h5 h6 h7 =>
    hp _ _ _ ⟨tokP hT _, tokP hT _, tokI hT _ _, tokI hT _ _, trivial⟩ (fun _ e => res_w hT e.1)
      (h m qp ap v as h1 h2 h3 h4 h5 h6 h7)

theorem Shl1Spec.pass (hp : Passes T [.ptr, .ptr, .i 64, .i 64] (.i 64) f g) (h : Shl1Spec lim f) : Shl1Spec lim g :=
  fun m rp sp sh as h1 h2 h3 h4 h5 h6 h7 =>
    hp _ _ _ ⟨tokP hT _, tokP hT _, tokI hT _ _, tokI hT _ _, trivial⟩ (fun _ e => res_w hT e.1)
      (h m rp sp sh as h1 h2 h3 h4 h5 h6 h7)

theorem DigitSpec.pass (hp : Passes T [.ptr, .ptr, .i 64, .ptr] (.i 64) f g) (h : DigitSpec lim f) :
    DigitSpec lim g :=
  fun m up vp tp u v h1 => hp _ _ _ ⟨tokP hT _, tokP hT _, tokI hT _ _, tokP hT _, trivial⟩ (fun _ e => res_w hT e.1)
    (h m up vp tp u v h1)

theorem DivLoopSpec.pass (hp : Passes T [.ptr, .i 64, .ptr, .i 64, .ptr, .ptr] (.i 64) f g) (h : DivLoopSpec lim f) :
    DivLoopSpec lim g :=
  fun m up vp qp tp v r xs h1 =>
    hp _ _ _ ⟨tokP hT _, tokI hT _ _, tokP hT _, tokI hT _ _, tokP hT _, tokP hT _, trivial⟩ (fun _ e => res_w hT e.1)
      (h m up vp qp tp v r xs h1)

theorem retN_res {c n : Nat} {m : MemoryState} {r : MemoryState × Array RuntimeValue} (h : RetN lim c m n r) :
    Res1 T .ptr r.2 := by
  obtain ⟨_, _, -, e, -⟩ := h; exact res_p hT e

theorem NatSpecC.pass (hp : Passes T [.ptr, .i 64] .ptr f g) (h : NatSpecC lim f) : NatSpecC lim g :=
  fun c m₀ m L d j s ls h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    hp _ _ _ ⟨tokP hT _, tokI hT _ _, trivial⟩ (fun _ => retN_res hT)
      (h c m₀ m L d j s ls h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)

theorem FreeBigSpec.pass (hp : Passes T [.ptr] .ptr f g) (h : FreeBigSpec lim f) : FreeBigSpec lim g :=
  fun c m₀ m L L' i j p n h1 h2 h3 h4 h5 h6 h7 =>
    hp _ _ _ ⟨tokP hT _, trivial⟩ (fun _ e => res_p hT e.1) (h c m₀ m L L' i j p n h1 h2 h3 h4 h5 h6 h7)

theorem DropSpec.pass (hp : Passes T [.ptr, .ptr] .ptr f g) (h : DropSpec lim f) : DropSpec lim g :=
  fun c m₀ m L L' Lp p x n h1 h2 h3 h4 h5 h6 h7 h8 =>
    hp _ _ _ ⟨tokP hT _, tokP hT _, trivial⟩ (fun _ e => res_p hT e.1) (h c m₀ m L L' Lp p x n h1 h2 h3 h4 h5 h6 h7 h8)

theorem DropSame.pass (hp : Passes T [.ptr, .ptr] .ptr f g) (h : DropSame f) : DropSame g :=
  fun m x h1 h2 => hp _ _ _ ⟨tokP hT _, tokP hT _, trivial⟩ (fun _ e => by cases e; exact res_p hT rfl) (h m x h1 h2)

theorem WordSpecC.pass (hp : Passes T [.i 64] .ptr f g) (h : WordSpecC lim f) : WordSpecC lim g :=
  fun c m x h1 h2 h3 => hp _ _ _ ⟨tokI hT _ _, trivial⟩ (fun _ => retN_res hT) (h c m x h1 h2 h3)

theorem OvfSpecC.pass (hp : Passes T [.i 64, .i 64] .ptr f g) (h : OvfSpecC lim f) : OvfSpecC lim g :=
  fun c m x y h1 h2 h3 => hp _ _ _ ⟨tokI hT _ _, tokI hT _ _, trivial⟩ (fun _ => retN_res hT) (h c m x y h1 h2 h3)

theorem LimbsMulSpecC.pass (hp : Passes T [.ptr, .i 64, .ptr, .i 64] .ptr f g) (h : LimbsMulSpecC lim f) :
    LimbsMulSpecC lim g :=
  fun c m up vp us vs h1 h2 h3 h4 h5 => hp _ _ _ ⟨tokP hT _, tokI hT _ _, tokP hT _, tokI hT _ _, trivial⟩
    (fun _ => retN_res hT) (h c m up vp us vs h1 h2 h3 h4 h5)

theorem FoldSpec.pass (hp : Passes T [.ptr, .ptr, .i 64, .i 64] (.i 64) f g) (h : FoldSpec lim f) : FoldSpec lim g :=
  fun m sp up a b u h1 h2 h3 h4 h5 h6 h7 h8 =>
    hp _ _ _ ⟨tokP hT _, tokP hT _, tokI hT _ _, tokI hT _ _, trivial⟩
      (fun _ e => by obtain ⟨⟨_, e⟩, -⟩ := e; exact res_w hT e) (h m sp up a b u h1 h2 h3 h4 h5 h6 h7 h8)

theorem KaraAt.pass {n : Nat} (hp : Passes T [.ptr, .ptr, .ptr, .i 64, .ptr] (.i 64) f g) (h : KaraAt lim n f) :
    KaraAt lim n g :=
  fun m rp up vp tp u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
    hp _ _ _ ⟨tokP hT _, tokP hT _, tokP hT _, tokI hT _ _, tokP hT _, trivial⟩ (fun _ e => res_w hT e.1)
      (h m rp up vp tp u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14)

theorem MulLongSpec.pass {cut : Nat} (hp : Passes T [.ptr, .ptr, .i 64, .ptr, .i 64, .ptr] (.i 64) f g)
    (h : MulLongSpec lim cut f) : MulLongSpec lim cut g :=
  fun m rp up vp tp un vn u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
    hp _ _ _ ⟨tokP hT _, tokP hT _, tokI hT _ _, tokP hT _, tokI hT _ _, tokP hT _, trivial⟩
      (fun _ e => res_w hT e.1)
      (h m rp up vp tp un vn u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16)

theorem FnC2.pass {P : Nat → Nat → Prop} {bd op : Nat → Nat → Nat} (hp : Passes T [.ptr, .ptr] .ptr f g)
    (h : FnC2 lim f P bd op) : FnC2 lim g P bd op :=
  fun c m x y a b h1 h2 h3 h4 h5 h6 h7 h8 => hp _ _ _ ⟨tokP hT _, tokP hT _, trivial⟩ (fun _ => retN_res hT)
    (h c m x y a b h1 h2 h3 h4 h5 h6 h7 h8)

theorem FnA2.pass {bd op : Nat → Nat → Nat} (hp : Passes T [.ptr, .ptr] .ptr f g)
    (h : FnA2 lim f bd op) : FnA2 lim g bd op :=
  fun c m x y a b h1 h2 h3 h4 h5 h6 h7 h8 => hp _ _ _ ⟨tokP hT _, tokP hT _, trivial⟩ (fun _ e => by
    rcases e with e | ⟨e, -⟩
    · exact retN_res hT e
    · exact res_p hT e.1) (h c m x y a b h1 h2 h3 h4 h5 h6 h7 h8)

theorem NatCmpSpecC.pass (hp : Passes T [.ptr, .ptr] (.i 64) f g) (h : NatCmpSpecC f) : NatCmpSpecC g :=
  fun m x y a b h1 h2 h3 h4 h5 h6 h7 => hp _ _ _ ⟨tokP hT _, tokP hT _, trivial⟩
    (fun _ e => by cases e; exact res_w hT rfl) (h m x y a b h1 h2 h3 h4 h5 h6 h7)

theorem NatCmp2N.pass {N : NatRep} {rel : Nat → Nat → Bool} (hp : Passes T [.ptr, .ptr] (.i 8) f g)
    (h : NatCmp2N N f rel) : NatCmp2N N g rel :=
  fun m p q a b h1 h2 h3 h4 h5 => hp _ _ _ ⟨tokP hT _, tokP hT _, trivial⟩ (fun _ e => ⟨_, e.2, tokI hT _ _⟩)
    (h m p q a b h1 h2 h3 h4 h5)

theorem BoxC1.pass {bd op : Nat → Nat} (hp : Passes T [.ptr] .ptr f g) (h : BoxC1 lim f bd op) : BoxC1 lim g bd op :=
  fun c m x a h1 h2 h3 h4 h5 => hp _ _ _ ⟨tokP hT _, trivial⟩ (fun _ e => by obtain ⟨rfl, -⟩ := e; exact res_p hT rfl)
    (h c m x a h1 h2 h3 h4 h5)

/-- Pointers and words have their types. -/
theorem argsOf_conf : ∀ {ps : List MTy} {vs : List RuntimeValue}, Fft.ArgsOf ps vs → ConfL T ps vs
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | .ptr :: _, _ :: _, ⟨⟨_, e⟩, h⟩ => ⟨e ▸ tokP hT _, argsOf_conf h⟩
  | .i 64 :: _, _ :: _, ⟨⟨_, e⟩, h⟩ => ⟨e ▸ tokI hT _ _, argsOf_conf h⟩
  | .ptr :: _, [], h => h.elim

theorem Passes.sends {ps : List MTy} (hp : Passes T ps (.i 64) f g) : Fft.Sends true ps f g :=
  fun a m Q ha hQ h => hp a m Q (argsOf_conf hT ha) (fun r hr => by obtain ⟨_, e⟩ := hQ r hr; exact res_w hT e) h

end Pass

/-! ## The kernels of the module -/

/-- The kernels as the functions of the runtime call them. -/
theorem kernels_module (hT : TOK T) (hK : EvalKernels M B) (hB : lim ≤ B) :
    LinRun lim kAdd (maskOracle M T cntTy (sym addName)) ∧ LinRun lim kSub (maskOracle M T cntTy (sym subName)) ∧
      MulRun lim (maskOracle M T cntTy (sym mulName)) ∧ ShiftRun lim (maskOracle M T cntTy (sym shiftName)) ∧
      ∀ o : BitOp, BitRun lim o.sem (maskOracle M T cntTy (sym o.kern)) := by
  have hty : ∀ n ∈ [addName, subName, mulName, shiftName, andName, iorName, xorName],
      cntTy (sym n) = some (.i 64) := by decide +kernel
  have ok : ∀ {n : String} {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue},
      n ∈ [addName, subName, mulName, shiftName, andName, iorName, xorName] →interpretSym M (sym n) a m = .ok r → Res1 T (.i 64) r.2 →
      maskOracle M T cntTy (sym n) a m = .ok r := fun hn h hr => RcLink.mask_ok h fun t ht => by
    rw [hty _ hn] at ht; cases ht; exact hr.conf
  refine ⟨fun m rp ap bp as bs n hn hp => ?_, fun m rp ap bp as bs n hn hp => ?_,
    fun m rp up vp us vs hn hp => ?_, fun m rp up us sh lo hn hp => ?_, fun o m rp ap bp as bs n hn hp => ?_⟩
  · obtain ⟨r, h1, h2⟩ := RcEval.okOrFail_ok (hK.runs.add m rp ap bp as bs n hp)
      (hK.add m rp ap bp as bs n (Nat.le_trans hn hB) hp)
    exact ⟨r, ok (by simp) h1 (res_w hT h2.1), h2⟩
  · obtain ⟨r, h1, h2⟩ := RcEval.okOrFail_ok (hK.runs.sub m rp ap bp as bs n hp)
      (hK.sub m rp ap bp as bs n (Nat.le_trans hn hB) hp)
    exact ⟨r, ok (by simp) h1 (res_w hT h2.1), h2⟩
  · obtain ⟨m', x, h0⟩ := hK.mul m rp up vp us vs (Nat.le_trans hn hB) hp
    obtain ⟨r, h1, h2⟩ := RcEval.okOrFail_ok (hK.runs.mul m rp up vp us vs hp) ⟨_, h0⟩
    rw [h0] at h1; cases h1
    exact ⟨_, ok (by simp) h0 ⟨_, rfl, tokI hT _ _⟩, h2⟩
  · obtain ⟨m', x, h0⟩ := hK.shift m rp up us sh lo (Nat.le_trans hn hB) hp
    obtain ⟨r, h1, h2⟩ := RcEval.okOrFail_ok (hK.runs.shift m rp up us sh lo hp) ⟨_, h0⟩
    rw [h0] at h1; cases h1
    exact ⟨_, ok (by simp) h0 ⟨_, rfl, tokI hT _ _⟩, h2⟩
  · obtain ⟨m', x, h0⟩ := hK.bit o m rp ap bp as bs n (Nat.le_trans hn hB) hp
    obtain ⟨r, h1, h2⟩ := RcEval.okOrFail_ok (RcEval.kernelRuns_bit hK.runs o m rp ap bp as bs n hp) ⟨_, h0⟩
    rw [h0] at h1; cases h1
    exact ⟨_, ok (by cases o <;> simp [BitOp.kern]) h0 ⟨_, rfl, tokI hT _ _⟩, h2⟩

/-! ## The functions of the module -/

/-- What the entry points of the runtime call. -/
structure LowCallsC (lim : Nat) (call : CallOracle) : Prop where
  div : DivCallsC lim call
  cmp : NatCmpSpecC (call (sym "pg_nat_cmp"))
  limbsMul : LimbsMulSpecC lim (call (sym "pg_limbs_mul"))
  bigMul : FnC2 lim (call (sym "lean_nat_big_mul")) (fun _ _ => True) mulB (· * ·)
  drop : DropSpec lim (call (sym "pg_num_drop"))
  dropSame : DropSame (call (sym "pg_num_drop"))
  freeBig : FreeBigSpec lim (call (sym "pg_free_big"))

/-- A function of the runtime that returns in the model returns in the module. -/
theorem passes_cnt (hrun : cntShapesB M T = true) {fn : MFunc} (hf : fn ∈ cntFns) (F : Nat := 0) :
    Passes T fn.params fn.ret (runFuncCFG T (maskOracle M T cntTy) F fn) (maskOracle M T cntTy (sym fn.name)) :=
  passes_run (funcLinkMask_of_shaped (funcShapedA_sound' (cntFns_noInd fn hf) (List.all_eq_true.mp hrun fn hf)))
    (fun t ht => by rw [cntFns_ty fn hf] at ht; exact (Option.some.inj ht).symm) F

theorem mask_alloc (hT : TOK T) (hM : RcHandlers M) (a : Array RuntimeValue) (m : MemoryState) :
    maskOracle M T cntTy (sym "pg_alloc") a m = pgAlloc a m := by
  obtain ⟨_, hP⟩ := hT.ptr
  cases h : pgAlloc a m with
  | ok r =>
    refine RcLink.mask_ok ((hM.alloc a m).trans h) fun t ht => ?_
    have : cntTy (sym "pg_alloc") = some .ptr := by decide +kernel
    rw [this] at ht; cases ht; exact pgAlloc_conforms hP h
  | ub o => unfold maskOracle; rw [hM.alloc, h]
  | fail o => unfold maskOracle; rw [hM.alloc, h]

theorem mask_free (hT : TOK T) (hM : RcHandlers M) (a : Array RuntimeValue) (m : MemoryState) :
    maskOracle M T cntTy (sym "pg_free") a m = pgFreeModel a m := by
  cases h : pgFreeModel a m with
  | ok r =>
    refine RcLink.mask_ok ((hM.free a m).trans h) fun t ht => ?_
    have : cntTy (sym "pg_free") = some .ptr := by decide +kernel
    rw [this] at ht; cases ht; exact RcLink.pgFree_conf hT h
  | ub o => unfold maskOracle; rw [hM.free, h]
  | fail o => unfold maskOracle; rw [hM.free, h]

/-- **An oracle that runs the functions of the runtime by itself**: it has the allocator and kernels that return in memories
    below `lim`, and it returns what a function of the runtime returns with it. -/
structure CntSelf (T : MTy → TypeAttr) (lim : Nat) (E : CallOracle) : Prop where
  alloc : ∀ a m, E (sym "pg_alloc") a m = pgAlloc a m
  free : ∀ a m, E (sym "pg_free") a m = pgFreeModel a m
  kern : LinRun lim kAdd (E (sym addName)) ∧ LinRun lim kSub (E (sym subName)) ∧
    MulRun lim (E (sym mulName)) ∧ ShiftRun lim (E (sym shiftName)) ∧ ∀ o : BitOp, BitRun lim o.sem (E (sym o.kern))
  pass : ∀ fn ∈ cntFns, Passes T fn.params fn.ret (runFuncCFG T E 0 fn) (E (sym fn.name))

/-- VeIR's interpreter of a module. -/
theorem cntSelf_module (hT : TOK T) (hM : RcHandlers M) (hrun : cntShapesB M T = true) (hK : EvalKernels M B)
    (hB : lim ≤ B) : CntSelf T lim (maskOracle M T cntTy) :=
  ⟨mask_alloc hT hM, mask_free hT hM, kernels_module hT hK hB, fun _ hf => passes_cnt hrun hf⟩

/-- **The functions below the entry points return.** -/
theorem lowCalls_self {E : CallOracle} (hT : TOK T) (hE : CntSelf T lim E) : LowCallsC lim E := by
  obtain ⟨sg, h64⟩ := hT.int 64
  obtain ⟨pa, hP⟩ := hT.ptr
  obtain ⟨hal, hfr, ⟨k1, k2, k3, k4, k5⟩, ps⟩ := hE
  have hC : CallsC lim E := by
    refine ⟨hal, hfr, k1, k2, ?_, ?_, ?_, ?_, ?_⟩
    · exact (lenFn_specC h64 0).pass hT (ps lenFn (by simp [cntFns, limbFnsC]))
    · exact (limbsFn_specC hP 0).pass hT (ps limbsFn (by simp [cntFns, limbFnsC]))
    · exact (natFnC_spec h64 hal hfr 0).pass hT (ps natFnC (by simp [cntFns, limbFnsC]))
    · exact (incrFn_spec h64 0).pass hT (ps incrFn (by simp [cntFns, limbFnsC]))
    · exact (decrFn_spec h64 0).pass hT (ps decrFn (by simp [cntFns, limbFnsC]))
  have hMC : MulCallsC lim E :=
    ⟨hC, (zeroFn_spec 0).pass hT (ps zeroFn (by simp [cntFns, limbFnsC])),
      (lowFn_specC h64 hP 0).pass hT (ps lowFn (by simp [cntFns, limbFnsC])), k3, k4, k5⟩
  have hc := (cmpWordsFn_spec h64 0).pass hT (ps cmpWordsFn (by simp [cntFns, limbFnsC]))
  have h2 := (div2Fn_spec 0).pass hT (ps div2Fn (by simp [cntFns, limbFnsC]))
  have hZ := (clzFn_spec 0).pass hT (ps clzFn (by simp [cntFns, limbFnsC]))
  have hF := (freeBigFn_spec (lim := lim) hP hfr 0).pass hT (ps freeBigFn (by simp [cntFns, limbFnsC]))
  have hFo := (foldFn_spec hMC.kara 0).pass hT (ps foldFn (by simp [cntFns, recFnsC]))
  have hKa : ∀ n, KaraAt lim n (E (sym karaName)) := fun n => by
    induction n using Nat.strongRecOn with
    | _ n ih =>
      exact (karaFn_at (cut := karaCut) (by decide) (by decide) hMC.kara hFo ih 0).pass hT
        (ps (karaFn karaCut) (by simp [cntFns, recFnsC]))
  have hLo := (mulLongFn_spec (cut := karaCut) (by decide) (by decide) hMC.kara hKa 0).pass hT
    (ps (mulLongFn karaCut) (by simp [cntFns, recFnsC]))
  have hFf : Fft.FftFns true E := Fft.fftFns_next (c := E) (F := 0) h64 (.inr rfl) hMC.zero fun fn hf =>
    ((show ∀ fn ∈ Fft.fftFnsC, fn.ret = .i 64 by decide) fn hf ▸ ps fn (by simp [cntFns, recFnsC, hf]) :
      Passes T fn.params (.i 64) _ _).sends hT
  have hL := (limbsMulFnK_specC hMC hLo ⟨hFf.top, hFf.whole⟩ 0).pass hT (ps (limbsMulFnK karaCut fftCut) (by simp [cntFns, midFnsC]))
  have hG := (digitFn_spec h64 ⟨hMC, h2⟩ 0).pass hT (ps digitFn (by simp [cntFns, midFnsC]))
  exact ⟨⟨hMC, (divWordFn_spec h64 h2 0).pass hT (ps divWordFn (by simp [cntFns, midFnsC])), hZ,
      (shl1Fn_spec hMC 0).pass hT (ps shl1Fn (by simp [cntFns, midFnsC])),
      (divLoopFn_spec hG 0).pass hT (ps divLoopFn (by simp [cntFns, mulFnsC]))⟩,
    (natCmpFn_specC h64 hP hc 0).pass hT (ps natCmpFn (by simp [cntFns, midFnsC])), hL,
    (mulFnC_all hMC hL 0).pass hT (ps mulFnC (by simp [cntFns, mulFnsC])),
    (numDropFn_spec hF 0).pass hT (ps numDropFn (by simp [cntFns, midFnsC])),
    (numDropFn_same 0).pass hT (ps numDropFn (by simp [cntFns, midFnsC])), hF⟩

theorem lowCalls_module (hT : TOK T) (hM : RcHandlers M) (hrun : cntShapesB M T = true) (hK : EvalKernels M B)
    (hB : lim ≤ B) : LowCallsC lim (maskOracle M T cntTy) := lowCalls_self hT (cntSelf_module hT hM hrun hK hB)

/-- **The entry points of the runtime, as VeIR's interpreter runs them in `M`, return** within their bytes. -/
structure Entry (lim : Nat) (E : CallOracle) : Prop where
  add : FnC2 lim (E (sym "lean_nat_big_add")) Big2 addB (· + ·)
  sub : FnC2 lim (E (sym "lean_nat_big_sub")) Big2 subB (· - ·)
  mul : FnC2 lim (E (sym "lean_nat_big_mul")) (fun _ _ => True) mulB (· * ·)
  div : FnA2 lim (E (sym "lean_nat_big_div")) (dmB true) (dmOp true)
  mod : FnA2 lim (E (sym "lean_nat_big_mod")) (dmB false) (dmOp false)
  eq : NatCmp2N cntRep (E (sym "lean_nat_big_eq")) fun a b => decide (a = b)
  lt : NatCmp2N cntRep (E (sym "lean_nat_big_lt")) fun a b => decide (a < b)
  le : NatCmp2N cntRep (E (sym "lean_nat_big_le")) fun a b => decide (a ≤ b)
  word : WordSpecC lim (E (sym "lean_big_usize_to_nat"))
  ovf : OvfSpecC lim (E (sym "lean_nat_overflow_mul"))
  pow : FnC2 lim (E (sym "lean_nat_pow")) (fun _ _ => True) powB (· ^ ·)
  shl : FnC2 lim (E (sym "lean_nat_shiftl")) (fun _ _ => True) shiftB (· <<< ·)
  shr : FnC2 lim (E (sym "lean_nat_big_shiftr")) (fun _ _ => True) shrB (· >>> ·)
  bit : ∀ o : BitOp, FnC2 lim (E (sym o.big)) Big2 bitB o.sem
  gcd : FnC2 lim (E (sym "lean_nat_gcd")) (fun _ _ => True) gcdB Nat.gcd
  log2 : BoxC1 lim (E (sym "lean_nat_log2")) log2B Nat.log2
  freeBig : FreeBigSpec lim (E (sym "pg_free_big"))

theorem entry_self {E : CallOracle} (hT : TOK T) (hE : CntSelf T lim E) : Entry lim E := by
  obtain ⟨sg, h64⟩ := hT.int 64
  obtain ⟨sg32, h32⟩ := hT.int 32
  obtain ⟨pa, hP⟩ := id hT.ptr
  have hC := lowCalls_self hT hE
  have hMC := hC.div.mul
  have ps := hE.pass
  -- what `lean_nat_gcd` calls
  have ga := (addFn_specC hMC.limb 0).pass hT (ps Mpn.addFn (by simp [cntFns, bigFnsC]))
  have gs := (shiftlFn_specC hMC 0).pass hT (ps shiftlFn (by simp [cntFns, bigFnsC]))
  have gm := (divModFnC_all h64 h32 hC.div _ false 0).pass hT (ps bigModFnC (by simp [cntFns, bigFnsC]))
  refine ⟨ga, (subFnC_spec hMC.limb 0).pass hT (ps subFnC (by simp [cntFns, bigFnsC])), hC.bigMul,
    (divModFnC_all h64 h32 hC.div _ true 0).pass hT (ps bigDivFnC (by simp [cntFns, bigFnsC])), gm,
    (eqFn_specC hC.cmp 0).pass hT (ps eqFn (by simp [cntFns, bigFnsC])),
    (ltFn_specC hC.cmp 0).pass hT (ps ltFn (by simp [cntFns, bigFnsC])),
    (leFn_specC hC.cmp 0).pass hT (ps leFn (by simp [cntFns, bigFnsC])),
    (ofWordFnC_spec hMC.limb.alloc hMC.limb.nat 0).pass hT (ps ofWordFnC (by simp [cntFns, bigFnsC])),
    (ovfMulFnC_spec hMC hC.limbsMul 0).pass hT (ps ovfMulFnC (by simp [cntFns, bigFnsC])),
    (powFnC_spec hMC hC.bigMul hC.drop hC.dropSame 0).pass hT (ps powFnC (by simp [cntFns, bigFnsC])),
    gs, (shiftrFnC_spec hMC 0).pass hT (ps shiftrFnC (by simp [cntFns, bigFnsC])), fun o => ?_,
    (gcdFnC_spec ga gs gm hC.drop 0).pass hT (ps gcdFnC (by simp [cntFns, glFnsC])),
    (log2Fn_specC h64 hP hMC hC.div.clz 0).pass hT (ps log2Fn (by simp [cntFns, bigFnsC])), hC.freeBig⟩
  have h := ps o.fn (by cases o <;> simp [cntFns, bigFnsC, BitOp.fn])
  rw [o.fn_name] at h
  exact (bitFn_specC hMC o 0).pass hT (by cases o <;> exact h)

theorem entry_module (hT : TOK T) (hM : RcHandlers M) (hrun : cntShapesB M T = true) (hK : EvalKernels M B)
    (hB : lim ≤ B) : Entry lim (maskOracle M T cntTy) := entry_self hT (cntSelf_module hT hM hrun hK hB)

end PureVeir.Proof.RcRet
