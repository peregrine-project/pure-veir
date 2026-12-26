module

public import PureVeir.Proof.RCProgKnot
public import PureVeir.Proof.Companion
import all Veir.Interpreter.Memory
import all Veir.ForLean
import all Veir.Data.LLVM.Byte.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Data.Pointer.Basic
import all Init.Data.Repr

/-!
# The companion from its compilation, under the counted heap

`cloSpecNC_of_compileClo`: the function that `compileClo` emits for a declaration `f` with an
object signature (`ObjSig`), whatever its number of parameters, satisfies `CloSpecNC` when the
oracle it calls satisfies `CallSpecC` of `f`. The hypothesis on the companion is its compilation
run `compileClo Pg ms f = .ok (fn, ms')`. The proof follows the whole-program `clo_run` (the generator's
loop over the parameters, `Triple.forRangeS`), with the argument words read from the memory and
the call under the counted heap.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- The invariant of the loads of the companion under the counted heap: after `k` loads, `st`
    holds the names of the loaded registers, register `i` holding word `i` of the array. -/
def CloInvC (m1 : MemoryState) (arr : Pointer) (as : List Nat) (a : String) (k : Nat)
    (st : Array MArg) (n : Nat) (regs : Regs) (mm : MemoryState) : Prop :=
  mm = m1 ∧ 1 ≤ n ∧ OldName 1 a ∧ regs a = some (.addr (.val arr)) ∧ st.size = k ∧
    ∀ i (hi : i < k), ∃ (s : String), st[i]? = some (s, .ptr) ∧ OldName n s ∧
      ∃ hv : i < as.length, regs s = some (.addr (.val ⟨UInt64.ofNat as[i]⟩))

/-- The load of word `k` of the argument array. -/
theorem cloLoadC_spec {m1 : MemoryState} {arr : Pointer} {as : List Nat}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa) (has : ∀ a ∈ as, a < 2 ^ 64)
    (hl : LiveHolds m1 arr.address.toNat (8 * as.length))
    (hb : ∀ i (hi : i < as.length), ∀ j < 8,
      m1.byte (UInt64.ofNat (arr.address.toNat + 8 * i + j)) = ⟨UInt8.ofNat (as[i] / 2 ^ (8 * j)), 0⟩)
    (ha : arr.address.toNat ≠ 0) (a : String) (k : Nat) (hk : k < as.length) (st : Array MArg) :
    Triple ctx T call (loadAt .ptr a (8 * k) >>= fun l => coerce l .obj .obj >>= fun c =>
        (pure (ForInStep.yield (st.push (c, MTy.ptr))) : GenM (ForInStep (Array MArg))))
      (CloInvC m1 arr as a k st)
      (fun r n regs mm => ∃ st', r = .yield st' ∧ CloInvC m1 arr as a (k + 1) st' n regs mm) := by
  have hlb := cloWord_live hl hb k hk
  have hq := has _ (List.getElem_mem hk)
  have hne : arr.address.toNat + 8 * k ≠ 0 := by omega
  have hload : m1.llvmLoad (ptrAt (arr.address.toNat + 8 * k)) (T .ptr) =
      .ok (.addr (.val ⟨UInt64.ofNat as[k]⟩)) := llvmLoad_ptr_of_live hq hlb hne hT
  have hl8 : LiveHolds m1 (arr.address.toNat + 8 * k) 8 := by simpa using hlb.1
  have hcoe : ∀ l : String, coerce l .obj .obj = (pure l : GenM String) := fun _ => rfl
  simp only [hcoe, pure_bind]
  by_cases hk0 : k = 0
  · subst hk0
    unfold loadAt at_
    simp only [Nat.mul_zero, beq_self_eq_true, ite_true, pure_bind, bind_assoc]
    refine Triple.conseq (Triple.bind (Triple.fresh _) fun r => Triple.bind (Triple.emit _ _) fun _ =>
      Triple.pure _ _) ?_ (fun _ _ _ _ h => h)
    rintro n regs mm ⟨rfl, hn, ha1, hx0, hsz, hold⟩
    simp only [execOp, hx0]
    have hload0 : mm.llvmLoad arr (T .ptr) = .ok (.addr (.val ⟨UInt64.ofNat as[0]⟩)) := by
      rw [show arr = ptrAt (arr.address.toNat + 8 * 0) by simp [ptrAt_toNat]]; exact hload
    rw [hload0]
    simp only [Interp.bind_ok, Interp.pure_eq]
    refine OkOrFail.ok ⟨_, rfl, rfl, by omega, ha1, ?_, by simp [hsz], ?_⟩
    · dsimp only
      rw [Regs.set_other _ _ ((ha1.mono hn).ne digitFree_v (Nat.le_refl _))]
      exact hx0
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      refine ⟨"v" ++ toString n, ?_, oldName_new digitFree_v, hk, by simp⟩
      obtain rfl : st = #[] := Array.eq_empty_of_size_eq_zero hsz
      simp
  · have hoff : 8 * k ≠ 0 := by omega
    refine Triple.conseq (Triple.bind (loadAt_spec hoff (fun l n r m => ∃ st',
        ForInStep.yield (st.push (l, MTy.ptr)) = .yield st' ∧
          CloInvC m1 arr as a (k + 1) st' n r m)) fun l =>
        Triple.pure (ForInStep.yield (st.push (l, MTy.ptr))) (fun r n regs m => ∃ st',
          r = .yield st' ∧ CloInvC m1 arr as a (k + 1) st' n regs m)) ?_ (fun _ _ _ _ h => h)
    rintro n regs mm ⟨rfl, hn, ha1, hx0, hsz, hold⟩
    have hlt := hl8.lt
    have hg : gepPtr arr (↑(8 * k)) = ptrAt (arr.address.toNat + 8 * k) := gepPtr_eq (by omega)
    refine ⟨arr, hx0, ?_⟩
    rw [hg, hload]
    refine OkOrFail.ok ⟨_, rfl, rfl, by omega, ha1, ?_, by simp [hsz], ?_⟩
    · rw [Regs.set_other _ _ ((ha1.mono (by omega)).ne digitFree_v (by omega)),
        Regs.set_other _ _ ((ha1.mono hn).ne digitFree_a (Nat.le_refl _))]
      exact hx0
    · intro i hi
      by_cases hik : i < k
      · obtain ⟨s', hs, hold', hv, hreg⟩ := hold i hik
        refine ⟨s', ?_, hold'.mono (by omega), hv, ?_⟩
        · rw [Array.getElem?_push, if_neg (by omega)]; exact hs
        · rw [Regs.set_other _ _ (hold'.ne digitFree_v (by omega)),
            Regs.set_other _ _ (hold'.ne digitFree_a (Nat.le_refl _))]
          exact hreg
      · have hik' : i = k := by omega
        subst hik'
        refine ⟨nm "v" (n + 1), ?_, oldName_new digitFree_v, hk, by simp⟩
        rw [Array.getElem?_push, if_pos (by omega)]

/-- **`CloSpecNC` from the compilation of the companion**: the function `fn` that `compileClo`
    emits for a declaration `f` with an object signature, run by an oracle at `f`'s companion
    symbol with the runtime of `call`, satisfies `CloSpecNC` with `f`'s number of parameters
    when `call` satisfies `CallSpecC` of `f`. -/
theorem cloSpecNC_of_compileClo {R : RtCtx} {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa) {f : Name} {d : Decl .impure}
    (hsig : ObjSig Pg f d) {ms ms' : ModState} {fn : MFunc}
    (hc : Compiler.compileClo Pg ms f = .ok (fn, ms'))
    {Bf : List IVal → Nat} {Pre : List IVal → Prop} {call' : CallOracle} {Fw : Nat}
    (hw : ∀ a m, call' (R.cloSym f) a m = runFuncCFG T call Fw fn a m)
    (hcs : CallSpecC R Pg call f d.params.size Bf Pre) :
    CloSpecNC R Pg call' f d.params.size Bf Pre := by
  refine ⟨fun U G arr as Tx vs k m m₀ D hv hinv hgl hlv hlen hlive hbytes hrel has hch hcl hbud hpre => ?_⟩
  rw [hw]
  unfold Compiler.compileClo at hc
  simp only [runFn, bind, Except.bind, pure, Except.pure] at hc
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
  let ps := d.params.toList.map fun _ => RTy.obj
  have hpsl : ps.length = as.length := by simp [ps, hlen]
  let ctx : FnCtx := dummyCtx Pg f
  let m1 : MemoryState := { m with depth := m.depth + 1 }
  let regs0 : Regs := Regs.set (fun _ => none) "x0" (.addr (.val arr))
  have hx : ("x0" : String) = "x" ++ toString 0 := by
    apply String.toList_inj.mp; simp [Nat.repr, Nat.toDigits, Nat.toDigitsCore]
  let Q : RuntimeValue → MemoryState → Prop := fun rv m'' =>
    ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
      rv = .addr (.val ⟨UInt64.ofNat p⟩) ∧ p < 2 ^ 64 ∧
      ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
        CountViewD (U'.map CEnt.a) D' m₀' m'' ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧ RObj R m₀' w p ∧
        CHeap U' m'' G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32
  have hcoe : ∀ l : String, coerce l .obj .obj = (pure l : GenM String) := fun _ => rfl
  have hl1 : LiveHolds m1 arr.address.toNat (8 * as.length) := by rw [hlen]; exact hlive
  have hb1 : ∀ i (hi : i < as.length), ∀ j < 8,
      m1.byte (UInt64.ofNat (arr.address.toNat + 8 * i + j)) = ⟨UInt8.ofNat (as[i] / 2 ^ (8 * j)), 0⟩ :=
    hbytes
  have hCT : CTriple ctx T call (sigOf f >>= fun x => PureVeir.Compiler.fresh "x" >>= fun a =>
      forIn' [:x.1.length] (#[] : Array MArg) (fun k h st =>
        loadAt .ptr a (8 * k) >>= fun l => coerce l .obj x.1[k] >>= fun c =>
          (pure (ForInStep.yield (st.push (c, x.1[k].mty))) : GenM (ForInStep (Array MArg)))) >>=
      fun st => PureVeir.Compiler.fresh >>= fun r =>
        emit (.call r x.2.mty (mangle (nameStr f)) st.toList) >>= fun _ =>
        coerce r x.2 .obj >>= fun dd => terminate (.ret (dd, .ptr)))
      (fun _ n r m' => n = 0 ∧ r = regs0 ∧ m' = m1) Q := by
    refine CTriple.bind_det (a := (ps, RTy.obj)) (fun fs ms => sigOf_run rfl hsig fs ms) ?_
    dsimp only
    refine CTriple.bind (Q' := fun _ a n r m' => n = 1 ∧ OldName 1 a ∧ r = regs0 ∧
        r a = some (.addr (.val arr)) ∧ m' = m1)
      (fun bs => Triple.conseq (Triple.fresh _) ?_ (fun _ _ _ _ h => h)) fun a => ?_
    · rintro n r m' ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, oldName_x0, rfl, by rw [← hx]; simp [regs0], rfl⟩
    refine CTriple.bind (Q' := fun _ st n r m' => CloInvC m1 arr as a ps.length st n r m')
      (fun bs => Triple.conseq (Triple.forRangeS (fun k st n r m' => CloInvC m1 arr as a k st n r m')
        ps.length #[] _ fun k hk st => ?_) ?_ (fun _ _ _ _ h => h)) fun st => ?_
    · have hk' : k < as.length := by rw [← hpsl]; exact hk.upper
      have hpk : ps[k] = RTy.obj := by simp [ps]
      simp only [hpk]
      have ha : arr.address.toNat ≠ 0 := hv.live_ne0 hinv hlive (by omega)
      exact cloLoadC_spec (m1 := m1) hT has hl1 hb1 ha a k hk' st
    · rintro n r m' ⟨rfl, ha1, rfl, hra, rfl⟩
      exact ⟨rfl, Nat.le_refl _, ha1, hra, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    simp only [hcoe, pure_bind]
    refine CTriple.bind (Q' := fun _ x n r m' => OkOrFail
        (execOp T call (.call x RTy.obj.mty (mangle (nameStr f)) st.toList) (r, m'))
        fun s => ∃ rv, s.1 x = some rv ∧ Q rv s.2)
      (fun bs => Triple.conseq (Triple.fresh _) ?_ (fun _ _ _ _ h => h)) fun x => ?_
    · rintro n r m' ⟨rfl, hn, ha1, hra, hsz, hold⟩
      have hloaded : ∀ j (hj : j < st.toList.length), ∃ v, r st.toList[j].1 = some v := by
        intro j hj
        have hj' : j < ps.length := by simpa [hsz] using hj
        obtain ⟨s', hs, -, hv0, hreg⟩ := hold j hj'
        have : st.toList[j] = (s', MTy.ptr) := by
          rw [Array.getElem_toList]; exact Option.some.inj ((Array.getElem?_eq_getElem _).symm.trans hs)
        rw [this]; exact ⟨_, hreg⟩
      obtain ⟨vals, hmap, hvl, hvals⟩ := mapM_regs_some st.toList hloaded
      have hvals' : vals = as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) := by
        refine List.ext_getElem (by rw [hvl]; simp [hsz, hpsl]) fun j h1 h2 => ?_
        have hj' : j < ps.length := by rw [hpsl]; simpa using h2
        obtain ⟨s', hs, -, hv', hreg⟩ := hold j hj'
        have hst : st.toList[j]'(by simp [hsz]; omega) = (s', MTy.ptr) := by
          rw [Array.getElem_toList]; exact Option.some.inj ((Array.getElem?_eq_getElem _).symm.trans hs)
        have := hvals j (by simp [hsz]; omega) h1
        rw [hst, hreg] at this
        rw [← Option.some.inj this]
        simp
      subst hvals'
      simp only [execOp, hmap]
      have hv1 := hv.depth (m.depth + 1)
      have hch1 : CHeap U m1 G (as ++ Tx) := hch.frame (DFrame.depth [] m _) (by simp) (by simp)
      refine (hcs.spec U G as Tx vs k m1 m₀ D hv1 hinv hgl hlv hlen hrel has hch1 hcl hbud hpre).bind
        fun res ⟨w, hcd, hfc, p, hrs, hplt, U', m₀', D', G', hv', hinv', hext', hrw, hch', hcl', hb'⟩ => ?_
      obtain ⟨m'', rs⟩ := res
      simp only at hrs; subst hrs
      simp only [Interp.pure_eq]
      exact OkOrFail.ok ⟨_, by simp, w, hcd, hfc, p, rfl, hplt, U', m₀', D', G', hv', hinv', hext', hrw,
        hch', hcl', hb'⟩
    · exact CTriple.bind (Q' := fun _ _ n r m' => ∃ rv, r x = some rv ∧ Q rv m')
        (fun bs => Triple.emit _ (fun _ n r m' => ∃ rv, r x = some rv ∧ Q rv m')) fun _ => CTriple.ret x .ptr Q
  obtain ⟨-, new, term, more, hb, hl, hs⟩ := hCT _ _ _ _ hv0
  have hbs : fs'.blocks.toList =
      closeBlock (FnState.mk 0 #[] "entry" [("x0", MTy.ptr)] #[]) new term :: more := by
    rw [hb]; simp only [Array.toList_append, Array.toList_push, List.toList_toArray, List.nil_append,
      List.singleton_append]
  have hres : Resolves fs'.blocks.toList more := by
    rw [hbs]; exact resolves_entry entry_not_new hl
  have hs0 := hs fs'.blocks.toList hres regs0 m1 ⟨rfl, rfl, rfl⟩ Fw
  have hb0 : bindArgs [("x0", MTy.ptr)] [.addr (.val arr)] = some regs0 := by rfl
  simp only [runFuncCFG]
  rw [hbs] at hs0 ⊢
  simp only [closeBlock] at hs0 ⊢
  simp only [Array.toList_append, List.toList_toArray, List.nil_append, Array.toList_empty] at hs0 ⊢
  rw [hb0]
  refine hs0.bind fun s ⟨w, hcd, hfc, p, hp, hplt, U', m₀', D', G', hv', hinv', hext', hrw, hch', hcl',
    hb'⟩ => ?_
  exact OkOrFail.ok ⟨w, hcd, hfc, p, by rw [hp], hplt, U', m₀'.popFrame m.depth, D', G', hv'.popFrame _,
    heapInv_popFrame hinv' _, hext'.trans (extends_popFrame _ _),
    RObj_mono_ext (extends_popFrame _ _) w p hrw,
    hch'.frame (DFrame.popFrame [] _ _) (by simp) (by simp), hcl', hb'⟩

/-! ## The knot for a whole program with the compiled companions -/

/-- **`CloStep` for a knot holding the output of `compileClo`** at each companion symbol: the
    hypothesis on each companion is its compilation run. -/
theorem cloStep_compileClo [OvfRt] {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {R : RtCtx} {Pg : IProg} {Cs : List Name}
    {ar : Name → Nat} {Bf : Name → List IVal → Nat} {Pre : Name → List IVal → Prop}
    (hclo : ∀ g ∈ Cs, ∃ (d : Decl .impure) (ms ms' : ModState) (fn : MFunc) (s' : ByteArray) (Fw : Nat),
      ObjSig Pg g d ∧ d.params.size = ar g ∧ Compiler.compileClo Pg ms g = .ok (fn, ms') ∧
      fns.find? (fun q => q.1 == R.cloSym g) = some (s', Fw, fn))
    (hcs : ∀ g ∈ Cs, R.cloSym g ≠ sym "pg_inc" ∧ R.cloSym g ≠ sym "pg_dec" ∧
      R.cloSym g ≠ sym "pg_free" ∧ R.cloSym g ≠ sym "pg_alloc") :
    CloStep T R Pg fi fns Cs ar Bf Pre := by
  intro g hg k hk
  obtain ⟨h1, h2, h3, h4⟩ := hcs g hg
  obtain ⟨d, ms, ms', fn, s', Fw, hsig, hsz, hc, hfw⟩ := hclo g hg
  rw [← hsz] at hk ⊢
  refine cloSpecNC_of_compileClo hTp hsig hc (Fw := Fw) (fun a m => ?_) hk
  show rcLim T fi [] _ (R.cloSym g) a m = _
  rw [rcLim_other h1 h2 h3 h4]
  simp only [hfw]

/-- **The knot for a whole program with closures, from the compilation runs**: as
    `callSpecC_knot_prog`, with the companions given by their compilation runs `compileClo`
    (listed in `fns` at the companion symbols). Every declaration of the group satisfies
    `CallSpecC` at every level of the knot, and `pg_apply_1` satisfies `ApplySpecC` for the
    program's closures. -/
theorem callSpecC_knot_progC [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} (fns : List (ByteArray × Nat × MFunc)) (gs Cs : List Name)
    (ar : Name → Nat) (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop) (hN : N = false)
    (hK : ∀ g ∈ gs, KnotDeclJA T R Pg N fns gs ar Bf Pre
      (fun c => ApplySpecC R Pg c (PapBudget ar Bf) (PapPre Cs ar Pre)) g)
    (hCs : ∀ g ∈ Cs, g ∈ gs)
    {s : ByteArray} {F : Nat}
    (hfa : fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit))
    (hclo : ∀ g ∈ Cs, ∃ (d : Decl .impure) (ms ms' : ModState) (fn : MFunc) (s' : ByteArray) (Fw : Nat),
      ObjSig Pg g d ∧ d.params.size = ar g ∧ Compiler.compileClo Pg ms g = .ok (fn, ms') ∧
      fns.find? (fun q => q.1 == R.cloSym g) = some (s', Fw, fn))
    (hcs : ∀ g ∈ Cs, R.cloSym g ≠ sym "pg_inc" ∧ R.cloSym g ≠ sym "pg_dec" ∧
      R.cloSym g ≠ sym "pg_free" ∧ R.cloSym g ≠ sym "pg_alloc")
    (har : ∀ g ∈ Cs, R.arity g = ar g) (hbig : ∀ g ∈ Cs, ar g < 8190) :
    (∀ n, ∀ g ∈ gs, CallSpecC R Pg (knotRC T fi fns n) g (ar g) (Bf g) (Pre g)) ∧
    ∀ n, ApplySpecC R Pg (knotRC T fi fns n) (PapBudget ar Bf) (PapPre Cs ar Pre) :=
  callSpecC_knot_progS hT8 hT hT16 hT64 hTp fi fns gs Cs ar Bf Pre hN hK hCs hfa
    (cloStep_compileClo hTp hclo hcs) hcs har hbig

end PureVeir.Proof
