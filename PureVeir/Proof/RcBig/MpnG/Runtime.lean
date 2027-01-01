module

public import PureVeir.Proof.Mpn.Log2Box
public import PureVeir.Proof.RcBig.MpnG.AddSub
public import PureVeir.Proof.RcBig.MpnG.Mul
public import PureVeir.Proof.RcBig.MpnG.DivMod
public import PureVeir.Proof.RcBig.MpnG.Shift
public import PureVeir.Proof.RcBig.MpnG.Bits
public import PureVeir.Proof.RcBig.MpnG.Pow
public import PureVeir.Proof.RcBig.MpnG.Gcd
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The runtime of VeIR functions only adds objects

`fullRuntime_good`: every entry point that a builtin of `natPrimsC` calls returns, on valid arguments, a
number that is a box, an argument or a new object, in a memory that only grew (`GoodRt`). The premises
are those of `fullRuntime_models`; the kernels need nothing new.
-/

@[expose] public section

namespace PureVeir.Proof.RcBig.MpnG

open PureVeir.Proof.Mpn
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## A machine word as a number -/

/-- The construction of a number object with a new header and a new array (`mkObj_spec`). -/
theorem mkObj_new {m m' : MemoryState} {ls : List Nat} {p : Pointer} (hinv : HeapInv m) (hl : Limbs ls)
    (hsz : 8 * ls.length < 2 ^ 64) (h0 : 0 < ls.length) (h : mkObj m ls = .ok (m', p)) :
    RtAlloc m m' ∧ NumNew m m' p.address.toNat := by
  have hk : (UInt64.ofNat (8 * ls.length)).toNat = 8 * ls.length := UInt64.toNat_ofNat_of_lt' hsz
  obtain ⟨hold, hO⟩ : PureVeir.Proof.RtAlloc m m' ∧ ∃ d, LimbObj m' p.address.toNat d ls := by
    rcases mkObj_spec hinv hl hsz with ⟨⟨e, he⟩, -⟩ | ⟨m₁, p₁, d, he, hr, ho⟩
    · rw [h] at he; cases he
    · rw [h] at he; cases he; exact ⟨hr, d, ho⟩
  obtain ⟨d₀, hO⟩ := hO
  unfold mkObj at h
  obtain ⟨⟨m1, p1⟩, h1, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m2, h2, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m3, h3, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m4, h4, h⟩ := Interp.bind_eq_ok h
  obtain ⟨⟨m5, d⟩, h5, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m6, h6, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m7, h7, h⟩ := Interp.bind_eq_ok h
  cases h
  obtain ⟨r1, f1, o1⟩ := (RtAlloc.refl hinv).alloc h1
  rw [show (UInt64.ofNat mpzBytes).toNat = 32 from rfl] at f1 o1
  have hP := lt_of_objAt o1
  have hp0 := (allocAt_of_alloc h1).2.2.2.2
  have w : ∀ {ma mb : MemoryState} {k : Nat} {v : RuntimeValue},
      ma.llvmStore (ptrAt (p.address.toNat + k)) v = .ok mb → storeBytes v = 8 → k + 8 ≤ 32 →
      Writes ma mb (p.address.toNat + k) 8 := fun hs hv hk => by
    have := writes_llvmStore hs (by omega) (by rw [hv]; omega)
    rwa [hv] at this
  have w2 := w (k := 0) h2 rfl (by omega)
  have w3 := w h3 rfl (by simp only [signOff]; omega)
  have w4 := w h4 rfl (by simp only [sizeOff]; omega)
  have r4 := ((r1.writes w2 (f1.sub (by omega) (by omega)) hinv).writes w3
    (f1.sub (by omega) (by simp only [signOff]; omega)) hinv).writes w4
    (f1.sub (by omega) (by simp only [sizeOff]; omega)) hinv
  obtain ⟨r5, f5, o5⟩ := r4.alloc h5
  rw [hk] at f5 o5
  have hD := lt_of_objAt o5
  have hd0 := (allocAt_of_alloc h5).2.2.2.2
  obtain ⟨m6', e6, w6, -⟩ := storeLimbs_ok hl
    (LiveHolds.of_heapHolds (o5.holds (Nat.le_refl _) (Nat.le_refl _))) (by omega)
  rw [h6] at e6; cases e6
  have hs4 : m4.objects.size = m.objects.size + 1 := by
    rw [w4.objects, w3.objects, w2.objects]
    obtain ⟨h, -⟩ := alloc_ok h1
    rw [h]; simp
  have o1' : ObjAt m6 m.objects.size p.address.toNat 32 := by
    obtain ⟨o, ho, hr⟩ := o1
    refine ⟨o, ?_, hr⟩
    rw [w6.objects]
    refine ((RtAlloc.refl r4.heap).alloc h5).1.grow.objs _ o ?_
    rw [w4.objects, w3.objects, w2.objects]; exact ho
  obtain ⟨m7', e7, w7, d7⟩ := store_ptr (a := p.address.toNat + digitsOff)
    (o1'.holds (b := p.address.toNat + digitsOff) (k := 8) (by omega) (by simp only [digitsOff]; omega))
    (by omega) d
  rw [h7] at e7; cases e7
  have r7 := (r5.writes w6 f5 hinv).writes w7
    (f1.sub (by omega) (by simp only [digitsOff]; omega)) hinv
  have keep : ∀ {i a s : Nat}, ObjAt m6 i a s → ObjAt m' i a s := fun ⟨o, ho, hr⟩ =>
    ⟨o, by rw [w7.objects]; exact ho, hr⟩
  have o5' : ObjAt m6 m4.objects.size d.address.toNat (8 * ls.length) := by
    obtain ⟨o, ho, hr⟩ := o5
    exact ⟨o, by rw [w6.objects]; exact ho, hr⟩
  exact ⟨r7, m.objects.size, m4.objects.size, d.address.toNat, 32, 8 * ls.length, d.address.toNat,
    ls.length, Nat.le_refl _, by omega, by omega, keep o1', Nat.le_refl _, keep o5', hO.vals.1,
    BytesVal.of_scalarAt d7, Nat.le_refl _, Nat.le_refl _⟩

/-- `lean_big_usize_to_nat` (`NatOfWordN`). -/
def GoodWord (f : Ext) : Prop :=
  ∀ (m : MemoryState) (x : BitVec 64), HeapInv m → NLA m → 2 ^ 63 ≤ x.toNat →
    OkOrFail (f #[.int 64 (.val x)] m) (RetNum m x.toNat)

theorem ofWord_good (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (F : Nat) (name : String) :
    GoodWord (runFuncCFG T call F (ofWordFn name)) := by
  intro m x hinv hn hx
  refine okOrFail_fuel (fun k => ?_) F
  have hN : Norm [x.toNat] := norm_singleton_iff.mpr ⟨x.isLt, by omega⟩
  rw [run_ofWord T call hal]
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  rcases mkObj_spec hinv' hN.1 (by simp) with ⟨⟨e, he⟩, -⟩ | ⟨m', p, d, he, hr, ho⟩
  · exact .inl ⟨e, by rw [he]; rfl⟩
  · obtain ⟨h1, h2⟩ := mkObj_new hinv' hN.1 (by simp) (by simp) he
    refine .inr ⟨_, by rw [he]; rfl, rtAlloc_return hn h1, p.address.toNat, UInt64.toNat_lt _,
      by simp [argPtr, ptrAt_self], .inr ⟨hx, ?_⟩, .inr (.inr (NumNew.popFrame (m := m) h2))⟩
    exact limbRep.mono (extends_popFrame _ _) ⟨hx, d, _, ho, hN, lval_singleton _⟩

/-! ## Through a wrapper -/

section Wrap
variable {W : Wrapper} (hW : W.Ok) {fn : MFunc} {f : Ext}
include hW

theorem NatSpec.wrap (h : NatSpec f) : NatSpec (W fn f) :=
  fun m d ls h1 h2 h3 h4 => hW.ok _ _ _ _ _ (h m d ls h1 h2 h3 h4)

theorem GoodFn2.wrap {P : Nat → Nat → Prop} {op : Nat → Nat → Nat} (h : GoodFn2 f P op) :
    GoodFn2 (W fn f) P op :=
  fun m x y a b h1 h2 h3 h4 h5 h6 h7 => hW.ok _ _ _ _ _ (h m x y a b h1 h2 h3 h4 h5 h6 h7)

theorem NewFn2.wrap {op : Nat → Nat → Nat} (h : NewFn2 f op) : NewFn2 (W fn f) op :=
  fun m x y a b h1 h2 h3 h4 h5 h6 => hW.ok _ _ _ _ _ (h m x y a b h1 h2 h3 h4 h5 h6)

theorem GoodOvf.wrap (h : GoodOvf f) : GoodOvf (W fn f) :=
  fun m x y h1 h2 => hW.ok _ _ _ _ _ (h m x y h1 h2)

theorem GoodWord.wrap (h : GoodWord f) : GoodWord (W fn f) :=
  fun m x h1 h2 h3 => hW.ok _ _ _ _ _ (h m x h1 h2 h3)

theorem LimbsMulSpec.wrap (h : LimbsMulSpec f) : LimbsMulSpec (W fn f) :=
  fun m up vp us vs h1 h2 h3 h4 => hW.ok _ _ _ _ _ (h m up vp us vs h1 h2 h3 h4)

end Wrap

/-! ## The levels -/

/-- `Mpn.MulCalls` depends on the callees only. -/
theorem mulCalls_congr {c c' : CallOracle} (h : Mpn.MulCalls c)
    (e : ∀ n ∈ callNames, c' (sym n) = c (sym n)) : Mpn.MulCalls c' := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a m; rw [e _ (by simp [callNames])]; exact h.limb.alloc a m
  · rw [e _ (by simp [callNames])]; exact h.limb.add
  · rw [e _ (by simp [callNames])]; exact h.limb.sub
  · rw [e _ (by simp [callNames])]; exact h.limb.len
  · rw [e _ (by simp [callNames])]; exact h.limb.limbs
  · rw [e _ (by simp [callNames])]; exact h.limb.nat
  · rw [e _ (by simp [callNames])]; exact h.limb.incr
  · rw [e _ (by simp [callNames])]; exact h.limb.decr
  · rw [e _ (by simp [callNames])]; exact h.zero
  · rw [e _ (by simp [callNames])]; exact h.low
  · rw [e _ (by simp [callNames])]; exact h.mul
  · rw [e _ (by simp [callNames])]; exact h.and
  · rw [e _ (by simp [callNames])]; exact h.ior
  · rw [e _ (by simp [callNames])]; exact h.xor
  · rw [e _ (by simp [callNames])]; exact h.shift

/-- An entry point of `ar` numbers, for every arity: its result is a box, an argument or a new object that represents
    the number `op`, in a memory that only grew. -/
def GoodFnN (f : Ext) (ar : Nat) (op : List Nat → Nat) : Prop :=
  ∀ (m : MemoryState) (xs : List (Pointer × Nat)), HeapInv m → NLA m → xs.length = ar →
    (∀ x ∈ xs, NatObj limbRep m x.1.address.toNat x.2) →
    OkOrFail (f (linkArgs xs).toArray m) (RetNumA (fun p => ∃ x ∈ xs, p = x.1.address.toNat) m (op (xs.map (·.2))))

theorem goodFnN_two {f : Ext} {op : List Nat → Nat} (h : GoodFn2 f (fun _ _ => True) fun a b => op [a, b]) :
    GoodFnN f 2 op := by
  intro m xs hm hn hl hx
  match xs, hl with
  | [(p, a), (q, b)], _ =>
    have h1 := h m _ _ a b hm hn p.address.toNat_lt q.address.toNat_lt (hx (p, a) (by simp)) (hx (q, b) (by simp)) trivial
    simp only [argPtr, ptrAt_self] at h1
    exact h1.mono fun r h => h.weaken fun x hx => by simpa using hx

/-- A function of one number whose result is a box. -/
theorem goodFnN_box {f : Ext} {op : List Nat → Nat} (h : NatBox1N limbRep f fun a => op [a]) : GoodFnN f 1 op := by
  intro m xs hm hn hl hx
  match xs, hl with
  | [(p, a)], _ =>
    refine (h m p a hm hn (hx (p, a) (by simp))).mono ?_
    rintro ⟨m', rs⟩ ⟨h1, h2, h3⟩
    simp only at h1 h3
    subst h1 h3
    exact ⟨RtAlloc.refl hm, _, boxWord_lt h2, rfl, .inl ⟨h2, rfl⟩, .inl (by unfold boxWord; omega)⟩

theorem goodFnN_fail {f : Ext} {ar : Nat} {op : List Nat → Nat} (h : ∀ a m, ∃ e, f a m = .fail e) :
    GoodFnN f ar op := fun _ _ _ _ _ _ => .inl (h _ _)

/-- What the counted knot needs of the entry points that the builtins of `natPrimsC` call. -/
structure GoodRt (E : CallOracle) : Prop where
  add : GoodFn2 (E (sym "lean_nat_big_add")) Big2 (· + ·)
  sub : GoodFn2 (E (sym "lean_nat_big_sub")) Big2 (· - ·)
  mul : NewFn2 (E (sym "lean_nat_big_mul")) (· * ·)
  div : GoodFn2 (E (sym "lean_nat_big_div")) (fun _ _ => True) (· / ·)
  mod : GoodFn2 (E (sym "lean_nat_big_mod")) (fun _ _ => True) (· % ·)
  eq : NatCmp2N limbRep (E (sym "lean_nat_big_eq")) fun a b => decide (a = b)
  lt : NatCmp2N limbRep (E (sym "lean_nat_big_lt")) fun a b => decide (a < b)
  le : NatCmp2N limbRep (E (sym "lean_nat_big_le")) fun a b => decide (a ≤ b)
  word : GoodWord (E (sym "lean_big_usize_to_nat"))
  ovf : GoodOvf (E (sym "lean_nat_overflow_mul"))
  shiftr : NewFn2 (E (sym "lean_nat_big_shiftr")) (· >>> ·)
  bit : ∀ o : BitOp, GoodFn2 (E (sym o.big)) Big2 o.sem
  /-- The linked primitives, of any arity. -/
  calls : ∀ e ∈ natCalls, GoodFnN (E (sym e.sym)) e.ar e.f

/-- The runtime has no function for a kernel of `natKernels`: a call of it fails. -/
theorem fullRuntime_kernels {W : Wrapper} {F : Nat} {K : CallOracle} :
    ∀ e ∈ natKernels, fullRuntime W T F K (sym e.sym) = fun _ _ => .fail none := by
  intro e he
  obtain ⟨h1, h2, h3⟩ := bigRuntime_kernels e he
  unfold fullRuntime
  rw [layer_none W T F _ ((show ∀ k ∈ natKernels, ∀ f ∈ glFns, k.sym ≠ f.name by decide +kernel) e he)]
  exact bigRuntime_other W T F K h1 h2 h3

/-- **The runtime of VeIR functions only adds objects**, at every fuel. -/
theorem fullRuntime_good {W : Wrapper} (hW : W.Ok)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (F : Nat)
    {K : CallOracle} (hK : KernelRuns K) (hKn : KernelNLA K) : GoodRt (fullRuntime W T F K) := by
  obtain ⟨sg, hT⟩ := hTi 64
  obtain ⟨pa, hP⟩ := id hTp
  have hmod := rtModelsNLA_iff.mp (fullRuntime_models hW hTi hTp F hK hKn)
  obtain ⟨hC, -, -, -, hV⟩ := lowRuntime_calls hW hT hP F hK
  -- the levels below
  have up : ∀ n ∈ callNames, midRuntime W T F K (sym n) = lowRuntime W T F K (sym n) := fun n hn =>
    (layer_none W T F _ ((show ∀ n ∈ callNames, ∀ f ∈ mulFns, n ≠ f.name by decide) n hn)).symm
  have up' : ∀ n ∈ callNames, limbRuntime W T F K (sym n) = midRuntime W T F K (sym n) := fun n hn =>
    (layer_none W T F _ ((show ∀ n ∈ callNames, ∀ f ∈ midFns, n ≠ f.name by decide) n hn)).symm
  have hC2 := mulCalls_congr hC up
  have hC1 := mulCalls_congr hC2 up'
  have e1 : limbRuntime W T F K (sym "pg_limbs_nat") = W natFn (runFuncCFG T (baseOracle K) F natFn) :=
    layer_mem W T F _ limbFns_names (f := natFn) (by simp [limbFns])
  have hN1 : NatSpec (limbRuntime W T F K (sym "pg_limbs_nat")) := by
    rw [e1]; exact (natFn_spec hT (fun a m => by rw [baseOracle_alloc]) F).wrap hW
  have hN2 : NatSpec (midRuntime W T F K (sym "pg_limbs_nat")) := by
    rw [← up' _ (by simp [callNames])]; exact hN1
  have hN3 : NatSpec (lowRuntime W T F K (sym "pg_limbs_nat")) := by
    rw [← up _ (by simp [callNames])]; exact hN2
  have e2 : midRuntime W T F K (sym "pg_limbs_mul") =
      W limbsMulFn (runFuncCFG T (limbRuntime W T F K) F limbsMulFn) :=
    layer_mem W T F _ midFns_names (f := limbsMulFn) (by simp [midFns])
  have hL : LimbsMulSpec (midRuntime W T F K (sym "pg_limbs_mul")) := by
    rw [e2]; exact (limbsMulFn_spec ⟨hC1, hN1⟩ F).wrap hW
  have hL3 : LimbsMulSpec (lowRuntime W T F K (sym "pg_limbs_mul")) := by
    unfold lowRuntime; rw [layer_none _ _ _ _ (by decide)]; exact hL
  have e3 : lowRuntime W T F K (sym "lean_nat_big_mul") =
      W Mpn.mulFn (runFuncCFG T (midRuntime W T F K) F Mpn.mulFn) :=
    layer_mem W T F _ mulFns_names (f := Mpn.mulFn) (by simp [mulFns])
  have hM : NewFn2 (lowRuntime W T F K (sym "lean_nat_big_mul")) (· * ·) := by
    rw [e3]; exact (mulFn_all ⟨hC2, hN2⟩ hL F).wrap hW
  have hMn := lowRuntime_nla hW T F hKn
  have hC' : MulCalls (lowRuntime W T F K) := ⟨hC, hN3⟩
  have hV' : DivCalls (lowRuntime W T F K) := ⟨hV, hN3⟩
  have e : ∀ {n : String}, (∀ f ∈ glFns, n ≠ f.name) →
      fullRuntime W T F K (sym n) = bigRuntime W T F K (sym n) := layer_none W T F _
  have fn : ∀ f ∈ bigFns, bigRuntime W T F K (sym f.name) =
      W f (runFuncCFG T (lowRuntime W T F K) F f) := fun f hf => layer_mem W T F _ bigFns_names hf
  -- the greatest common divisor calls the remainder of the level below
  have gm : GoodFn2 (bigRuntime W T F K (sym "lean_nat_big_mod")) (fun _ _ => True) (· % ·) :=
    fn bigModFn (by simp [bigFns]) ▸ (divModFn_all hT hV' _ false F).wrap hW
  have eg : fullRuntime W T F K (sym "lean_nat_gcd") = W gcdFn (runFuncCFG T (bigRuntime W T F K) F gcdFn) :=
    layer_mem W T F _ glFns_names (f := gcdFn) (by simp [glFns])
  have el : fullRuntime W T F K (sym "lean_nat_log2") = W log2Fn (runFuncCFG T (bigRuntime W T F K) F log2Fn) :=
    layer_mem W T F _ glFns_names (f := log2Fn) (by simp [glFns])
  have hZ : ClzSpec (bigRuntime W T F K (sym "pg_limb_clz")) := by
    unfold bigRuntime; rw [layer_none _ _ _ _ (by decide)]; exact hV.clz
  have hgcd : GoodFn2 (fullRuntime W T F K (sym "lean_nat_gcd")) (fun _ _ => True) Nat.gcd :=
    eg ▸ (gcdFn_spec gm (fun a m r h hn => (bigRuntime_nla hW T F hKn _ a m r h hn).1) F).wrap hW
  have hlog : NatBox1N limbRep (fullRuntime W T F K (sym "lean_nat_log2")) Nat.log2 :=
    el ▸ (log2Fn_box hT hP (hC.up W T F (by decide)) hZ F).wrap hW
  have hpow : NewFn2 (fullRuntime W T F K (sym "lean_nat_pow")) (· ^ ·) := by
    rw [e (by decide)]
    exact fn powFn (by simp [bigFns]) ▸
      (powFn_spec hC' hM (fun a m r h hn => (hMn _ a m r h hn).1) F).wrap hW
  have hshl : NewFn2 (fullRuntime W T F K (sym "lean_nat_shiftl")) (· <<< ·) := by
    rw [e (by decide)]
    exact fn shiftlFn (by simp [bigFns]) ▸ (shiftlFn_spec hC' F).wrap hW
  refine ⟨?_, ?_, ?_, ?_, ?_, hmod.eq, hmod.lt, hmod.le, ?_, ?_, ?_, fun o => ?_,
    natCalls_cases (goodFnN_two (hpow.good _)) (goodFnN_two (hshl.good _)) (goodFnN_two hgcd) (goodFnN_box hlog)
      fun k hk => goodFnN_fail fun _ _ => ⟨none, by rw [fullRuntime_kernels k hk]⟩⟩
  case refine_9 =>
    have h := fn o.fn (by cases o <;> simp [bigFns, BitOp.fn])
    rw [o.fn_name] at h
    rw [e (by cases o <;> decide), h]
    exact (bitFn_spec hC' o F).wrap hW
  all_goals rw [e (by decide)]
  · exact fn Mpn.addFn (by simp [bigFns]) ▸ (addFn_spec hC'.limb F).wrap hW
  · exact fn Mpn.subFn (by simp [bigFns]) ▸ (subFn_spec hC'.limb F).wrap hW
  · unfold bigRuntime; rw [layer_none _ _ _ _ (by decide)]; exact hM
  · exact fn bigDivFn (by simp [bigFns]) ▸ (divModFn_all hT hV' _ true F).wrap hW
  · exact fn bigModFn (by simp [bigFns]) ▸ (divModFn_all hT hV' _ false F).wrap hW
  · exact fn (ofWordFn "lean_big_usize_to_nat") (by simp [bigFns]) ▸
      (ofWord_good hC.limb.alloc F _).wrap hW
  · exact fn ovfMulFn (by simp [bigFns]) ▸ (ovfMulFn_spec hC' hL3 F).wrap hW
  · exact fn shiftrFn (by simp [bigFns]) ▸ (shiftrFn_spec hC' F).wrap hW

end PureVeir.Proof.RcBig.MpnG
