module

public import PureVeir.Proof.ArrMain.Excl
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The runs of the entries that read an array

* `ObjRet`: the result of an entry, an object; `run_fn`: a function from its blocks;
* `size_run`, `box_run`, `elem_run`: the common parts of the code;
* `run_size`, `run_get`, `run_uget`, `run_getB`: `Array.size`, `Array.getInternal`, `Array.uget`, `Array.get!Internal`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Arr

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free.Reu (rankAny Held Keep SVal SVals SVals_iff CntR CntBound total_sublist)

attribute [local instance] rankAny

section
variable {T : MTy → TypeAttr} {E : CallOracle} {regs : Regs} {m : MemoryState} {P : Regs × MemoryState → Prop}

theorem ops_step {o : MOp} {os : List MOp} {r₁ : Regs} {m₁ : MemoryState}
    (h : execOp T E o (regs, m) = .ok (r₁, m₁)) (h' : OkOrFail (execOps T E os (r₁, m₁)) P) :
    OkOrFail (execOps T E (o :: os) (regs, m)) P := by
  rw [execOps_cons, h]; exact h'

theorem ops_nil (h : P (regs, m)) : OkOrFail (execOps T E [] (regs, m)) P := OkOrFail.ok h

/-! ## Single operations -/

theorem op_ptrtoint {d x : String} {p : Nat} (hx : regs x = some (wptr p)) :
    execOp T E (.cast d "ptrtoint" .ptr (.i 64) x) (regs, m) = .ok (regs.set d (w64 p), m) := by
  have h : (LLVM.Ptr.val (ptrAt p)).toInt = .val (BitVec.ofNat 64 p) := by
    simp only [LLVM.Ptr.toInt, ptrAt]; congr 1
  simp only [execOp, hx, wptr, castSem, h]; rfl

theorem op_inttoptr {d x : String} {p : Nat} (hx : regs x = some (w64 p)) :
    execOp T E (.cast d "inttoptr" (.i 64) .ptr x) (regs, m) = .ok (regs.set d (wptr p), m) := by
  simp only [execOp, hx, w64, castSem]; rfl

theorem op_shr {d a b : String} {p : Nat} (ha : regs a = some (w64 p)) (hb : regs b = some (w64 1)) (hp : p < 2 ^ 64) :
    execOp T E (.binop d "lshr" (.i 64) a b) (regs, m) = .ok (regs.set d (w64 (p / 2)), m) := by
  unfold w64 at ha hb
  have : BitVec.ofNat 64 p >>> 1 = BitVec.ofNat 64 (p / 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  ops [ha, hb, LLVM.Int.lshr, w64, this]

theorem op_add {d a b : String} {x y : Nat} (ha : regs a = some (w64 x)) (hb : regs b = some (w64 y)) :
    execOp T E (.binop d "add" (.i 64) a b) (regs, m) = .ok (regs.set d (w64 (x + y)), m) := by
  unfold w64 at ha hb
  ops [ha, hb, w64, BitVec.ofNat_add]

theorem op_sub {d a b : String} {x y : Nat} (ha : regs a = some (w64 x)) (hb : regs b = some (w64 y)) (hy : y ≤ x)
    (hx : x < 2 ^ 64) : execOp T E (.binop d "sub" (.i 64) a b) (regs, m) = .ok (regs.set d (w64 (x - y)), m) := by
  unfold w64 at ha hb
  have : BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  ops [ha, hb, w64, this]

/-- The number `n` as a box: `(n << 1) | 1`. -/
theorem box_ops {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n <<< (1#64).toNat) ||| 1#64 = BitVec.ofNat 64 (2 * n + 1) := by
  have h2 : BitVec.ofNat 64 n <<< (1#64).toNat = BitVec.ofNat 64 (2 * n) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  rw [h2]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 2 * n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 * n + 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide)]
  have := Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide) n
  rw [show 2 * n = 2 ^ 1 * n by omega]
  exact this.symm

/-! ## Parts of the code -/

/-- The size of an array. -/
theorem size_run (hT : RcLink.TOK T) {a : String} {p n : Nat} (ha : regs a = some (wptr p)) (hp : p < 2 ^ 64)
    (hw : WordAt m (p + 8) n) :
    ∃ regs' : Regs, (∀ s, s ∉ ["ps", "n"] → regs' s = regs s) ∧ regs' "n" = some (w64 n) ∧
      ∀ os, execOps T E (ArrFn.size a ++ os) (regs, m) = execOps T E os (regs', m) := by
  obtain ⟨sg, h64⟩ := hT.int 64
  have l := llvmLoad_i64_of_wordAt hw (by omega) h64
  have hqa : (ptrAt p).address.toNat = p := ptrAt_address hp
  refine ⟨(regs.set "ps" (wptr (p + 8))).set "n" (w64 n), fun s hs => ?_, by simp, fun os => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
    simp [regs_set_apply, hs]
  · unfold wptr at ha
    unfold ArrFn.size
    simp only [List.cons_append, List.nil_append]
    ops [ha, hqa, l, wptr, w64]

/-- The test whether a word is a box. -/
theorem box_run {x : String} {p : Nat} (hx : regs x = some (wptr p)) (hp : p < 2 ^ 64) :
    ∃ regs' : Regs, (∀ s, s ∉ ["xi", "one0", "lo", "isb"] → regs' s = regs s) ∧ regs' "xi" = some (w64 p) ∧
      regs' "one0" = some (w64 1) ∧ regs' "isb" = some (.int 1 (.val (if p % 2 = 1 then 1#1 else 0#1))) ∧
      ∀ os, execOps T E (ArrFn.boxTest x ++ os) (regs, m) = execOps T E os (regs', m) := by
  refine ⟨(((regs.set "xi" (w64 p)).set "one0" (w64 1)).set "lo" (.int 64 (.val (BitVec.ofNat 64 p &&& 1#64)))).set "isb"
    (.int 1 (.val (if p % 2 = 1 then 1#1 else 0#1))), fun s hs => ?_, by simp [regs_set_apply], by simp [regs_set_apply],
    by simp, fun os => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
    simp [regs_set_apply, hs]
  · unfold ArrFn.boxTest
    simp only [List.cons_append, List.nil_append]
    rw [execOps_cons, op_ptrtoint hx, Interp.bind_ok]
    have h : (BitVec.ofNat 64 p).toNat = p := by simpa using hp
    ops [lowbit_and, h, w64, ofBool_if]

/-- The load of an element. -/
theorem load_run (hT : RcLink.TOK T) {fp r : String} {q w : Nat} (hf : regs fp = some (wptr q)) (hq : q ≠ 0)
    (hw : PtrAt m q w) : execOp T E (.load r .ptr fp) (regs, m) = .ok (regs.set r (wptr w), m) := by
  obtain ⟨pa, hp⟩ := hT.ptr
  have := llvmLoad_ptr_of_wordAt hw hq hp
  simp only [execOp, hf, wptr, this, Interp.bind_ok]; rfl
end

/-! ## The result -/

variable [NumM] [LiveB] {R : RtCtx} {K U G : List CEnt} {D Tx Tk : List Nat} {m₀ m : MemoryState}
  {T : MTy → TypeAttr} {E : CallOracle}

/-- **The result of an entry**, an object with the value `w` at `p`. -/
def ObjRet [CntBound] (R : RtCtx) (K G : List CEnt) (Tx : List Nat) (m₀ : MemoryState) (k : Nat) (w : IVal) (p : Nat)
    (m : MemoryState) : Prop :=
  p < 2 ^ 64 ∧ ∃ (U' : List CEnt) (D' : List Nat) (m₀' : MemoryState) (G' : List CEnt),
    StA K U' D' m₀' m G' (p :: Tx) ∧ Keep G Tx m₀ G' m₀' ∧ RObj R.arrs m₀' w p ∧ total G' (p :: Tx) + k < CntBound.W

theorem ObjRet.popFrame [CntBound] {k p : Nat} {w : IVal} (h : ObjRet R K G Tx m₀ k w p m) (d : Nat) :
    ObjRet R K G Tx m₀ k w p (m.popFrame d) := by
  obtain ⟨h1, U', D', m₀', G', h3, h4, h5, h6⟩ := h
  exact ⟨h1, U', D', _, G', h3.popFrame d, h4.ext h3.view (fun e he => ⟨_, h3.heap.obj e he⟩) (extends_popFrame _ _),
    RObj_mono_ext (extends_popFrame _ _) _ _ h5, h6⟩

/-- The result of a block that returns such an object. -/
abbrev RetQ [CntBound] (R : RtCtx) (K G : List CEnt) (Tx : List Nat) (m₀ : MemoryState) (k : Nat) (w : IVal)
    (r : RuntimeValue × MemoryState) : Prop := ∃ p, r.1 = wptr p ∧ ObjRet R K G Tx m₀ k w p r.2

/-- The registers of the parameters. -/
def regs1 (a : RuntimeValue) : Regs := Regs.set (fun _ => none) "x0" a
def regs2 (a b : RuntimeValue) : Regs := (Regs.set (fun _ => none) "x1" b).set "x0" a
def regs3 (a b c : RuntimeValue) : Regs := ((Regs.set (fun _ => none) "x2" c).set "x1" b).set "x0" a
def regs4 (a b c d : RuntimeValue) : Regs := (((Regs.set (fun _ => none) "x3" d).set "x2" c).set "x1" b).set "x0" a
def regs5 (a b c d e : RuntimeValue) : Regs :=
  ((((Regs.set (fun _ => none) "x4" e).set "x3" d).set "x2" c).set "x1" b).set "x0" a

/-- **A function from its first block.** -/
theorem run_fn [CntBound] {fn : MFunc} {b : MBlock} {rest : List MBlock} (hb : fn.blocks = b :: rest)
    {args : Array RuntimeValue} {regs : Regs} (ha : bindArgs b.args args.toList = some regs) {k F : Nat} {w : IVal}
    (h : OkOrFail (runFrom T E fn.blocks F b.ops.toList b.term regs { m with depth := m.depth + 1 })
      (RetQ R K G Tx m₀ k w)) :
    OkOrFail (runFuncCFG T E F fn args m) fun r => ∃ p, r.2 = #[wptr p] ∧ ObjRet R K G Tx m₀ k w p r.1 := by
  unfold runFuncCFG
  rw [hb] at h ⊢
  simp only [ha]
  refine h.bind ?_
  rintro ⟨rv, m'⟩ ⟨p, hp, hX⟩
  exact OkOrFail.ok ⟨p, by rw [show rv = wptr p from hp], hX.popFrame _⟩

/-! ## Values -/

omit [NumM] [LiveB] in
/-- The word of a number: a box, or an even address for `2 ^ 63` and more. -/
theorem num_word [CntR R] {i p : Nat} (h : RObj R.arrs m₀ (.num i) p) :
    (p % 2 = 1 ∧ p / 2 = i ∧ i < 2 ^ 63) ∨ (p % 2 = 0 ∧ 2 ^ 63 ≤ i) := by
  have h2 : NatObj R.arrs.nat m₀ p i := by simpa only [RObj] using h
  rw [show R.arrs.nat = cntRep from CntR.nat (R := R)] at h2
  rcases h2 with ⟨hk, hp⟩ | ⟨hk, hat⟩
  · have hp : p = 2 * i + 1 := hp
    exact .inl ⟨by omega, by omega, hk⟩
  · exact .inr ⟨(cntRep.tag hat).2.1, hk⟩

/-- An array that is held, with its object, its size and its elements. -/
structure ArrV (R : RtCtx) (G : List CEnt) (Tk : List Nat) (m₀ m : MemoryState) (xs : List IVal) (a : Nat) (g : CEnt) :
    Prop where
  mem : g ∈ G
  addr : g.a = a
  arr : CArr m g (refs G Tk g.a)
  obj : ArrObjAt m₀ g.a g.ws
  rel : RXL R encL noInt m₀ xs g.ws
  size : WordAt m (a + 8) xs.length
  small : xs.length < 2 ^ 61
  lt : a < 2 ^ 64

theorem StA.arrV (h : StA K U D m₀ m G Tk) {va : IVal} {xs : List IVal} {a : Nat} (hx : arrOfI? va = some xs)
    (hr : RObj R.arrs m₀ va a) (hp : a % 2 = 1 ∨ a ∈ Tk ++ G.flatMap CEnt.ws) : ∃ g, ArrV R G Tk m₀ m xs a g := by
  obtain ⟨g, hg, rfl, hobj, hxs, hA⟩ := h.arr hx hr hp
  have hl := hxs.length
  have := hA.size
  have := hA.lt
  exact ⟨g, hg, rfl, hA, hobj, hxs, hl ▸ hA.arr.2.2.2.1, by omega, by omega⟩

omit [NumM] [LiveB] in
theorem ArrV.el {xs : List IVal} {a : Nat} {g : CEnt} (h : ArrV R G Tk m₀ m xs a g) {i : Nat} (hi : i < xs.length) :
    ∃ hi' : i < g.ws.length, PtrAt m (a + arrDataOff i) g.ws[i] ∧ RObj R.arrs m₀ xs[i] g.ws[i] ∧ g.ws[i] < 2 ^ 64 := by
  have hi' : i < g.ws.length := h.rel.length ▸ hi
  have hp := (Src.of_cArr h.arr).ptr hi'
  exact ⟨hi', h.addr ▸ hp,arrs_iff.mpr ((rxl_iff.mp h.rel).2 i hi hi'), by simpa using hp.1⟩

/-! ## The reads -/

/-- **`loadInc`**: the element `i`, with one more reference. -/
theorem elem_run (hT : RcLink.TOK T) (hI : IncOK E) (hS : StA K U D m₀ m G Tk) {xs : List IVal} {p i : Nat} {g : CEnt}
    (hA : ArrV R G Tk m₀ m xs p g) (hi : i < xs.length) {a ix : String} {regs : Regs} (ha : regs a = some (wptr p))
    (hix : regs ix = some (w64 i)) (hn : ix ≠ "fd" ∧ ix ≠ "fe") :
    OkOrFail (execOps T E (ArrFn.loadInc a ix) (regs, m)) fun s => ∃ w, s.1 "w" = some (wptr w) ∧ w < 2 ^ 64 ∧
      RObj R.arrs m₀ xs[i] w ∧ ∃ D', StA K U D' m₀ s.2 G (w :: Tk) := by
  obtain ⟨hi', hp, hr, hw⟩ := hA.el hi
  have hb := hA.arr.size
  have hblt := hA.arr.lt
  have hga := hA.addr
  have h0 := hA.arr.ne0
  obtain ⟨r₁, hf₁, hp₁, hs₁⟩ := slot_run (T := T) (call := E) (d := "fd") (c := "fe") (o := "fo") (p := "fp") (m := m)
    (by omega) ha hix ⟨hn.1, hn.2, by decide, by decide⟩
  show OkOrFail (execOps T E (.gep "fd" a 24 :: .const "fe" (.i 64) 8 :: .binop "fo" "mul" (.i 64) ix "fe" ::
    .gepDyn "fp" "fd" "fo" :: [.load "w" .ptr "fp", .call "w1" .ptr "pg_inc" [("w", .ptr)]]) (regs, m)) _
  rw [hs₁]
  refine ops_step (load_run hT hp₁ (by unfold arrDataOff; omega) hp) (ops_call (vs := [wptr g.ws[i]]) (by simp)
    ((hS.inc hI (.inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hA.mem, List.getElem_mem hi'⟩))) hw).mono ?_))
  rintro x ⟨hx, D', hS'⟩
  exact ⟨_, hx, ops_nil ⟨g.ws[i], by simp [regs_set_apply], hw, hr, D', hS'⟩⟩

/-- `Array.size`. -/
theorem run_size [CntBound] [CntR R] (hT : RcLink.TOK T) (hS : StA K U D m₀ m G Tx) {x0 a k F : Nat} {va : IVal}
    {xs : List IVal} (hx : arrOfI? va = some xs) (hr : RObj R.arrs m₀ va a) (hH : Held G Tx a)
    (hk : total G Tx + (1 + k) < CntBound.W) (name : String) :
    OkOrFail (runFuncCFG T E F (ArrFn.sizeFn name) #[wptr x0, wptr a] m)
      fun r => ∃ p, r.2 = #[wptr p] ∧ ObjRet R K G Tx m₀ k (.num xs.length) p r.1 := by
  have hS := hS.depth (m.depth + 1)
  obtain ⟨g, hA⟩ := hS.arrV hx hr hH.ref
  have hn := hA.small
  refine run_fn (regs := regs2 (wptr x0) (wptr a)) rfl rfl (rf_ret ?_ F)
  obtain ⟨r₁, hf₁, hn₁, hs₁⟩ := size_run (T := T) (E := E) hT (a := "x1") (p := a)
    (regs := regs2 (wptr x0) (wptr a)) (by simp [regs2, regs_set_apply]) hA.lt hA.size
  show OkOrFail (execOps T E (ArrFn.size "x1" ++ [.const "one" (.i 64) 1, .binop "s" "shl" (.i 64) "n" "one",
    .binop "o" "or" (.i 64) "s" "one", .cast "r" "inttoptr" (.i 64) .ptr "o"]) _) _
  rw [hs₁]
  have hb := box_ops (n := xs.length) (by omega)
  have e : execOps T E [.const "one" (.i 64) 1, .binop "s" "shl" (.i 64) "n" "one", .binop "o" "or" (.i 64) "s" "one"]
      (r₁, { m with depth := m.depth + 1 }) = .ok (((r₁.set "one" (w64 1)).set "s"
        (.int 64 (.val (BitVec.ofNat 64 xs.length <<< (1#64).toNat)))).set "o" (w64 (2 * xs.length + 1)),
        { m with depth := m.depth + 1 }) := by
    unfold w64 at hn₁ ⊢
    rw [← hb]
    ops [hn₁, LLVM.Int.shl, LLVM.Int.or]
  rw [show ([.const "one" (.i 64) 1, .binop "s" "shl" (.i 64) "n" "one", .binop "o" "or" (.i 64) "s" "one",
    .cast "r" "inttoptr" (.i 64) .ptr "o"] : List MOp) = [.const "one" (.i 64) 1, .binop "s" "shl" (.i 64) "n" "one",
    .binop "o" "or" (.i 64) "s" "one"] ++ [.cast "r" "inttoptr" (.i 64) .ptr "o"] from rfl, execOps_append, e, Interp.bind_ok]
  refine ops_step (op_inttoptr (p := 2 * xs.length + 1) (by simp)) (ops_nil ⟨wptr (2 * xs.length + 1), by simp,
    2 * xs.length + 1, rfl, by omega, U, D, m₀, G, ?_, Keep.refl G Tx m₀, ?_, ?_⟩)
  · refine ⟨hS.view, hS.inv, hS.heap.cons_odd (by omega), fun q hq => ?_⟩
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact .inl (by omega)
      · exact hS.closed q (List.mem_append_left _ hq)
    · exact hS.closed q (List.mem_append_right _ hq)
  · simp only [RObj]; exact .inl ⟨by omega, rfl⟩
  · simp only [total, List.length_cons] at hk ⊢; omega

/-- `Array.getInternal`, for an index in bounds. -/
theorem run_get [CntBound] [CntR R] (hT : RcLink.TOK T) (hI : IncOK E) (hS : StA K U D m₀ m G Tx) {x0 a i x3 k F j : Nat}
    {va : IVal} {xs : List IVal} (hx : arrOfI? va = some xs) (hr : RObj R.arrs m₀ va a) (hH : Held G Tx a)
    (hi : RObj R.arrs m₀ (.num j) i) (hilt : i < 2 ^ 64) (hj : j < xs.length)
    (hk : total G Tx + (1 + k) < CntBound.W) (name : String) :
    OkOrFail (runFuncCFG T E F (ArrFn.getFn name) #[wptr x0, wptr a, wptr i, wptr x3] m)
      fun r => ∃ p, r.2 = #[wptr p] ∧ ObjRet R K G Tx m₀ k xs[j] p r.1 := by
  have hS := hS.depth (m.depth + 1)
  obtain ⟨g, hA⟩ := hS.arrV hx hr hH.ref
  have hn := hA.small
  have hij : i / 2 = j := by rcases num_word hi with h | h <;> omega
  refine run_fn (regs := regs4 (wptr x0) (wptr a) (wptr i) (wptr x3)) rfl rfl (rf_ret ?_ F)
  refine ops_step (op_ptrtoint (p := i) (by simp [regs4, regs_set_apply])) (ops_step rfl (ops_step
    (op_shr (p := i) (by simp [regs_set_apply]) (by simp [regs_set_apply, w64]) hilt) ?_))
  refine (elem_run hT hI hS hA hj (a := "x1") (ix := "i") (by simp [regs4, regs_set_apply]) (by simp [hij])
    (by decide)).mono ?_
  rintro s ⟨w, hw, hlt, hrw, D', hS'⟩
  exact ⟨_, hw, w, rfl, hlt, U, D', m₀, G, hS', Keep.refl G Tx m₀, hrw, by
    simp only [total, List.length_cons] at hk ⊢; omega⟩

/-- `Array.uget`: the index is an `i64`. -/
theorem run_uget [CntBound] [CntR R] (hT : RcLink.TOK T) (hI : IncOK E) (hS : StA K U D m₀ m G Tx) {x0 a x3 k F j : Nat}
    {va : IVal} {xs : List IVal} (hx : arrOfI? va = some xs) (hr : RObj R.arrs m₀ va a) (hH : Held G Tx a)
    (hj : j < xs.length) (hk : total G Tx + (1 + k) < CntBound.W) (name : String) :
    OkOrFail (runFuncCFG T E F (ArrFn.ugetFn name) #[wptr x0, wptr a, w64 j, wptr x3] m)
      fun r => ∃ p, r.2 = #[wptr p] ∧ ObjRet R K G Tx m₀ k xs[j] p r.1 := by
  have hS := hS.depth (m.depth + 1)
  obtain ⟨g, hA⟩ := hS.arrV hx hr hH.ref
  refine run_fn (regs := regs4 (wptr x0) (wptr a) (w64 j) (wptr x3)) rfl rfl (rf_ret ?_ F)
  refine (elem_run hT hI hS hA hj (a := "x1") (ix := "x2") (by simp [regs4, regs_set_apply]) (by simp [regs4, regs_set_apply])
    (by decide)).mono ?_
  rintro s ⟨w, hw, hlt, hrw, D', hS'⟩
  exact ⟨_, hw, w, rfl, hlt, U, D', m₀, G, hS', Keep.refl G Tx m₀, hrw, by
    simp only [total, List.length_cons] at hk ⊢; omega⟩

/-- `Array.get!Internal`: the default `d` out of bounds, for an index of any size. -/
theorem run_getB [CntBound] [CntR R] (hT : RcLink.TOK T) (hI : IncOK E) (hS : StA K U D m₀ m G Tx) {x0 d a i k F j : Nat}
    {va vd : IVal} {xs : List IVal} (hx : arrOfI? va = some xs) (hr : RObj R.arrs m₀ va a) (hH : Held G Tx a)
    (hd : RObj R.arrs m₀ vd d) (hHd : Held G Tx d) (hdlt : d < 2 ^ 64)
    (hi : RObj R.arrs m₀ (.num j) i) (hilt : i < 2 ^ 64) (hk : total G Tx + (1 + k) < CntBound.W) (name : String) :
    OkOrFail (runFuncCFG T E F (ArrFn.getBFn name) #[wptr x0, wptr d, wptr a, wptr i] m)
      fun r => ∃ p, r.2 = #[wptr p] ∧ ObjRet R K G Tx m₀ k (xs[j]?.getD vd) p r.1 := by
  have hS := hS.depth (m.depth + 1)
  obtain ⟨g, hA⟩ := hS.arrV hx hr hH.ref
  have hn := hA.small
  have bout : blockOf (ArrFn.getBFn name).blocks "out" = some (ArrFn.blk "out" [] [.call "d1" .ptr "pg_inc" [("x1", .ptr)]]
    (.ret ("x1", .ptr))) := rfl
  have bbox : blockOf (ArrFn.getBFn name).blocks "box" = some (ArrFn.blk "box" [] [.binop "i" "lshr" (.i 64) "xi" "one0",
    .icmp "l" 6 (.i 64) "i" "n"] (.condBr "l" "go" [] "out" [])) := rfl
  have bgo : blockOf (ArrFn.getBFn name).blocks "go" = some (ArrFn.blk "go" [] (ArrFn.loadInc "x2" "i")
    (.ret ("w", .ptr))) := rfl
  have hout : xs.length ≤ j → ∀ regs : Regs, regs "x1" = some (wptr d) → ∀ f,
      OkOrFail (runFrom T E (ArrFn.getBFn name).blocks f [.call "d1" .ptr "pg_inc" [("x1", .ptr)]] (.ret ("x1", .ptr)) regs
        { m with depth := m.depth + 1 }) (RetQ R K G Tx m₀ k (xs[j]?.getD vd)) := fun hj regs hreg f => by
    refine rf_ret (ops_call (vs := [wptr d]) (by simp [hreg]) ((hS.inc hI hHd.ref hdlt).mono ?_)) f
    rintro x ⟨hx, D', hS'⟩
    refine ⟨_, hx, ops_nil ⟨wptr d, by simp [regs_set_apply, hreg], d, rfl, hdlt, U, D', m₀, G, hS', Keep.refl G Tx m₀, ?_, ?_⟩⟩
    · rw [List.getElem?_eq_none hj]; exact hd
    · simp only [total, List.length_cons] at hk ⊢; omega
  refine run_fn (regs := regs4 (wptr x0) (wptr d) (wptr a) (wptr i)) rfl rfl (rf_cond bbox bout rfl rfl ?_ F)
  obtain ⟨r₁, hf₁, hn₁, hs₁⟩ := size_run (T := T) (E := E) hT (a := "x2") (p := a)
    (regs := regs4 (wptr x0) (wptr d) (wptr a) (wptr i)) (by simp [regs4, regs_set_apply]) hA.lt hA.size
  obtain ⟨r₂, hf₂, hxi, ho, hb, hs₂⟩ := box_run (T := T) (E := E) (m := { m with depth := m.depth + 1 }) (x := "x3") (p := i)
    (regs := r₁) ((hf₁ _ (by decide)).trans (by simp [regs4, regs_set_apply])) hilt
  have h1 : r₂ "x1" = some (wptr d) :=
    (hf₂ _ (by decide)).trans ((hf₁ _ (by decide)).trans (by simp [regs4, regs_set_apply]))
  have h2 : r₂ "x2" = some (wptr a) :=
    (hf₂ _ (by decide)).trans ((hf₁ _ (by decide)).trans (by simp [regs4, regs_set_apply]))
  have hnn : r₂ "n" = some (w64 xs.length) := (hf₂ _ (by decide)).trans hn₁
  refine ops_done (regs' := r₂) (m' := { m with depth := m.depth + 1 }) ?_
    ⟨i % 2 = 1, inferInstance, hb, fun hodd => ?_, fun hev => ?_⟩
  · show execOps T E (ArrFn.size "x2" ++ ArrFn.boxTest "x3") _ = _
    rw [hs₁, ← List.append_nil (ArrFn.boxTest "x3"), hs₂]; rfl
  · have hij : i / 2 = j ∧ j < 2 ^ 63 := by rcases num_word hi with h | h <;> omega
    refine rf_cond bgo bout rfl rfl (ops_step (op_shr hxi ho hilt) (ops_step (op_lt (k := j) (L := xs.length)
      (by simp [hij.1]) (by simp [regs_set_apply, hnn]) (by omega) (by omega)) (ops_nil
      ⟨j < xs.length, inferInstance, by simp, fun hj => ?_, fun hj => ?_⟩)))
    · refine rf_ret ((elem_run hT hI hS hA hj (a := "x2") (ix := "i") (by simp [regs_set_apply, h2])
        (by simp [regs_set_apply, hij.1]) (by decide)).mono ?_)
      rintro s ⟨w, hw, hlt, hrw, D', hS'⟩
      refine ⟨_, hw, w, rfl, hlt, U, D', m₀, G, hS', Keep.refl G Tx m₀, ?_, ?_⟩
      · rw [List.getElem?_eq_getElem hj]; exact hrw
      · simp only [total, List.length_cons] at hk ⊢; omega
    · exact hout (by omega) _ (by simp [regs_set_apply, h1])
  · have hj : 2 ^ 63 ≤ j := by rcases num_word hi with h | h <;> omega
    exact hout (by omega) _ h1

end PureVeir.Proof.RcMain.Free.Arr
