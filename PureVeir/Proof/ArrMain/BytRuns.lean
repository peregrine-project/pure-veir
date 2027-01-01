module

public import PureVeir.Proof.ArrMain.BytExcl
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all PureVeir.Semantics.Builtins

/-!
# The runs of the entries on byte arrays

* `BytV`: a byte array that is held; `InB`: a byte array of count 1, which can change in place, with `InB.set` and
  `InB.app`;
* the parts of the code: `byteOf_run`, `boxOps_run`, `retBox_run`;
* `run_bsize`, `run_bget`, `run_bset`, `run_bpush`, `run_bempty`, `run_bappend`, `run_bextract`, `run_bdecEq`: the entries.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Arr

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free.Reu (rankAny Held Keep SVal SVals SVals_iff CntR CntBound total_sublist)

attribute [local instance] rankAny

/-! ## Operations -/

section
variable {T : MTy → TypeAttr} {E : CallOracle} {regs : Regs} {m : MemoryState}

theorem w8_mod (b : Nat) : w8 (b % 256) = w8 b := by
  unfold w8
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

theorem op_zext8 {d a : String} {n : Nat} (ha : regs a = some (w8 n)) (hn : n < 256) :
    execOp T E (.cast d "zext" (.i 8) (.i 64) a) (regs, m) = .ok (regs.set d (w64 n), m) := by
  unfold w8 at ha
  ops [ha, w64, ofNat8_zext hn]

theorem op_trunc8 {d a : String} {n : Nat} (ha : regs a = some (w64 n)) :
    execOp T E (.cast d "trunc" (.i 64) (.i 8) a) (regs, m) = .ok (regs.set d (w8 n), m) := by
  unfold w64 at ha
  have h : BitVec.setWidth 8 (BitVec.ofNat 64 n) = BitVec.ofNat 8 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  ops [ha, w8, LLVM.Int.trunc, h]

theorem op_load64 (hT : RcLink.TOK T) {d a : String} {q n : Nat} (ha : regs a = some (wptr q)) (hq : q ≠ 0)
    (hw : WordAt m q n) : execOp T E (.load d (.i 64) a) (regs, m) = .ok (regs.set d (w64 n), m) := by
  obtain ⟨sg, h64⟩ := hT.int 64
  have := llvmLoad_i64_of_wordAt hw hq h64
  simp only [execOp, ha, wptr, this, Interp.bind_ok]; rfl

theorem op_load8 (hT : RcLink.TOK T) {d a : String} {q n : Nat} (ha : regs a = some (wptr q)) (hq : q ≠ 0)
    (hw : ScalarAt m q 1 n) : execOp T E (.load d (.i 8) a) (regs, m) = .ok (regs.set d (w8 n), m) := by
  obtain ⟨sg, h8⟩ := hT.int 8
  have := llvmLoad_i8_of_scalarAt hw hq h8
  simp only [execOp, ha, wptr, this, Interp.bind_ok]; rfl

/-- The byte in a number. -/
theorem byteOf_run {x : String} {p : Nat} (hx : regs x = some (wptr p)) (hp : p < 2 ^ 64) :
    ∃ regs' : Regs, (∀ s, s ∉ ["vi", "vo", "vl", "isv", "vh", "v8"] → regs' s = regs s) ∧
      regs' "isv" = some (.int 1 (.val (if p % 2 = 1 then 1#1 else 0#1))) ∧ regs' "v8" = some (w8 (p / 2)) ∧
      ∀ os, execOps T E (BytFn.byteOf x ++ os) (regs, m) = execOps T E os (regs', m) := by
  refine ⟨(((((regs.set "vi" (w64 p)).set "vo" (w64 1)).set "vl" (.int 64 (.val (BitVec.ofNat 64 p &&& 1#64)))).set "isv"
    (.int 1 (.val (if p % 2 = 1 then 1#1 else 0#1)))).set "vh" (w64 (p / 2))).set "v8" (w8 (p / 2)), fun s hs => ?_,
    by simp [regs_set_apply], by simp, fun os => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
    simp [regs_set_apply, hs]
  · unfold BytFn.byteOf
    simp only [List.cons_append, List.nil_append]
    rw [execOps_cons, op_ptrtoint hx, Interp.bind_ok]
    have h : (BitVec.ofNat 64 p).toNat = p := by simpa using hp
    have e : ∀ os, execOps T E (.const "vo" (.i 64) 1 :: .binop "vl" "and" (.i 64) "vi" "vo" ::
        .icmp "isv" 0 (.i 64) "vl" "vo" :: os) (regs.set "vi" (w64 p), m) = execOps T E os ((((regs.set "vi" (w64 p)).set
        "vo" (w64 1)).set "vl" (.int 64 (.val (BitVec.ofNat 64 p &&& 1#64)))).set "isv"
        (.int 1 (.val (if p % 2 = 1 then 1#1 else 0#1))), m) := fun os => by
      ops [lowbit_and, h, w64, ofBool_if]
    rw [e, execOps_cons, op_shr (p := p) (by simp [regs_set_apply]) (by simp [regs_set_apply]) hp, Interp.bind_ok, execOps_cons,
      op_trunc8 (n := p / 2) (by simp), Interp.bind_ok]

/-- A number as a box in `r`. -/
theorem boxOps_run {n : String} {v : Nat} (hn : regs n = some (w64 v)) (hv : v < 2 ^ 63) (h1 : n ≠ "one") :
    ∃ regs' : Regs, regs' "r" = some (wptr (2 * v + 1)) ∧ execOps T E (BytFn.boxOps n) (regs, m) = .ok (regs', m) := by
  have hb := box_ops hv
  have e : execOps T E [.const "one" (.i 64) 1, .binop "s" "shl" (.i 64) n "one", .binop "o" "or" (.i 64) "s" "one"]
      (regs, m) = .ok (((regs.set "one" (w64 1)).set "s" (.int 64 (.val (BitVec.ofNat 64 v <<< (1#64).toNat)))).set "o"
        (w64 (2 * v + 1)), m) := by
    unfold w64 at hn ⊢
    rw [← hb]
    ops [hn, h1, LLVM.Int.shl, LLVM.Int.or]
  refine ⟨_, ?_, by
    rw [show BytFn.boxOps n = [.const "one" (.i 64) 1, .binop "s" "shl" (.i 64) n "one", .binop "o" "or" (.i 64) "s" "one"]
      ++ [.cast "r" "inttoptr" (.i 64) .ptr "o"] from rfl, execOps_append, e, Interp.bind_ok, execOps_cons,
      op_inttoptr (p := 2 * v + 1) (by simp), Interp.bind_ok, execOps_nil]⟩
  simp
end

variable [NumM] [LiveB] {R : RtCtx} {K U G : List CEnt} {D Tx Tk : List Nat} {m₀ m M : MemoryState}
  {T : MTy → TypeAttr} {E : CallOracle}

/-! ## Results that are numbers -/

theorem retNum [CntBound] {n k : Nat} (hS : StA K U D m₀ m G Tx) (hn : n < 2 ^ 63)
    (hk : total G Tx + (1 + k) < CntBound.W) : RetQ R K G Tx m₀ k (.num n) (wptr (2 * n + 1), m) := by
  refine ⟨2 * n + 1, rfl, by omega, U, D, m₀, G, ?_, Keep.refl G Tx m₀, ?_, ?_⟩
  · refine ⟨hS.view, hS.inv, hS.heap.cons_odd (by omega), fun q hq => ?_⟩
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact .inl (by omega)
      · exact hS.closed q (List.mem_append_left _ hq)
    · exact hS.closed q (List.mem_append_right _ hq)
  · simp only [RObj]; exact .inl ⟨by omega, rfl⟩
  · simp only [total, List.length_cons] at hk ⊢; omega

theorem retBox_run [CntBound] {l : String} {w n k : Nat} (hw : w = 2 * n + 1) (hS : StA K U D m₀ m G Tx) (hn : n < 2 ^ 63)
    (hk : total G Tx + (1 + k) < CntBound.W) {bs : List MBlock} {regs : Regs} (f : Nat) :
    OkOrFail (runFrom T E bs f (BytFn.retBox l w).ops.toList (BytFn.retBox l w).term regs m)
      (RetQ R K G Tx m₀ k (.num n)) := by
  subst hw
  refine rf_ret ?_ f
  show OkOrFail (execOps T E [.const (l ++ "c") (.i 64) ((2 * n + 1 : Nat) : Int), .cast (l ++ "r") "inttoptr" (.i 64) .ptr
    (l ++ "c")] _) _
  refine ops_step (r₁ := regs.set (l ++ "c") (w64 (2 * n + 1))) (by simp only [execOp, BitVec.ofInt_natCast]; rfl)
    (ops_step (op_inttoptr (p := 2 * n + 1) (by simp)) (ops_nil ⟨_, by simp [BytFn.retBox], retNum hS hn hk⟩))

/-! ## A byte array that is held -/

/-- A byte array that is held, with its object, its size and its bytes. -/
structure BytV (G : List CEnt) (Tk : List Nat) (m₀ m : MemoryState) (bs : List Nat) (a : Nat) (g : CEnt) : Prop where
  mem : g ∈ G
  addr : g.a = a
  byt : CByt m g (refs G Tk g.a)
  obj : ByteObjAt m a bs
  obj₀ : ByteObjAt m₀ a bs
  small : bs.length ≤ 2 ^ 32
  room : a + 24 + bs.length < 2 ^ 64
  ne0 : a ≠ 0

theorem StA.bytV (h : StA K U D m₀ m G Tk) {va : IVal} {bs : List Nat} {a : Nat} (hx : bytesOfI? va = some bs)
    (hr : RObj R.arrs m₀ va a) (hp : a % 2 = 1 ∨ a ∈ Tk ++ G.flatMap CEnt.ws) : ∃ g, BytV G Tk m₀ m bs a g := by
  obtain ⟨g, hg, rfl, ho, ho', hB⟩ := h.byt hx hr hp
  obtain ⟨cap, h1, h2, h3, -⟩ := ho'.capa
  have := hB.inside cap h3
  have := hB.lt
  exact ⟨g, hg, rfl, hB, ho', ho, by omega, by omega, hB.ne0⟩

omit [LiveB] in
theorem BytV.size {bs : List Nat} {a : Nat} {g : CEnt} (h : BytV G Tk m₀ m bs a g) : WordAt m (a + 8) bs.length :=
  h.obj.2.2.2.1

omit [LiveB] in
theorem BytV.el {bs : List Nat} {a : Nat} {g : CEnt} (h : BytV G Tk m₀ m bs a g) {i : Nat} (hi : i < bs.length) :
    ScalarAt m (a + 24 + i) 1 bs[i] ∧ bs[i] < 256 := by
  obtain ⟨-, -, -, -, -, -, -, -, he⟩ := h.obj
  exact ⟨he i hi, by simpa using (he i hi).1⟩

omit [LiveB] in
/-- The byte array as the canonical value of its bytes. -/
theorem BytV.val {bs : List Nat} {a : Nat} {g : CEnt} (h : BytV G Tk m₀ m bs a g) :
    RObj R.arrs m₀ (Impure.bytesI bs) a := robj_byt h.obj₀

/-! ## A byte array that changes in place -/

/-- The byte array `a` of count 1 with the bytes `bs` and the capacity `cap`. -/
structure InB (K U : List CEnt) (D : List Nat) (G : List CEnt) (Tx : List Nat) (a cap : Nat) (bs : List Nat)
    (m₀ m : MemoryState) : Prop where
  st : StA K U D m₀ m G (a :: Tx)
  o : ByteObjAt m a bs
  o₀ : ByteObjAt m₀ a bs
  cw : WordAt m (a + 16) cap
  cw₀ : WordAt m₀ (a + 16) cap
  cnt : BytesVal m a 4 1

section
variable {a cap : Nat} {bs : List Nat} {m₀' m' : MemoryState}

theorem InB.ent (h : InB K U D G Tx a cap bs m₀ m) :
    ∃ g ∈ G, g.a = a ∧ CByt m g 1 ∧ refs G (g.a :: Tx) g.a = 1 ∧ 24 + cap ≤ g.s := by
  obtain ⟨g, hg, rfl, -, hB⟩ := h.st.bytAt h.o₀ (.inr (by simp))
  have hlt := hB.lt
  have hsz := hB.size
  have h1 : refs G (g.a :: Tx) g.a = 1 := BytesVal.unique_le4 (by omega) hB.count h.cnt
  exact ⟨g, hg, rfl, h1 ▸ hB, h1, hB.inside cap h.cw⟩

theorem InB.room (h : InB K U D G Tx a cap bs m₀ m) : a + 24 + cap < 2 ^ 64 ∧ a ≠ 0 ∧ bs.length ≤ cap ∧ cap ≤ 2 ^ 32 := by
  obtain ⟨g, -, rfl, hB, -, hs⟩ := h.ent
  obtain ⟨cap', h1, h2, h3, -⟩ := h.o.capa
  have := PtrAt.unique h3 h.cw
  subst this
  have := hB.lt
  exact ⟨by omega, hB.ne0, h1, h2⟩

theorem InB.live (h : InB K U D G Tx a cap bs m₀ m) {b k : Nat} (h1 : a ≤ b) (h2 : b + k ≤ a + 24 + cap) :
    LiveHolds m b k ∧ LiveHolds m₀ b k := by
  obtain ⟨g, -, rfl, hB, -, hs⟩ := h.ent
  exact h.st.live2B hB h1 (by omega)

/-- **One change in place.** -/
theorem InB.step [HasArr] (h : InB K U D G Tx a cap bs m₀ m) {q len : Nat} {bs' : List Nat}
    (hb : Both (U.map CEnt.a) D q len m₀ m m₀' m') (hq : a + 8 ≤ q) (hql : q + len ≤ a + 24 + cap)
    (h1 : ByteObjAt m' a bs' ∧ WordAt m' (a + 16) cap) (h2 : ByteObjAt m₀' a bs' ∧ WordAt m₀' (a + 16) cap) :
    InB K U D G Tx a cap bs' m₀' m' ∧ Keep G Tx m₀ G m₀' := by
  obtain ⟨g, hg, rfl, hB, href, hs⟩ := h.ent
  obtain ⟨hS, hB', hK⟩ := h.st.both hg href hB h.cw hb hq (by omega) h1.1 h1.2
  exact ⟨⟨hS, h1.1, h2.1, h1.2, h2.2, hB'.count⟩, hK⟩

/-- **The store of a byte in bounds.** -/
theorem InB.set [HasArr] (h : InB K U D G Tx a cap bs m₀ m) {k b : Nat} (hk : k < bs.length) (hb : b < 256) :
    ∃ m' m₀', m.llvmStore (ptrAt (a + 24 + k)) (w8 b) = .ok m' ∧ InB K U D G Tx a cap (bs.set k b) m₀' m' ∧
      Keep G Tx m₀ G m₀' := by
  obtain ⟨h1, h2, h3, h4⟩ := h.room
  obtain ⟨hl, hl₀⟩ := h.live (b := a + 24 + k) (k := 1) (by omega) (by omega)
  obtain ⟨m', m₀', hs, hb1, hb2, hB⟩ := both_byte h.st.view h.st.inv hb hl hl₀ (by omega)
  obtain ⟨h5, h6⟩ := h.step hB (by omega) (by omega) (byteObj_set h.o h.cw hB.so hk hb1)
    (byteObj_set h.o₀ h.cw₀ hB.so₀ hk hb2)
  exact ⟨m', m₀', hs, h5, h6⟩

/-- **The new length** after the bytes `cs` were written past those in use. -/
theorem InB.app [HasArr] (h : InB K U D G Tx a cap bs m₀ m) {cs : List Nat} (hc : bs.length + cs.length ≤ cap)
    (hB : Both (U.map CEnt.a) D (a + 24 + bs.length) cs.length m₀ m m₀' m')
    (h1 : ∀ j (hj : j < cs.length), BytesVal m' (a + 24 + bs.length + j) 1 cs[j])
    (h2 : ∀ j (hj : j < cs.length), BytesVal m₀' (a + 24 + bs.length + j) 1 cs[j]) :
    ∃ m2 m₀2, m'.llvmStore (ptrAt (a + 8)) (w64 (bs.length + cs.length)) = .ok m2 ∧
      InB K U D G Tx a cap (bs ++ cs) m₀2 m2 ∧ Keep G Tx m₀ G m₀2 := by
  obtain ⟨g1, g2, g3, g4⟩ := h.room
  obtain ⟨h5, hK⟩ := h.step hB (by omega) (by omega) (byteObj_past h.o h.cw hB.so) (byteObj_past h.o₀ h.cw₀ hB.so₀)
  obtain ⟨hl, hl₀⟩ := h5.live (b := a + 8) (k := 8) (by omega) (by omega)
  obtain ⟨m2, m₀2, hs, hb1, hb2, hB2⟩ := both_word h5.st.view h5.st.inv (n := bs.length + cs.length)
    (isWord_64 (by omega)) hl hl₀ (by omega)
  obtain ⟨h6, hK2⟩ := h5.step hB2 (by omega) (by omega) (byteObj_size h5.o h5.cw hB2.so hc hb1 h1)
    (byteObj_size h5.o₀ h5.cw₀ hB2.so₀ hc hb2 h2)
  exact ⟨m2, m₀2, hs, h6, hK.trans hK2 fun _ h => h⟩

theorem InB.ret [CntBound] {G₀ : List CEnt} {k : Nat} (h : InB K U D G Tx a cap bs m₀ m) (hK : Keep G₀ Tx M G m₀)
    (hk : total G (a :: Tx) + k < CntBound.W) : RetQ R K G₀ Tx M k (Impure.bytesI bs) (wptr a, m) := by
  have := h.room
  exact ⟨a, rfl, by omega, U, D, m₀, G, h.st, hK, robj_byt h.o₀, hk⟩

/-- The result of `pg_bytes_excl` can change in place. -/
theorem ExclRB.inB {k lim p : Nat} (h : ExclRB K G Tx M k bs lim p m) : ∃ (U' : List CEnt) (D' : List Nat)
    (m₀' : MemoryState) (G' : List CEnt) (cap : Nat), InB K U' D' G' Tx p cap bs m₀' m ∧ Keep G Tx M G' m₀' ∧ k ≤ cap ∧
      total G' (p :: Tx) ≤ lim := by
  obtain ⟨h1, h2, U', D', m₀', G', cap, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨g, hg, rfl, ho, hB⟩ := h3.bytAt h5 (.inr (by simp))
  have hsz := hB.size
  have hc₀ : WordAt m₀' (g.a + 16) cap := by
    obtain ⟨c, -, -, hc, -⟩ := h5.capa
    have := PtrAt.unique (view_scalar h3.view h3.heap.udisj (h3.heap.sub g hg) (h3.heap.obj g hg) hc (by omega) (by omega)) h7
    exact this ▸ hc
  exact ⟨U', D', m₀', G', cap, ⟨h3, ho, h5, h7, hc₀, h6⟩, h4, h8, h9⟩
end

/-! ## The entries that read -/

/-- `ByteArray.size`. -/
theorem run_bsize [CntBound] [CntR R] (hT : RcLink.TOK T) (hS : StA K U D m₀ m G Tx) {a k F : Nat} {va : IVal}
    {xs : List Nat} (hx : bytesOfI? va = some xs) (hr : RObj R.arrs m₀ va a) (hH : Held G Tx a)
    (hk : total G Tx + (1 + k) < CntBound.W) (name : String) :
    OkOrFail (runFuncCFG T E F (BytFn.sizeFn name) #[wptr a] m)
      fun r => ∃ p, r.2 = #[wptr p] ∧ ObjRet R K G Tx m₀ k (.num xs.length) p r.1 := by
  have hS := hS.depth (m.depth + 1)
  obtain ⟨g, hV⟩ := hS.bytV hx hr hH.ref
  have := hV.small
  have := hV.room
  refine run_fn (regs := regs1 (wptr a)) rfl rfl (rf_ret ?_ F)
  obtain ⟨r₁, hf₁, hn₁, hs₁⟩ := size_run (T := T) (E := E) hT (a := "x0") (p := a) (regs := regs1 (wptr a))
    (by simp [regs1]) (by omega) hV.size
  show OkOrFail (execOps T E (ArrFn.size "x0" ++ BytFn.boxOps "n") _) _
  rw [hs₁]
  obtain ⟨r₂, hr₂, hs₂⟩ := boxOps_run (T := T) (E := E) (m := { m with depth := m.depth + 1 }) hn₁ (by omega) (by decide)
  exact ops_done hs₂ ⟨_, hr₂, retNum hS (by omega) hk⟩

/-- `ByteArray.get!`, for an index of any size. -/
theorem run_bget [CntBound] [CntR R] (hT : RcLink.TOK T) (hS : StA K U D m₀ m G Tx) {a i j k F : Nat} {va : IVal}
    {xs : List Nat} (hx : bytesOfI? va = some xs) (hr : RObj R.arrs m₀ va a) (hH : Held G Tx a)
    (hi : RObj R.arrs m₀ (.num j) i) (hilt : i < 2 ^ 64) (hk : total G Tx + (1 + k) < CntBound.W) (name : String) :
    OkOrFail (runFuncCFG T E F (BytFn.getFn name) #[wptr a, wptr i] m)
      fun r => ∃ p, r.2 = #[wptr p] ∧ ObjRet R K G Tx m₀ k (.num (xs[j]?.getD 0)) p r.1 := by
  have hS := hS.depth (m.depth + 1)
  obtain ⟨g, hV⟩ := hS.bytV hx hr hH.ref
  have hsm := hV.small
  have hroom := hV.room
  have bout : blockOf (BytFn.getFn name).blocks "out" = some (BytFn.retBox "out" 1) := rfl
  have bbox : blockOf (BytFn.getFn name).blocks "box" = some (ArrFn.blk "box" [] [.binop "i" "lshr" (.i 64) "xi" "one0",
    .icmp "l" 6 (.i 64) "i" "n"] (.condBr "l" "go" [] "out" [])) := rfl
  have bgo : blockOf (BytFn.getFn name).blocks "go" = some (ArrFn.blk "go" [] (.gep "fd" "x0" (24 : Nat) ::
    .gepDyn "fp" "fd" "i" :: .load "w8" (.i 8) "fp" :: .cast "w" "zext" (.i 8) (.i 64) "w8" :: BytFn.boxOps "w")
    (.ret ("r", .ptr))) := rfl
  have hout : xs.length ≤ j → ∀ (regs : Regs) f, OkOrFail (runFrom T E (BytFn.getFn name).blocks f
      (BytFn.retBox "out" 1).ops.toList (BytFn.retBox "out" 1).term regs { m with depth := m.depth + 1 })
      (RetQ R K G Tx m₀ k (.num (xs[j]?.getD 0))) := fun hj regs f => by
    rw [List.getElem?_eq_none hj]
    exact retBox_run (n := 0) rfl hS (by decide) hk f
  refine run_fn (regs := regs2 (wptr a) (wptr i)) rfl rfl (rf_cond bbox bout rfl rfl ?_ F)
  obtain ⟨r₁, hf₁, hn₁, hs₁⟩ := size_run (T := T) (E := E) hT (a := "x0") (p := a) (regs := regs2 (wptr a) (wptr i))
    (by simp [regs2]) (by omega) hV.size
  obtain ⟨r₂, hf₂, hxi, ho, hb, hs₂⟩ := box_run (T := T) (E := E) (m := { m with depth := m.depth + 1 }) (x := "x1") (p := i)
    (regs := r₁) ((hf₁ _ (by decide)).trans (by simp [regs2, regs_set_apply])) hilt
  have h0 : r₂ "x0" = some (wptr a) := (hf₂ _ (by decide)).trans ((hf₁ _ (by decide)).trans (by simp [regs2]))
  have hnn : r₂ "n" = some (w64 xs.length) := (hf₂ _ (by decide)).trans hn₁
  refine ops_done (regs' := r₂) (m' := { m with depth := m.depth + 1 }) ?_
    ⟨i % 2 = 1, inferInstance, hb, fun hodd => ?_, fun hev => ?_⟩
  · show execOps T E (ArrFn.size "x0" ++ ArrFn.boxTest "x1") _ = _
    rw [hs₁, ← List.append_nil (ArrFn.boxTest "x1"), hs₂]; rfl
  · have hij : i / 2 = j ∧ j < 2 ^ 63 := by rcases num_word hi with h | h <;> omega
    refine rf_cond bgo bout rfl rfl (ops_step (op_shr hxi ho hilt) (ops_step (op_lt (k := j) (L := xs.length)
      (by simp [hij.1]) (by simp [regs_set_apply, hnn]) (by omega) (by omega)) (ops_nil
      ⟨j < xs.length, inferInstance, by simp, fun hj => ?_, fun hj => hout (by omega) _⟩)))
    obtain ⟨hel, hlt⟩ := hV.el hj
    have hne0 := hV.ne0
    refine rf_ret (ops_step (op_gep (b := a) (by simp [regs_set_apply, h0]) (by omega)) (ops_step
      (op_gepDyn (b := a + 24) (k := j) (by simp) (by simp [regs_set_apply, hij.1])) (ops_step
      (op_load8 hT (by simp) (by omega) hel) (ops_step (op_zext8 (n := xs[j]) (by simp) hlt) ?_))))
    refine (fun h => h.elim fun r₃ h => ops_done h.2 ⟨_, h.1, ?_⟩) (boxOps_run (T := T) (E := E) (n := "w") (v := xs[j])
      (by simp) (by omega) (by decide))
    rw [List.getElem?_eq_getElem hj]
    exact retNum hS (by simp only [Option.getD_some]; omega) hk
  · have hj : 2 ^ 63 ≤ j := by rcases num_word hi with h | h <;> omega
    exact hout (by omega) _

/-! ## The entries that change a byte array -/

/-- `ByteArray.set!`, for an index of any size. -/
theorem run_bset [HasArr] [CntBound] [CntR R] (hT : RcLink.TOK T) {wo : Arena.W}
    (hal : ∀ a m, E (sym "pg_alloc") a m = pgAlloc a (Arena.padO wo m)) (hX : ExclB E) {a i j v b k F : Nat} {va : IVal}
    {xs : List Nat} (hS : StA K U D m₀ m G (a :: Tx)) (hx : bytesOfI? va = some xs) (hr : RObj R.arrs m₀ va a)
    (hi : RObj R.arrs m₀ (.num j) i) (hilt : i < 2 ^ 64) (hv : RObj R.arrs m₀ (.num b) v) (hvlt : v < 2 ^ 64)
    (hk : total G (a :: Tx) + (1 + k) < CntBound.W) (name : String) :
    OkOrFail (runFuncCFG T E F (BytFn.setFn name) #[wptr a, wptr i, wptr v] m)
      fun r => ∃ p, r.2 = #[wptr p] ∧ ObjRet R K G Tx m₀ k (Impure.bytesI (xs.set j (b % 256))) p r.1 := by
  have hS := hS.depth (m.depth + 1)
  obtain ⟨g, hV⟩ := hS.bytV hx hr (.inr (by simp))
  have hsm := hV.small
  have hroom := hV.room
  have bbig : blockOf (BytFn.setFn name).blocks "big" = some ArrFn.big := rfl
  have bout : blockOf (BytFn.setFn name).blocks "out" = some (ArrFn.blk "out" [] [] (.ret ("x0", .ptr))) := rfl
  have bbox : blockOf (BytFn.setFn name).blocks "box" = some (ArrFn.blk "box" [] [.binop "i" "lshr" (.i 64) "xi" "one0",
    .icmp "l" 6 (.i 64) "i" "n"] (.condBr "l" "go" [] "out" [])) := rfl
  have bgo : blockOf (BytFn.setFn name).blocks "go" = some (ArrFn.blk "go" [] (BytFn.byteOf "x2")
    (.condBr "isv" "wr" [] "big" [])) := rfl
  have bwr : blockOf (BytFn.setFn name).blocks "wr" = some (ArrFn.blk "wr" [] [.const "z0" (.i 64) 0,
    .call "a1" .ptr "pg_bytes_excl" [("x0", .ptr), ("z0", .i 64)], .gep "fd" "a1" (24 : Nat), .gepDyn "fp" "fd" "i",
    .store "v8" (.i 8) "fp"] (.ret ("a1", .ptr))) := rfl
  have hout : xs.length ≤ j → ∀ regs : Regs, regs "x0" = some (wptr a) → ∀ f,
      OkOrFail (runFrom T E (BytFn.setFn name).blocks f [] (.ret ("x0", .ptr)) regs { m with depth := m.depth + 1 })
      (RetQ R K G Tx m₀ k (Impure.bytesI (xs.set j (b % 256)))) := fun hj regs h0 f => by
    rw [List.set_eq_of_length_le hj]
    exact rf_ret (ops_nil ⟨_, h0, a, rfl, by omega, U, D, m₀, G, hS, Keep.refl G Tx m₀, hV.val, by omega⟩) f
  refine run_fn (regs := regs3 (wptr a) (wptr i) (wptr v)) rfl rfl (rf_cond bbox bout rfl rfl ?_ F)
  obtain ⟨r₁, hf₁, hn₁, hs₁⟩ := size_run (T := T) (E := E) hT (a := "x0") (p := a)
    (regs := regs3 (wptr a) (wptr i) (wptr v)) (by simp [regs3]) (by omega) hV.size
  obtain ⟨r₂, hf₂, hxi, ho, hb, hs₂⟩ := box_run (T := T) (E := E) (m := { m with depth := m.depth + 1 }) (x := "x1") (p := i)
    (regs := r₁) ((hf₁ _ (by decide)).trans (by simp [regs3, regs_set_apply])) hilt
  have h0 : r₂ "x0" = some (wptr a) := (hf₂ _ (by decide)).trans ((hf₁ _ (by decide)).trans (by simp [regs3]))
  have h2 : r₂ "x2" = some (wptr v) :=
    (hf₂ _ (by decide)).trans ((hf₁ _ (by decide)).trans (by simp [regs3, regs_set_apply]))
  have hnn : r₂ "n" = some (w64 xs.length) := (hf₂ _ (by decide)).trans hn₁
  refine ops_done (regs' := r₂) (m' := { m with depth := m.depth + 1 }) ?_
    ⟨i % 2 = 1, inferInstance, hb, fun hodd => ?_, fun hev => ?_⟩
  · show execOps T E (ArrFn.size "x0" ++ ArrFn.boxTest "x1") _ = _
    rw [hs₁, ← List.append_nil (ArrFn.boxTest "x1"), hs₂]; rfl
  · have hij : i / 2 = j ∧ j < 2 ^ 63 := by rcases num_word hi with h | h <;> omega
    refine rf_cond bgo bout rfl rfl (ops_step (op_shr hxi ho hilt) (ops_step (op_lt (k := j) (L := xs.length)
      (by simp [hij.1]) (by simp [regs_set_apply, hnn]) (by omega) (by omega)) (ops_nil
      ⟨j < xs.length, inferInstance, by simp, fun hj => ?_, fun hj => hout (by omega) _ (by simp [regs_set_apply, h0])⟩)))
    generalize hr₃ : (r₂.set "i" (w64 (i / 2))).set "l" (.int 1 (.val (if j < xs.length then 1#1 else 0#1))) = r₃
    have g0 : r₃ "x0" = some (wptr a) := by simp [← hr₃, regs_set_apply, h0]
    have g2 : r₃ "x2" = some (wptr v) := by simp [← hr₃, regs_set_apply, h2]
    have gi : r₃ "i" = some (w64 j) := by simp [← hr₃, regs_set_apply, hij.1]
    obtain ⟨r₄, hf₄, hisv, hv8, hs₄⟩ := byteOf_run (T := T) (E := E) (m := { m with depth := m.depth + 1 }) g2 hvlt
    refine rf_cond bwr bbig rfl rfl (ops_done (regs' := r₄) (m' := { m with depth := m.depth + 1 }) ?_
      ⟨v % 2 = 1, inferInstance, hisv, fun hvo => ?_, fun _ => big_run hal⟩)
    · show execOps T E (BytFn.byteOf "x2") _ = _
      rw [← List.append_nil (BytFn.byteOf "x2"), hs₄]; rfl
    · have hvb : v / 2 = b := by rcases num_word hv with h | h <;> omega
      refine rf_ret (ops_step (r₁ := r₄.set "z0" (w64 0)) rfl (ops_call (vs := [wptr a, w64 0])
        (by simp [regs_set_apply, hf₄, g0]) ((hX K U G Tx a 0 xs _ m₀ D hS hV.obj₀ (by omega) (by omega)).mono ?_)))
      rintro ⟨m1, rs⟩ ⟨p, hrs, hR⟩
      obtain ⟨U₁, D₁, m₁, G₁, cap, hI, hK₁, -, ht⟩ := hR.inB
      have hrm := hI.room
      obtain ⟨m2, m₂, hst, hI2, hK₂⟩ := hI.set hj (b := b % 256) (Nat.mod_lt _ (by decide))
      rw [w8_mod] at hst
      refine ⟨_, hrs, ops_step (op_gep (b := p) (by simp) (by omega)) (ops_step (op_gepDyn (b := p + 24) (k := j) (by simp)
        (by simp [regs_set_apply, hf₄, gi])) (ops_step (op_store (rv := w8 b) (by simp [regs_set_apply, hv8, hvb]) (by simp)
        hst) (ops_nil ⟨_, by simp [regs_set_apply], hI2.ret (hK₁.trans hK₂ fun _ h => h) (by omega)⟩)))⟩
  · have hj : 2 ^ 63 ≤ j := by rcases num_word hi with h | h <;> omega
    exact hout (by omega) _ h0

/-- `ByteArray.push`. -/
theorem run_bpush [HasArr] [CntBound] [CntR R] (hT : RcLink.TOK T) {wo : Arena.W}
    (hal : ∀ a m, E (sym "pg_alloc") a m = pgAlloc a (Arena.padO wo m)) (hX : ExclB E) {a v b k F : Nat} {va : IVal}
    {xs : List Nat} (hS : StA K U D m₀ m G (a :: Tx)) (hx : bytesOfI? va = some xs) (hr : RObj R.arrs m₀ va a)
    (hv : RObj R.arrs m₀ (.num b) v) (hvlt : v < 2 ^ 64) (hk : total G (a :: Tx) + (1 + k) < CntBound.W) (name : String) :
    OkOrFail (runFuncCFG T E F (BytFn.pushFn name) #[wptr a, wptr v] m)
      fun r => ∃ p, r.2 = #[wptr p] ∧ ObjRet R K G Tx m₀ k (Impure.bytesI (xs ++ [b % 256])) p r.1 := by
  have hS := hS.depth (m.depth + 1)
  obtain ⟨g, hV⟩ := hS.bytV hx hr (.inr (by simp))
  have hsm := hV.small
  have hroom := hV.room
  have bbig : blockOf (BytFn.pushFn name).blocks "big" = some ArrFn.big := rfl
  have bgo : blockOf (BytFn.pushFn name).blocks "go" = some (ArrFn.blk "go" [] (ArrFn.size "x0" ++
    [.const "one" (.i 64) 1, .binop "n1" "add" (.i 64) "n" "one", .call "a1" .ptr "pg_bytes_excl" [("x0", .ptr), ("n1", .i 64)],
      .gep "fd" "a1" (24 : Nat), .gepDyn "fp" "fd" "n", .store "v8" (.i 8) "fp", .gep "p8" "a1" (8 : Nat),
      .store "n1" (.i 64) "p8"]) (.ret ("a1", .ptr))) := rfl
  refine run_fn (regs := regs2 (wptr a) (wptr v)) rfl rfl (rf_cond bgo bbig rfl rfl ?_ F)
  obtain ⟨r₁, hf₁, hisv, hv8, hs₁⟩ := byteOf_run (T := T) (E := E) (m := { m with depth := m.depth + 1 }) (x := "x1") (p := v)
    (regs := regs2 (wptr a) (wptr v)) (by simp [regs2, regs_set_apply]) hvlt
  refine ops_done (regs' := r₁) (m' := { m with depth := m.depth + 1 }) ?_
    ⟨v % 2 = 1, inferInstance, hisv, fun hvo => ?_, fun _ => big_run hal⟩
  · show execOps T E (BytFn.byteOf "x1") _ = _
    rw [← List.append_nil (BytFn.byteOf "x1"), hs₁]; rfl
  · have hvb : v / 2 = b := by rcases num_word hv with h | h <;> omega
    have h0 : r₁ "x0" = some (wptr a) := (hf₁ _ (by decide)).trans (by simp [regs2])
    refine rf_ret ?_
    obtain ⟨r₂, hf₂, hn₂, hs₂⟩ := size_run (T := T) (E := E) hT h0 (by omega) hV.size
    show OkOrFail (execOps T E (ArrFn.size "x0" ++ _) _) _
    rw [hs₂]
    have h0' := (hf₂ "x0" (by decide)).trans h0
    have hv8' := (hf₂ "v8" (by decide)).trans hv8
    refine ops_step (r₁ := r₂.set "one" (w64 1)) rfl (ops_step (op_add (x := xs.length) (y := 1)
      (by simp [regs_set_apply, hn₂]) (by simp)) (ops_call (vs := [wptr a, w64 (xs.length + 1)])
      (by simp [regs_set_apply, h0']) ((hX K U G Tx a (xs.length + 1) xs _ m₀ D hS hV.obj₀ (by omega) (by omega)).mono ?_)))
    rintro ⟨m1, rs⟩ ⟨p, hrs, hR⟩
    obtain ⟨U₁, D₁, m₁, G₁, cap, hI, hK₁, hcap, ht⟩ := hR.inB
    have hrm := hI.room
    obtain ⟨hl, hl₀⟩ := hI.live (b := p + 24 + xs.length) (k := 1) (by omega) (by omega)
    obtain ⟨m2, m₂, hst, hb1, hb2, hB⟩ := both_byte hI.st.view hI.st.inv (n := b % 256) (Nat.mod_lt _ (by decide)) hl hl₀
      (by omega)
    obtain ⟨m3, m₃, hst2, hI2, hK₂⟩ := hI.app (cs := [b % 256]) (by simpa using hcap) hB
      (fun j hj => by obtain rfl : j = 0 := by simpa using hj
                      simpa using hb1)
      (fun j hj => by obtain rfl : j = 0 := by simpa using hj
                      simpa using hb2)
    rw [w8_mod] at hst
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at hst2
    refine ⟨_, hrs, ops_step (op_gep (b := p) (by simp) (by omega)) (ops_step (op_gepDyn (b := p + 24) (k := xs.length)
      (by simp) (by simp [regs_set_apply, hn₂])) (ops_step (op_store (rv := w8 b) (by simp [regs_set_apply, hv8', hvb])
      (by simp) hst) (ops_step (op_gep (b := p) (by simp [regs_set_apply]) (by omega)) (ops_step
      (op_store (rv := w64 (xs.length + 1)) (by simp [regs_set_apply]) (by simp) hst2)
      (ops_nil ⟨_, by simp [regs_set_apply], hI2.ret (hK₁.trans hK₂ fun _ h => h) (by omega)⟩)))))⟩

/-- `ByteArray.append`: the second byte array is borrowed, and can be the first one. -/
theorem run_bappend [HasArr] [CntBound] [CntR R] (hT : RcLink.TOK T) (hX : ExclB E) {a b k F : Nat} {va vb : IVal}
    {xs ys : List Nat} (hS : StA K U D m₀ m G (a :: Tx)) (hx : bytesOfI? va = some xs) (hr : RObj R.arrs m₀ va a)
    (hy : bytesOfI? vb = some ys) (hrb : RObj R.arrs m₀ vb b) (hH : Held G Tx b)
    (hk : total G (a :: Tx) + (1 + k) < CntBound.W) (name : String) :
    OkOrFail (runFuncCFG T E F (BytFn.appendFn name) #[wptr a, wptr b] m)
      fun r => ∃ p, r.2 = #[wptr p] ∧ ObjRet R K G Tx m₀ k (Impure.bytesI (xs ++ ys)) p r.1 := by
  have hS := hS.depth (m.depth + 1)
  obtain ⟨g, hV⟩ := hS.bytV hx hr (.inr (by simp))
  have hHb : Held G (a :: Tx) b := hH.mono_T fun _ h => List.mem_cons_of_mem _ h
  obtain ⟨gb, hW⟩ := hS.bytV hy hrb hHb.ref
  have hsm := hV.small
  have hroom := hV.room
  have hsm' := hW.small
  have hroom' := hW.room
  have hbne := hW.ne0
  refine run_fn (regs := regs2 (wptr a) (wptr b)) rfl rfl (rf_ret ?_ F)
  obtain ⟨r₁, hf₁, hn₁, hs₁⟩ := size_run (T := T) (E := E) hT (a := "x0") (p := a) (regs := regs2 (wptr a) (wptr b))
    (by simp [regs2]) (by omega) hV.size
  have h0 : r₁ "x0" = some (wptr a) := (hf₁ _ (by decide)).trans (by simp [regs2])
  have h1 : r₁ "x1" = some (wptr b) := (hf₁ _ (by decide)).trans (by simp [regs2, regs_set_apply])
  show OkOrFail (execOps T E (ArrFn.size "x0" ++ [.gep "qs" "x1" (8 : Nat), .load "k" (.i 64) "qs",
    .binop "n1" "add" (.i 64) "n" "k", .call "a1" .ptr "pg_bytes_excl" [("x0", .ptr), ("n1", .i 64)],
    .gep "fd" "a1" (24 : Nat), .gepDyn "dp" "fd" "n", .gep "sp" "x1" (24 : Nat), .memcpy "dp" "sp" "k",
    .gep "p8" "a1" (8 : Nat), .store "n1" (.i 64) "p8"]) _) _
  rw [hs₁]
  refine ops_step (op_gep h1 (by omega)) (ops_step (op_load64 hT (q := b + 8) (by simp) (by omega) hW.size) (ops_step
    (op_add (x := xs.length) (y := ys.length) (by simp [regs_set_apply, hn₁]) (by simp))
    (ops_call (vs := [wptr a, w64 (xs.length + ys.length)]) (by simp [regs_set_apply, h0])
    ((hX K U G Tx a (xs.length + ys.length) xs _ m₀ D hS hV.obj₀ (by omega) (by omega)).mono ?_))))
  rintro ⟨m1, rs⟩ ⟨p, hrs, hR⟩
  obtain ⟨U₁, D₁, m₁, G₁, cap, hI, hK₁, hcap, ht⟩ := hR.inB
  have hrm := hI.room
  obtain ⟨hl, hl₀⟩ := hI.live (b := p + 24 + xs.length) (k := ys.length) (by omega) (by omega)
  -- the second byte array is still there, apart from the result
  have hrb₁ : RObj R.arrs m₁ (Impure.bytesI ys) b := robj_keepA hS.view hS.heap.toCHeapX hS.closed
    (fun q hq => hS.closed q (List.mem_append_left _ (List.mem_cons_of_mem _ hq))) hK₁ (sVal_bytesI ys) hH hW.val
  have hHb₁ : Held G₁ Tx b := hH.curF hK₁ fun _ h => h
  obtain ⟨gb₁, hW₁⟩ := hI.st.bytV (ArrF.bytesOfI?_bytesI ys) hrb₁
    (hHb₁.mono_T fun _ h => List.mem_cons_of_mem _ h).ref
  obtain ⟨gp, hgp, hgpa, hBp, href, hgs⟩ := hI.ent
  subst hgpa
  have hne : gb₁.a ≠ gp.a := by
    rw [hW₁.addr]; exact fun he => Live.Reu.Held.ne_unique hBp.even href (he ▸ hHb₁)
  have hdis := (hI.st.heap.udisj.disj gb₁ (hI.st.heap.sub _ hW₁.mem) gp (hI.st.heap.sub _ hgp) hne).2
  have hbs : 24 + ys.length ≤ gb₁.s := (SrcB.of hW₁.byt (hW₁.addr.symm ▸ hW₁.obj)).len
  have hba := hW₁.addr
  obtain ⟨hsl, hsl₀⟩ := hI.st.live2B hW₁.byt (b := b + 24) (k := ys.length) (by omega) (by omega)
  obtain ⟨m2, m₂, hcp, hb1, hb2, hB⟩ := both_cpy hI.st.view hI.st.inv (xs := ys) hsl hsl₀ hl hl₀ (by omega) (by omega)
    (by omega) (fun i hi => hW₁.obj.el hi) (fun i hi => hW₁.obj₀.el hi)
  obtain ⟨m3, m₃, hst2, hI2, hK₂⟩ := hI.app hcap hB hb1 hb2
  refine ⟨_, hrs, ops_step (op_gep (b := gp.a) (by simp) (by omega)) (ops_step (op_gepDyn (b := gp.a + 24) (k := xs.length)
    (by simp) (by simp [regs_set_apply, hn₁])) (ops_step (op_gep (b := b) (by simp [regs_set_apply, h1]) (by omega))
    (ops_step (op_memcpy (q := gp.a + 24 + xs.length) (p := b + 24) (len := ys.length) (by simp [regs_set_apply]) (by simp)
      (by simp [regs_set_apply]) (by omega) hcp) (ops_step (op_gep (b := gp.a) (by simp [regs_set_apply]) (by omega))
    (ops_step (op_store (rv := w64 (xs.length + ys.length)) (by simp [regs_set_apply]) (by simp) hst2)
    (ops_nil ⟨_, by simp [regs_set_apply], hI2.ret (hK₁.trans hK₂ fun _ h => h) (by omega)⟩))))))⟩

/-! ## The entries that make a byte array -/

/-- A new byte array in the heap is the result. -/
theorem Cell.retB [HasArr] [CntBound] {e : CEnt} {cap k : Nat} {bs : List Nat} (h : Cell K [] U D m₀ m G Tx e)
    (hws : e.ws = []) (hh : HdrB m e bs.length cap) (hl : bs.length ≤ cap) (hc : cap ≤ 2 ^ 32)
    (hs : ∀ k (hk : k < bs.length), BytesVal m (e.a + 24 + k) 1 bs[k]) (hK : Keep G (Tx ++ G.map CEnt.a) M G m₀)
    (hk : total G Tx + (1 + k) < CntBound.W) : RetQ R K G Tx M k (Impure.bytesI bs) (wptr e.a, m) := by
  obtain ⟨a1, a2, -, a4, -, a6⟩ := h.enterB hws hh hl hc hs
  have := h.lt
  exact ⟨e.a, rfl, by omega, U, D, m₀, e :: G, ⟨h.view, h.inv, a1, a2⟩,
    (hK.mono fun _ he => List.mem_cons_of_mem _ he).mono_T fun a ha => List.mem_append_left _ ha, robj_byt a4, by omega⟩

/-- `ByteArray.emptyWithCapacity`: the capacity changes nothing of the value. -/
theorem run_bempty [HasArr] [CntBound] {wo : Arena.W}
    (hal : ∀ a m, E (sym "pg_alloc") a m = pgAlloc a (Arena.padO wo m)) (hS : StA K U D m₀ m G Tx) {i k F : Nat}
    (hilt : i < 2 ^ 64) (hk : total G Tx + (1 + k) < CntBound.W) (name : String) :
    OkOrFail (runFuncCFG T E F (BytFn.emptyFn name) #[wptr i] m)
      fun r => ∃ p, r.2 = #[wptr p] ∧ ObjRet R K G Tx m₀ k (Impure.bytesI []) p r.1 := by
  have hS := hS.depth (m.depth + 1)
  have bnone : blockOf (BytFn.emptyFn name).blocks "none" = some (ArrFn.blk "none" [] [] (.br "new" [("z0", .i 64)])) := rfl
  have bbox : blockOf (BytFn.emptyFn name).blocks "box" = some (ArrFn.blk "box" [] [.binop "c" "lshr" (.i 64) "xi" "one0",
    .const "lim" (.i 64) arrMax, .icmp "l" 7 (.i 64) "c" "lim"] (.condBr "l" "some" [] "none" [])) := rfl
  have bsome : blockOf (BytFn.emptyFn name).blocks "some" = some (ArrFn.blk "some" [] [] (.br "new" [("c", .i 64)])) := rfl
  have bnew : blockOf (BytFn.emptyFn name).blocks "new" = some (ArrFn.blk "new" [("cn", .i 64)] (BytFn.newOps "z0" "cn")
    (.ret ("b", .ptr))) := rfl
  have hnew : ∀ (cap : Nat), cap ≤ 2 ^ 32 → ∀ regs : Regs, regs "z0" = some (w64 0) → regs "cn" = some (w64 cap) → ∀ f,
      OkOrFail (runFrom T E (BytFn.emptyFn name).blocks f (BytFn.newOps "z0" "cn") (.ret ("b", .ptr)) regs
        { m with depth := m.depth + 1 }) (RetQ R K G Tx m₀ k (Impure.bytesI [])) := fun cap hc regs hz hcn f => by
    refine rf_ret ?_ f
    rw [← List.append_nil (BytFn.newOps "z0" "cn")]
    refine newB_run hal hz hcn (by decide) (by decide) (by decide) (by omega) hS.view hS.inv hS.heap hS.closed ?_
    intro r m' e D' m₀' hf hb hws hC hH hK _
    exact ops_nil ⟨_, hb, hC.retB hws hH (Nat.zero_le _) hc (fun k hk => absurd hk (Nat.not_lt_zero k)) hK hk⟩
  have hnone : ∀ regs : Regs, regs "z0" = some (w64 0) → ∀ f, OkOrFail (runFrom T E (BytFn.emptyFn name).blocks f []
      (.br "new" [("z0", .i 64)]) regs { m with depth := m.depth + 1 }) (RetQ R K G Tx m₀ k (Impure.bytesI [])) :=
    fun regs hz f => rf_br bnew (ops_nil ⟨[w64 0], regs.set "cn" (w64 0), by simp [hz], rfl,
      hnew 0 (by decide) _ (by simp [regs_set_apply, hz]) (by simp)⟩) f
  refine run_fn (regs := regs1 (wptr i)) rfl rfl (rf_cond bbox bnone rfl rfl ?_ F)
  obtain ⟨r₁, hf₁, hxi, ho, hb, hs₁⟩ := box_run (T := T) (E := E) (m := { m with depth := m.depth + 1 }) (x := "x0") (p := i)
    (regs := regs1 (wptr i)) (by simp [regs1]) hilt
  show OkOrFail (execOps T E (ArrFn.boxTest "x0" ++ [.const "z0" (.i 64) 0]) _) _
  rw [hs₁]
  refine ops_step (r₁ := r₁.set "z0" (w64 0)) rfl (ops_nil ⟨i % 2 = 1, inferInstance, by simp only [regs_set_apply]; exact hb,
    fun _ => ?_, fun _ => hnone _ (by simp)⟩)
  refine rf_cond bsome bnone rfl rfl (ops_step (op_shr (p := i) (by simp [regs_set_apply, hxi]) (by simp [regs_set_apply, ho])
    hilt) (ops_step (r₁ := ((r₁.set "z0" (w64 0)).set "c" (w64 (i / 2))).set "lim" (w64 arrMax)) rfl
    (ops_step (op_le (k := i / 2) (L := arrMax) (by simp [regs_set_apply]) (by simp) (by omega) (by decide)) (ops_nil
    ⟨i / 2 ≤ arrMax, inferInstance, by simp, fun hc => ?_, fun _ => hnone _ (by simp [regs_set_apply])⟩))))
  have hm : i / 2 ≤ 2 ^ 31 := hc
  exact rf_br bnew (ops_nil ⟨[w64 (i / 2)], _, by simp [regs_set_apply], rfl,
    hnew (i / 2) (by omega) _ (by simp [regs_set_apply]) (by simp)⟩)

/-- `ByteArray.extract`, for bounds of any size. -/
theorem run_bextract [HasArr] [CntBound] [CntR R] (hT : RcLink.TOK T) {wo : Arena.W}
    (hal : ∀ a m, E (sym "pg_alloc") a m = pgAlloc a (Arena.padO wo m)) (hS : StA K U D m₀ m G Tx) {a p i q j k F : Nat}
    {va : IVal} {xs : List Nat} (hx : bytesOfI? va = some xs) (hr : RObj R.arrs m₀ va a) (hH : Held G Tx a)
    (hi : RObj R.arrs m₀ (.num i) p) (hplt : p < 2 ^ 64) (hj : RObj R.arrs m₀ (.num j) q) (hqlt : q < 2 ^ 64)
    (hk : total G Tx + (1 + k) < CntBound.W) (name : String) :
    OkOrFail (runFuncCFG T E F (BytFn.extractFn name) #[wptr a, wptr p, wptr q] m)
      fun r => ∃ p, r.2 = #[wptr p] ∧ ObjRet R K G Tx m₀ k (Impure.bytesI ((xs.drop i).take (j - i))) p r.1 := by
  have hS := hS.depth (m.depth + 1)
  obtain ⟨g, hV⟩ := hS.bytV hx hr hH.ref
  have hsm := hV.small
  have hroom := hV.room
  have bnone : blockOf (BytFn.extractFn name).blocks "none" =
    some (ArrFn.blk "none" [] [] (.br "new" [("z0", .i 64), ("z0", .i 64)])) := rfl
  have bib : blockOf (BytFn.extractFn name).blocks "ib" = some (ArrFn.blk "ib" [] [.binop "i" "lshr" (.i 64) "xi" "one0",
    .icmp "l" 6 (.i 64) "i" "n"] (.condBr "l" "in" [] "none" [])) := rfl
  have bin : blockOf (BytFn.extractFn name).blocks "in" = some (ArrFn.blk "in" [] [.cast "yi" "ptrtoint" .ptr (.i 64) "x2",
    .binop "yl" "and" (.i 64) "yi" "one0", .icmp "isj" 0 (.i 64) "yl" "one0"] (.condBr "isj" "jb" [] "top" [])) := rfl
  have bjb : blockOf (BytFn.extractFn name).blocks "jb" = some (ArrFn.blk "jb" [] [.binop "j" "lshr" (.i 64) "yi" "one0",
    .icmp "l2" 6 (.i 64) "j" "n"] (.condBr "l2" "cut" [] "top" [])) := rfl
  have btop : blockOf (BytFn.extractFn name).blocks "top" = some (ArrFn.blk "top" [] [.binop "m0" "sub" (.i 64) "n" "i"]
    (.br "new" [("i", .i 64), ("m0", .i 64)])) := rfl
  have bcut : blockOf (BytFn.extractFn name).blocks "cut" = some (ArrFn.blk "cut" [] [.icmp "l3" 6 (.i 64) "i" "j"]
    (.condBr "l3" "some" [] "none" [])) := rfl
  have bsome : blockOf (BytFn.extractFn name).blocks "some" = some (ArrFn.blk "some" [] [.binop "m1" "sub" (.i 64) "j" "i"]
    (.br "new" [("i", .i 64), ("m1", .i 64)])) := rfl
  have bnew : blockOf (BytFn.extractFn name).blocks "new" = some (ArrFn.blk "new" [("from", .i 64), ("len", .i 64)]
    (BytFn.newOps "len" "len" ++ [.gep "sd" "x0" (24 : Nat), .gepDyn "sp" "sd" "from", .gep "dp" "b" (24 : Nat),
      .memcpy "dp" "sp" "len"]) (.ret ("b", .ptr))) := rfl
  -- the bytes from `s` on, `l` of them
  have hnew : ∀ (s l : Nat), s + l ≤ xs.length → ∀ regs : Regs, regs "x0" = some (wptr a) → regs "from" = some (w64 s) →
      regs "len" = some (w64 l) → ∀ f, OkOrFail (runFrom T E (BytFn.extractFn name).blocks f
        (BytFn.newOps "len" "len" ++ [.gep "sd" "x0" (24 : Nat), .gepDyn "sp" "sd" "from", .gep "dp" "b" (24 : Nat),
          .memcpy "dp" "sp" "len"]) (.ret ("b", .ptr)) regs { m with depth := m.depth + 1 })
        (RetQ R K G Tx m₀ k (Impure.bytesI ((xs.drop s).take l))) := fun s l hsl regs h0 hfr hln f => by
    refine rf_ret ?_ f
    have hL : ((xs.drop s).take l).length = l := by simp only [List.length_take, List.length_drop]; omega
    refine newB_run hal hln hln (by decide) (by decide) (by omega) (by omega) hS.view hS.inv hS.heap hS.closed ?_
    intro r m' e D' m₀' hf hb hws hC hH' hK hsrc
    have hgU := hS.heap.sub g hV.mem
    obtain ⟨hne, hs⟩ := hsrc g hgU
    have hs := hs xs (SrcB.of hV.byt (hV.addr.symm ▸ hV.obj))
    obtain ⟨m2, hcp, hH2, -, hel, m₂, hC2, hK2⟩ := hC.copyB (k := s) hH' (List.mem_cons_of_mem _ hgU) hne hs
      (xs := (xs.drop s).take l) (fun i hi => ⟨by omega, by simp⟩) (by omega) (by omega)
    have helt := hC.lt
    rw [hL, hV.addr] at hcp
    refine ops_step (op_gep (b := a) ((hf _ (by decide)).trans h0) (by omega)) (ops_step (op_gepDyn (b := a + 24) (k := s)
      (by simp) (by simp [regs_set_apply, hf "from" (by decide), hfr])) (ops_step (op_gep (b := e.a)
      (by simp [regs_set_apply, hb]) (by omega)) (ops_step (op_memcpy (q := e.a + 24) (p := a + 24 + s) (len := l) (by simp)
      (by simp [regs_set_apply]) (by simp [regs_set_apply, hf "len" (by decide), hln]) (by omega) hcp) (ops_nil
      ⟨_, by simp [regs_set_apply, hb], hC2.retB hws (by rw [hL]; exact hH2) (by omega) (by omega) hel
        (hK.trans hK2 fun _ h => h) hk⟩))))
  have hnone : (xs.drop i).take (j - i) = [] → ∀ regs : Regs, regs "x0" = some (wptr a) → regs "z0" = some (w64 0) → ∀ f,
      OkOrFail (runFrom T E (BytFn.extractFn name).blocks f [] (.br "new" [("z0", .i 64), ("z0", .i 64)]) regs
        { m with depth := m.depth + 1 }) (RetQ R K G Tx m₀ k (Impure.bytesI ((xs.drop i).take (j - i)))) :=
    fun he regs h0 hz f => by
      rw [he]
      exact rf_br bnew (ops_nil ⟨[w64 0, w64 0], (regs.set "len" (w64 0)).set "from" (w64 0), by simp [hz], rfl,
        hnew 0 0 (Nat.zero_le _) _ (by simp [regs_set_apply, h0]) (by simp) (by simp [regs_set_apply])⟩) f
  refine run_fn (regs := regs3 (wptr a) (wptr p) (wptr q)) rfl rfl (rf_cond bib bnone rfl rfl ?_ F)
  obtain ⟨r₁, hf₁, hn₁, hs₁⟩ := size_run (T := T) (E := E) hT (a := "x0") (p := a)
    (regs := regs3 (wptr a) (wptr p) (wptr q)) (by simp [regs3]) (by omega) hV.size
  obtain ⟨r₂, hf₂, hxi, ho, hb, hs₂⟩ := box_run (T := T) (E := E) (m := { m with depth := m.depth + 1 }) (x := "x1") (p := p)
    (regs := r₁) ((hf₁ _ (by decide)).trans (by simp [regs3, regs_set_apply])) hplt
  have h0 : r₂ "x0" = some (wptr a) := (hf₂ _ (by decide)).trans ((hf₁ _ (by decide)).trans (by simp [regs3]))
  have h2 : r₂ "x2" = some (wptr q) :=
    (hf₂ _ (by decide)).trans ((hf₁ _ (by decide)).trans (by simp [regs3, regs_set_apply]))
  have hnn : r₂ "n" = some (w64 xs.length) := (hf₂ _ (by decide)).trans hn₁
  show OkOrFail (execOps T E ((ArrFn.size "x0" ++ ArrFn.boxTest "x1") ++ [.const "z0" (.i 64) 0]) _) _
  rw [List.append_assoc, hs₁, hs₂]
  refine ops_step (r₁ := r₂.set "z0" (w64 0)) rfl (ops_nil ⟨p % 2 = 1, inferInstance, by simp only [regs_set_apply]; exact hb,
    fun hodd => ?_, fun hev => ?_⟩)
  rotate_left
  · have : 2 ^ 63 ≤ i := by rcases num_word hi with h | h <;> omega
    exact hnone (by rw [List.drop_eq_nil_of_le (by omega), List.take_nil]) _ (by simp [regs_set_apply, h0]) (by simp)
  have hpi : p / 2 = i ∧ i < 2 ^ 63 := by rcases num_word hi with h | h <;> omega
  refine rf_cond bin bnone rfl rfl (ops_step (op_shr (p := p) (by simp [regs_set_apply, hxi]) (by simp [regs_set_apply, ho])
    hplt) (ops_step (op_lt (k := i) (L := xs.length) (by simp [hpi.1]) (by simp [regs_set_apply, hnn]) (by omega) (by omega))
    (ops_nil ⟨i < xs.length, inferInstance, by simp, fun hin => ?_, fun hin => hnone
      (by rw [List.drop_eq_nil_of_le (by omega), List.take_nil]) _ (by simp [regs_set_apply, h0]) (by simp [regs_set_apply])⟩)))
  generalize hr₃ : ((r₂.set "z0" (w64 0)).set "i" (w64 (p / 2))).set "l" (.int 1 (.val (if i < xs.length then 1#1 else 0#1)))
    = r₃
  have g0 : r₃ "x0" = some (wptr a) := by simp [← hr₃, regs_set_apply, h0]
  have g2 : r₃ "x2" = some (wptr q) := by simp [← hr₃, regs_set_apply, h2]
  have gi : r₃ "i" = some (w64 i) := by simp [← hr₃, regs_set_apply, hpi.1]
  have gn : r₃ "n" = some (w64 xs.length) := by simp [← hr₃, regs_set_apply, hnn]
  have gz : r₃ "z0" = some (w64 0) := by simp [← hr₃, regs_set_apply]
  have go : r₃ "one0" = some (w64 1) := by simp [← hr₃, regs_set_apply, ho]
  -- to the end of the byte array
  have htop : xs.length ≤ j → ∀ regs : Regs, regs "x0" = some (wptr a) → regs "i" = some (w64 i) →
      regs "n" = some (w64 xs.length) → ∀ f, OkOrFail (runFrom T E (BytFn.extractFn name).blocks f
        [.binop "m0" "sub" (.i 64) "n" "i"] (.br "new" [("i", .i 64), ("m0", .i 64)]) regs { m with depth := m.depth + 1 })
        (RetQ R K G Tx m₀ k (Impure.bytesI ((xs.drop i).take (j - i)))) := fun hj regs h0 hi hn f => by
    have he : (xs.drop i).take (j - i) = (xs.drop i).take (xs.length - i) := by
      rw [List.take_of_length_le (by simp only [List.length_drop]; omega), List.take_of_length_le (by simp)]
    rw [he]
    exact rf_br bnew (ops_step (op_sub hn hi (by omega) (by omega)) (ops_nil ⟨[w64 i, w64 (xs.length - i)], _,
      by simp [regs_set_apply, hi], rfl, hnew i (xs.length - i) (by omega) _ (by simp [regs_set_apply, h0]) (by simp)
        (by simp [regs_set_apply])⟩)) f
  have hqn : (BitVec.ofNat 64 q).toNat = q := by simpa using hqlt
  refine rf_cond bjb btop rfl rfl (ops_step (op_ptrtoint g2) (ops_done (regs' := ((r₃.set "yi" (w64 q)).set "yl"
    (.int 64 (.val (BitVec.ofNat 64 q &&& 1#64)))).set "isj" (.int 1 (.val (if q % 2 = 1 then 1#1 else 0#1))))
    (m' := { m with depth := m.depth + 1 }) ?_ ⟨q % 2 = 1, inferInstance, by simp, fun hodd' => ?_, fun hev' => ?_⟩))
  · unfold w64 at go ⊢
    ops [go, lowbit_and, hqn, ofBool_if]
  rotate_left
  · have : 2 ^ 63 ≤ j := by rcases num_word hj with h | h <;> omega
    exact htop (by omega) _ (by simp [regs_set_apply, g0]) (by simp [regs_set_apply, gi]) (by simp [regs_set_apply, gn])
  have hqj : q / 2 = j ∧ j < 2 ^ 63 := by rcases num_word hj with h | h <;> omega
  refine rf_cond bcut btop rfl rfl (ops_step (op_shr (p := q) (by simp [regs_set_apply]) (by simp [regs_set_apply, go]) hqlt)
    (ops_step (op_lt (k := j) (L := xs.length) (by simp [hqj.1]) (by simp [regs_set_apply, gn]) (by omega) (by omega))
    (ops_nil ⟨j < xs.length, inferInstance, by simp, fun hjn => ?_, fun hjn => htop (by omega) _
      (by simp [regs_set_apply, g0]) (by simp [regs_set_apply, gi]) (by simp [regs_set_apply, gn])⟩)))
  refine rf_cond bsome bnone rfl rfl (ops_step (op_lt (k := i) (L := j) (by simp [regs_set_apply, gi])
    (by simp [regs_set_apply, hqj.1]) (by omega) (by omega)) (ops_nil ⟨i < j, inferInstance, by simp, fun hij => ?_,
      fun hij => hnone (by rw [show j - i = 0 by omega]; rfl) _ (by simp [regs_set_apply, g0]) (by simp [regs_set_apply, gz])⟩))
  exact rf_br bnew (ops_step (op_sub (x := j) (y := i) (by simp [regs_set_apply, hqj.1]) (by simp [regs_set_apply, gi])
    (by omega) (by omega)) (ops_nil ⟨[w64 i, w64 (j - i)], _, by simp [regs_set_apply, gi], rfl,
      hnew i (j - i) (by omega) _ (by simp [regs_set_apply, g0]) (by simp) (by simp [regs_set_apply])⟩))

/-! ## The comparison -/

/-- `ByteArray.decEq`. -/
theorem run_bdecEq [CntBound] [CntR R] (hT : RcLink.TOK T) (hS : StA K U D m₀ m G Tx) {a b k F : Nat} {va vb : IVal}
    {xs ys : List Nat} (hx : bytesOfI? va = some xs) (hr : RObj R.arrs m₀ va a) (hH : Held G Tx a)
    (hy : bytesOfI? vb = some ys) (hrb : RObj R.arrs m₀ vb b) (hHb : Held G Tx b)
    (hk : total G Tx + (1 + k) < CntBound.W) (name : String) :
    OkOrFail (runFuncCFG T E F (BytFn.decEqFn name) #[wptr a, wptr b] m)
      fun r => ∃ p, r.2 = #[wptr p] ∧ ObjRet R K G Tx m₀ k (Impure.boolI (xs == ys)) p r.1 := by
  have hS := hS.depth (m.depth + 1)
  obtain ⟨g, hV⟩ := hS.bytV hx hr hH.ref
  obtain ⟨gb, hW⟩ := hS.bytV hy hrb hHb.ref
  have hsm := hV.small
  have hroom := hV.room
  have hsm' := hW.small
  have hroom' := hW.room
  have byes : blockOf (BytFn.decEqFn name).blocks "yes" = some (BytFn.retBox "yes" 3) := rfl
  have bno : blockOf (BytFn.decEqFn name).blocks "no" = some (BytFn.retBox "no" 1) := rfl
  have bstart : blockOf (BytFn.decEqFn name).blocks "start" = some (ArrFn.blk "start" [] [.gep "fd" "x0" (24 : Nat),
    .gep "gd" "x1" (24 : Nat)] (.br "cp" [("z0", .i 64)])) := rfl
  have bcp : blockOf (BytFn.decEqFn name).blocks "cp" = some (ArrFn.blk "cp" [("i", .i 64)] [.icmp "t" 6 (.i 64) "i" "n"]
    (.condBr "t" "body" [] "yes" [])) := rfl
  have bbody : blockOf (BytFn.decEqFn name).blocks "body" = some (ArrFn.blk "body" [] [.gepDyn "fp" "fd" "i",
    .load "v" (.i 8) "fp", .gepDyn "gp" "gd" "i", .load "w" (.i 8) "gp", .icmp "q" 0 (.i 8) "v" "w"]
    (.condBr "q" "next" [] "no" [])) := rfl
  have bnext : blockOf (BytFn.decEqFn name).blocks "next" = some (ArrFn.blk "next" [] ArrFn.nextOps
    (.br "cp" [("i1", .i 64)])) := rfl
  have hyes : xs = ys → ∀ (regs : Regs) f, OkOrFail (runFrom T E (BytFn.decEqFn name).blocks f
      (BytFn.retBox "yes" 3).ops.toList (BytFn.retBox "yes" 3).term regs { m with depth := m.depth + 1 })
      (RetQ R K G Tx m₀ k (Impure.boolI (xs == ys))) := fun he regs f => by
    rw [show Impure.boolI (xs == ys) = .num 1 by simp [Impure.boolI, he]]
    exact retBox_run (n := 1) rfl hS (by decide) hk f
  have hno : xs ≠ ys → ∀ (regs : Regs) f, OkOrFail (runFrom T E (BytFn.decEqFn name).blocks f
      (BytFn.retBox "no" 1).ops.toList (BytFn.retBox "no" 1).term regs { m with depth := m.depth + 1 })
      (RetQ R K G Tx m₀ k (Impure.boolI (xs == ys))) := fun he regs f => by
    rw [show Impure.boolI (xs == ys) = .num 0 by simp [Impure.boolI, he]]
    exact retBox_run (n := 0) rfl hS (by decide) hk f
  -- the loop from the index `i` on, before which the bytes agree
  have hloop : xs.length = ys.length → ∀ (r i : Nat), i + r = xs.length → (∀ j (h1 : j < xs.length) (h2 : j < ys.length),
      j < i → xs[j] = ys[j]) → ∀ regs : Regs, regs "fd" = some (wptr (a + 24)) → regs "gd" = some (wptr (b + 24)) →
      regs "n" = some (w64 xs.length) → regs "i" = some (w64 i) → ∀ f, OkOrFail (runFrom T E (BytFn.decEqFn name).blocks f
        [.icmp "t" 6 (.i 64) "i" "n"] (.condBr "t" "body" [] "yes" []) regs { m with depth := m.depth + 1 })
        (RetQ R K G Tx m₀ k (Impure.boolI (xs == ys))) := by
    intro hlen r
    induction r with
    | zero =>
      intro i hi hag regs hfd hgd hn hir
      refine rf_cond bbody byes rfl rfl (ops_step (op_lt hir hn (by omega) (by omega)) (ops_nil
        ⟨i < xs.length, inferInstance, by simp, fun h => absurd h (by omega), fun _ => hyes ?_ _⟩))
      exact List.ext_getElem hlen fun j h1 h2 => hag j h1 h2 (by omega)
    | succ r ih =>
      intro i hi hag regs hfd hgd hn hir
      have hin : i < xs.length := by omega
      have hin' : i < ys.length := by omega
      refine rf_cond bbody byes rfl rfl (ops_step (op_lt hir hn (by omega) (by omega)) (ops_nil
        ⟨i < xs.length, inferInstance, by simp, fun _ => ?_, fun h => absurd hin h⟩))
      obtain ⟨he, hlt⟩ := hV.el hin
      obtain ⟨he', hlt'⟩ := hW.el hin'
      refine rf_cond bnext bno rfl rfl (ops_step (op_gepDyn (b := a + 24) (k := i) (by simp [regs_set_apply, hfd])
        (by simp [regs_set_apply, hir])) (ops_step (op_load8 hT (by simp) (by omega) he) (ops_step
        (op_gepDyn (b := b + 24) (k := i) (by simp [regs_set_apply, hgd]) (by simp [regs_set_apply, hir])) (ops_step
        (op_load8 hT (by simp) (by omega) he') (ops_step (op_eq (k := xs[i]) (L := ys[i]) (by simp [regs_set_apply, w8])
        (by simp [w8]) (by omega) (by omega)) (ops_nil ⟨xs[i] = ys[i], inferInstance, by simp, fun heq => ?_,
          fun hne => hno (fun h => hne (by subst h; rfl)) _⟩))))))
      refine rf_br bcp (ops_step rfl (ops_step (op_add (x := i) (y := 1) (by simp [regs_set_apply, hir])
        (by simp [w64])) (ops_nil ⟨[w64 (i + 1)], _, by simp, rfl, ih (i + 1) (by omega) (fun j h1 h2 h3 => ?_) _
          (by simp [regs_set_apply, hfd]) (by simp [regs_set_apply, hgd]) (by simp [regs_set_apply, hn]) (by simp)⟩)))
      by_cases hji : j = i
      · subst hji; exact heq
      · exact hag j h1 h2 (by omega)
  refine run_fn (regs := regs2 (wptr a) (wptr b)) rfl rfl (rf_cond bstart bno rfl rfl ?_ F)
  obtain ⟨r₁, hf₁, hn₁, hs₁⟩ := size_run (T := T) (E := E) hT (a := "x0") (p := a) (regs := regs2 (wptr a) (wptr b))
    (by simp [regs2]) (by omega) hV.size
  have h0 : r₁ "x0" = some (wptr a) := (hf₁ _ (by decide)).trans (by simp [regs2])
  have h1 : r₁ "x1" = some (wptr b) := (hf₁ _ (by decide)).trans (by simp [regs2, regs_set_apply])
  show OkOrFail (execOps T E (ArrFn.size "x0" ++ [.gep "qs" "x1" (8 : Nat), .load "k" (.i 64) "qs", .const "z0" (.i 64) 0,
    .icmp "e" 0 (.i 64) "n" "k"]) _) _
  rw [hs₁]
  refine ops_step (op_gep h1 (by omega)) (ops_step (op_load64 hT (q := b + 8) (by simp) (by omega) hW.size) (ops_step
    (r₁ := ((r₁.set "qs" (wptr (b + 8))).set "k" (w64 ys.length)).set "z0" (w64 0)) rfl (ops_step
    (op_eq (k := xs.length) (L := ys.length) (by simp [regs_set_apply, hn₁, w64]) (by simp [regs_set_apply, w64]) (by omega)
    (by omega)) (ops_nil ⟨xs.length = ys.length, inferInstance, by simp, fun hlen => ?_,
      fun hlen => hno (fun h => hlen (by rw [h])) _⟩))))
  refine rf_br bcp (ops_step (op_gep (b := a) (by simp [regs_set_apply, h0]) (by omega)) (ops_step (op_gep (b := b)
    (by simp [regs_set_apply, h1]) (by omega)) (ops_nil ⟨[w64 0], _, by simp [regs_set_apply], rfl,
      hloop hlen xs.length 0 (by omega) (fun j _ _ h => absurd h (Nat.not_lt_zero j)) _ (by simp [regs_set_apply])
        (by simp [regs_set_apply]) (by simp [regs_set_apply, hn₁]) (by simp)⟩)))

end PureVeir.Proof.RcMain.Free.Arr
