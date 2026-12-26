module

public import PureVeir.Proof.Mpn.Rules
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Numbers as operands and as results

* `View m a ls`: the number at `a` as an array of at least one limb: a box `n` as `[n]`, an object
  as its limbs. `NatObj.view`: every number has a view.
* `lenFn`, `pg_nat_len(x)`: the number of limbs of the view.
* `limbsFn`, `pg_nat_limbs(x, buf)`: the address of the limbs. The limb of a box is stored in
  `buf`, 8 bytes that the caller gives (the first word of a new array, or a frame object).
* `natFn`, `pg_limbs_nat(d, n)`: **normalisation**: the number with the limbs `d[0..n]`. It strips
  the zero limbs at the top; the result is a box when the number is below `2^63`, else a new number
  object with the array at `d`.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Views -/

/-- The number at `a` as an array of at least one limb. -/
def View (m : MemoryState) (a : Nat) (ls : List Nat) : Prop :=
  (∃ n, n < 2 ^ 63 ∧ a = boxWord n ∧ ls = [n]) ∨
    (∃ d, LimbObj m a d ls ∧ Norm ls ∧ 2 ^ 63 ≤ lval ls)

theorem _root_.PureVeir.Proof.NatObj.view {m : MemoryState} {a n : Nat} (h : NatObj limbRep m a n) :
    ∃ ls, View m a ls ∧ lval ls = n := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨[n], .inl ⟨n, h1, h2, rfl⟩, lval_singleton n⟩
  · obtain ⟨h3, d, ls, h4, h5, h6⟩ := h2
    exact ⟨ls, .inr ⟨d, h4, h5, by rw [h6]; exact h1⟩, h6⟩

theorem View.limbs {m : MemoryState} {a : Nat} {ls : List Nat} (h : View m a ls) : Limbs ls := by
  rcases h with ⟨n, h1, -, rfl⟩ | ⟨d, -, h, -⟩
  · exact limbs_cons.mpr ⟨by omega, Limbs.nil⟩
  · exact h.1

theorem View.length_pos {m : MemoryState} {a : Nat} {ls : List Nat} (h : View m a ls) :
    0 < ls.length := by
  rcases h with ⟨n, -, -, rfl⟩ | ⟨d, -, -, h⟩
  · simp
  · cases ls with
    | nil => simp at h
    | cons x xs => simp

/-- The size of the array, with `2^16` bytes to spare. -/
theorem View.size {m : MemoryState} {a : Nat} {ls : List Nat} (h : View m a ls) :
    8 * ls.length + 65536 < 2 ^ 64 := by
  rcases h with ⟨n, -, -, rfl⟩ | ⟨d, h, -, -⟩
  · simp
  · have := h.limbs.1.lt; have := h.low; omega

theorem View.mono {m m' : MemoryState} (he : Extends m m') {a : Nat} {ls : List Nat}
    (h : View m a ls) : View m' a ls :=
  h.imp id fun ⟨d, h1, h2⟩ => ⟨d, h1.mono he, h2⟩

theorem LimbObj.even {m : MemoryState} {a d : Nat} {ls : List Nat} (h : LimbObj m a d ls) :
    a % 2 = 0 := h.header.2.2.2

theorem LimbObj.ne_zero {m : MemoryState} (hinv : HeapInv m) {a d : Nat} {ls : List Nat}
    (h : LimbObj m a d ls) : a ≠ 0 :=
  live_ne_zero hinv (LiveHolds.of_heapHolds h.holds) (by decide)

/-- The load of the limb count. -/
theorem LimbObj.load_size {sg : IntegerType.Signedness}
    (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) {m : MemoryState} {a d : Nat} {ls : List Nat}
    (h : LimbObj m a d ls) :
    m.llvmLoad (ptrAt (a + sizeOff)) (T (.i 64)) = .ok (argWord ls.length) :=
  llvmLoad_i64_of_wordAt h.size (by simp [sizeOff]) hT

/-- The load of the address of the limbs. -/
theorem LimbObj.load_digits {pa : LLVM.PointerType} (hP : (T .ptr).val = .llvmPointerType pa)
    {m : MemoryState} {a d : Nat} {ls : List Nat} (h : LimbObj m a d ls) :
    m.llvmLoad (ptrAt (a + digitsOff)) (T .ptr) = .ok (argPtr d) :=
  llvmLoad_ptr_of_wordAt h.digits (by simp [digitsOff]) hP

/-! ## `pg_nat_len` -/

/-- The test of the lowest bit of the address `x`. -/
def isObjOps (x w o b z e : String) : List MOp :=
  [.cast w "ptrtoint" .ptr (.i 64) x, .const o (.i 64) 1, .binop b "and" (.i 64) w o,
    .const z (.i 64) 0, .icmp e 0 (.i 64) b z]

def lenEntry : MBlock :=
  { label := "entry", args := [("x", .ptr)],
    ops := (isObjOps "x" "w" "o" "b" "z" "e").toArray, term := .condBr "e" "obj" [] "box" [] }
def lenObj : MBlock :=
  { label := "obj", args := [], ops := #[.gep "a" "x" sizeOff, .load "n" (.i 64) "a"],
    term := .ret ("n", .i 64) }
def lenBox : MBlock :=
  { label := "box", args := [], ops := #[.const "k" (.i 64) 1], term := .ret ("k", .i 64) }

/-- `pg_nat_len(x)`: the number of limbs of a number, 1 for a box. -/
def lenFn : MFunc :=
  { name := "pg_nat_len", params := [.ptr], ret := .i 64, blocks := [lenEntry, lenObj, lenBox] }

def LenSpec (f : Ext) : Prop :=
  ∀ (m : MemoryState) (a : Nat) (ls : List Nat), HeapInv m → NLA m → a < 2 ^ 64 → View m a ls →
    OkOrFail (f #[argPtr a] m) fun r => r = (m, #[argWord ls.length])

theorem even_test (a : Nat) : LLVM.Int.icmp (.val (BitVec.ofNat 64 (a % 2)))
    (.val (BitVec.ofNat 64 0)) .eq = .val (if a % 2 = 0 then 1#1 else 0#1) :=
  word_eq (by omega) (by decide)

theorem lenFn_spec {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (F : Nat) : LenSpec (runFuncCFG T call F lenFn) := by
  intro m a ls hinv hnla ha hv
  refine Safe.func (b := lenEntry) (rest := [lenObj, lenBox]) rfl rfl ?_ F
  have hb1 : blockOf lenFn.blocks "obj" = some lenObj := rfl
  have hb2 : blockOf lenFn.blocks "box" = some lenBox := rfl
  refine Safe.step ?_
  simp only [lenEntry, isObjOps]
  run_ops [even_test]
  refine .ok ⟨a % 2 = 0, inferInstance, ?_, fun h0 => ?_, fun h0 => ?_⟩
  · run_ops [argBit]
  · rcases hv with ⟨n, -, rfl, -⟩ | ⟨d, ho, -⟩
    · simp only [boxWord] at h0; omega
    simp only [Enters, hb1]
    run_ops []
    refine Safe.step ?_
    simp only [lenObj]
    have hl := (ho.mono (extends_depth m (m.depth + 1))).load_size hT
    run_ops [gep_ptr a sizeOff ha, hl]
    refine .ok ⟨argWord ls.length, ?_, ?_⟩
    · run_ops []
    · exact return_self hnla _
  · rcases hv with ⟨n, -, -, rfl⟩ | ⟨d, ho, -⟩
    · simp only [Enters, hb2]
      run_ops []
      refine Safe.step ?_
      simp only [lenBox]
      run_ops []
      refine .ok ⟨argWord 1, ?_, ?_⟩
      · run_ops []
      · exact return_self hnla _
    · exact absurd ho.even h0

/-! ## `pg_nat_limbs` -/

def limbsEntry : MBlock :=
  { label := "entry", args := [("x", .ptr), ("buf", .ptr)],
    ops := (isObjOps "x" "w" "o" "b" "z" "e").toArray, term := .condBr "e" "obj" [] "box" [] }
def limbsObj : MBlock :=
  { label := "obj", args := [], ops := #[.gep "a" "x" digitsOff, .load "d" .ptr "a"],
    term := .ret ("d", .ptr) }
def limbsBox : MBlock :=
  { label := "box", args := [],
    ops := #[.const "s" (.i 64) 1, .binop "v" "lshr" (.i 64) "w" "s", .store "v" (.i 64) "buf"],
    term := .ret ("buf", .ptr) }

/-- `pg_nat_limbs(x, buf)`: the address of the limbs of a number; the limb of a box is stored in
    `buf`. -/
def limbsFn : MFunc :=
  { name := "pg_nat_limbs", params := [.ptr, .ptr], ret := .ptr,
    blocks := [limbsEntry, limbsObj, limbsBox] }

def LimbsSpec (f : Ext) : Prop :=
  ∀ (m : MemoryState) (a buf : Nat) (ls : List Nat), HeapInv m → NLA m → a < 2 ^ 64 →
    View m a ls → LiveHolds m buf 8 →
    OkOrFail (f #[argPtr a, argPtr buf] m) fun r =>
      (r.1 = m ∧ ∃ d, r.2 = #[argPtr d] ∧ LimbObj m a d ls) ∨
      (r.2 = #[argPtr buf] ∧ Writes m r.1 buf 8 ∧ WordsAt r.1 buf ls ∧
        ∃ n, n < 2 ^ 63 ∧ a = boxWord n ∧ ls = [n])

theorem limbsFn_spec {pa : LLVM.PointerType} (hP : (T .ptr).val = .llvmPointerType pa) (F : Nat) :
    LimbsSpec (runFuncCFG T call F limbsFn) := by
  intro m a buf ls hinv hnla ha hv hbuf
  refine Safe.func (b := limbsEntry) (rest := [limbsObj, limbsBox]) rfl rfl ?_ F
  have hb1 : blockOf limbsFn.blocks "obj" = some limbsObj := rfl
  have hb2 : blockOf limbsFn.blocks "box" = some limbsBox := rfl
  refine Safe.step ?_
  simp only [limbsEntry, isObjOps]
  run_ops [even_test]
  refine .ok ⟨a % 2 = 0, inferInstance, ?_, fun h0 => ?_, fun h0 => ?_⟩
  · run_ops [argBit]
  · rcases hv with ⟨n, -, rfl, -⟩ | ⟨d, ho, -⟩
    · simp only [boxWord] at h0; omega
    simp only [Enters, hb1]
    run_ops []
    refine Safe.step ?_
    simp only [limbsObj]
    have hl := (ho.mono (extends_depth m (m.depth + 1))).load_digits hP
    run_ops [gep_ptr a digitsOff ha, hl]
    refine .ok ⟨argPtr d, ?_, .inl ⟨popFrame_depth_nla hnla, d, rfl, ho⟩⟩
    run_ops []
  · rcases hv with ⟨n, hn, rfl, rfl⟩ | ⟨d, ho, -⟩
    · simp only [Enters, hb2]
      run_ops []
      refine Safe.step ?_
      simp only [limbsBox]
      have hinv' : HeapInv (enter m) := heapInv_depth hinv _
      have hbuf' : LiveHolds (enter m) buf (8 * 1) := hbuf
      obtain ⟨m1, hst, hf⟩ := (Filled.start hbuf').snoc hinv' (by simp) (w := n) (by omega)
      simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.nil_append, argWord] at hst hf
      have hh : boxWord n / 2 = n := by simp only [boxWord]; omega
      run_ops [word_half ha, hh, hst]
      have hw : Writes (enter m) m1 buf 8 := hf.writes
      refine .ok ⟨argPtr buf, ?_, .inr ⟨rfl, writes_return hnla hw, hf.words.popFrame hnla hw,
        n, hn, rfl, rfl⟩⟩
      run_ops []
    · exact absurd ho.even h0

/-! ## Normalisation -/

theorem norm_snoc_zero {xs : List Nat} (h : Limbs xs) : norm (xs ++ [0]) = norm xs := by
  refine (norm_norm (limbs_append.mpr ⟨h, limbs_cons.mpr ⟨by decide, Limbs.nil⟩⟩)).inj
    (norm_norm h) ?_
  rw [lval_norm, lval_norm, lval_append]; simp

theorem norm_snoc {xs : List Nat} {v : Nat} (h : Limbs (xs ++ [v])) (hv : v ≠ 0) :
    Norm (xs ++ [v]) := ⟨h, by simpa using hv⟩

theorem LimbsAt.take {m : MemoryState} {a : Nat} {ls : List Nat} (h : LimbsAt m a ls) (k : Nat) :
    LimbsAt m a (ls.take k) :=
  ⟨h.1.sub (Nat.le_refl _) (by rw [List.length_take]; omega), h.2.1.take k,
    (h.words.take k).2.2⟩

/-- **The header of a number object**: four stores into 32 new bytes at `P`. -/
theorem header_rule {m₀ m : MemoryState} {P d : Nat} {ls : List Nat} (hinv : HeapInv m₀)
    (hr : RtAlloc m₀ m) (hh : HeapHolds m P mpzBytes) (hf : FreshIn m₀ P mpzBytes)
    (h8 : P % 8 = 0) (h64 : 65536 ≤ P) (hl : LimbsAt m d ls) (hlow : 65536 ≤ d)
    (hsep : P + 32 ≤ d ∨ d + 8 * ls.length ≤ P) :
    ∃ m1 m2 m3 m4, m.llvmStore (ptrAt P) (argWord (headerWord 250 0)) = .ok m1 ∧
      m1.llvmStore (ptrAt (P + signOff)) (argWord 0) = .ok m2 ∧
      m2.llvmStore (ptrAt (P + sizeOff)) (argWord ls.length) = .ok m3 ∧
      m3.llvmStore (ptrAt (P + digitsOff)) (argPtr d) = .ok m4 ∧
      RtAlloc m₀ m4 ∧ Writes m m4 P 32 ∧ LimbObj m4 P d ls := by
  simp only [mpzBytes, signOff, sizeOff, digitsOff] at *
  have hd := hl.1.lt
  obtain ⟨m1, s1, w1, d1⟩ := store_word (hh.sub (Nat.le_refl _) (by omega)) (by omega)
    (headerWord_lt' (tag := 250) (other := 0) (by decide) (by decide))
  have h1 := w1.heapHolds hh
  obtain ⟨m2, s2, w2, d2⟩ := store_word (a := P + 8) (w := 0) (h1.sub (by omega) (by omega))
    (by omega) (by decide)
  have h2 := w2.heapHolds h1
  obtain ⟨m3, s3, w3, d3⟩ := store_word (a := P + 16) (w := ls.length)
    (h2.sub (by omega) (by omega)) (by omega) (by omega)
  have h3 := w3.heapHolds h2
  obtain ⟨m4, s4, w4, d4⟩ := store_ptr (a := P + 24) (h3.sub (by omega) (by omega)) (by omega)
    (ptrAt d)
  rw [ptrAt_address (by omega)] at d4
  have hw : Writes m m4 P 32 :=
    (((w1.widen (by omega) (by omega)).trans (w2.widen (by omega) (by omega))).trans
      (w3.widen (by omega) (by omega))).trans (w4.widen (by omega) (by omega))
  refine ⟨m1, m2, m3, m4, s1, s2, s3, s4, hr.writes hw hf hinv, hw, ?_⟩
  have k1 : WordAt m4 P (headerWord 250 0) :=
    w4.scalarAt (w3.scalarAt (w2.scalarAt d1 (by omega)) (by omega)) (by omega)
  have k2 : WordAt m4 (P + 8) 0 := w4.scalarAt (w3.scalarAt d2 (by omega)) (by omega)
  have k3 : WordAt m4 (P + 16) ls.length := w4.scalarAt d3 (by omega)
  refine ⟨⟨by decide, by decide, k1, by omega⟩, w4.heapHolds h3, ?_, k3, d4,
    hw.limbsAt hl (by omega), hlow⟩
  refine ⟨by decide, k2.2.1.sub (Nat.le_refl _) (by simp [signOff]), fun i hi => ?_⟩
  have := k2.2.2 i (by simp at hi ⊢; omega)
  rw [leBytes_getElem] at this ⊢
  exact this

def natEntry : MBlock :=
  { label := "entry", args := [("d", .ptr), ("n", .i 64)], ops := #[],
    term := .br "head" [("n", .i 64)] }
def natHead : MBlock :=
  { label := "head", args := [("k", .i 64)],
    ops := #[.const "z0" (.i 64) 0, .icmp "e0" 0 (.i 64) "k" "z0"],
    term := .condBr "e0" "zero" [] "test" [] }
def natTest : MBlock :=
  { label := "test", args := [],
    ops := #[.const "o1" (.i 64) 1, .binop "j" "sub" (.i 64) "k" "o1", .const "c8" (.i 64) 8,
      .binop "o" "mul" (.i 64) "c8" "j", .gepDyn "q" "d" "o", .load "v" (.i 64) "q",
      .const "z1" (.i 64) 0, .icmp "e1" 0 (.i 64) "v" "z1"],
    term := .condBr "e1" "next" [] "top" [] }
def natTop : MBlock :=
  { label := "top", args := [],
    ops := #[.const "z2" (.i 64) 0, .icmp "e2" 0 (.i 64) "j" "z2"],
    term := .condBr "e2" "small" [] "obj" [] }
def natSmall : MBlock :=
  { label := "small", args := [],
    ops := #[.const "l" (.i 64) ((2 ^ 63 : Nat) : Int), .icmp "e3" 6 (.i 64) "v" "l"],
    term := .condBr "e3" "box" [] "obj" [] }
def natBox : MBlock :=
  { label := "box", args := [],
    ops := #[.binop "v2" "add" (.i 64) "v" "v", .const "o2" (.i 64) 1,
      .binop "w" "add" (.i 64) "v2" "o2", .cast "pb" "inttoptr" (.i 64) .ptr "w"],
    term := .ret ("pb", .ptr) }
def natZero : MBlock :=
  { label := "zero", args := [],
    ops := #[.const "o3" (.i 64) 1, .cast "pz" "inttoptr" (.i 64) .ptr "o3"],
    term := .ret ("pz", .ptr) }
def natObjB : MBlock :=
  { label := "obj", args := [],
    ops := #[.const "s" (.i 64) mpzBytes, .call "p" .ptr "pg_alloc" [("s", .i 64)],
      .const "h" (.i 64) (headerWord 250 0), .store "h" (.i 64) "p", .const "z3" (.i 64) 0,
      .gep "a1" "p" signOff, .store "z3" (.i 64) "a1", .gep "a2" "p" sizeOff,
      .store "k" (.i 64) "a2", .gep "a3" "p" digitsOff, .store "d" .ptr "a3"],
    term := .ret ("p", .ptr) }

/-- `pg_limbs_nat(d, n)`: the number with the limbs `d[0..n]`, in normal form. -/
def natFn : MFunc :=
  { name := "pg_limbs_nat", params := [.ptr, .i 64], ret := .ptr,
    blocks := [natEntry, natHead, natTest, hopBlock "next" "head" [("j", .i 64)], natTop, natSmall,
      natBox, natZero, natObjB] }

def NatSpec (f : Ext) : Prop :=
  ∀ (m : MemoryState) (d : Nat) (ls : List Nat), HeapInv m → NLA m → LimbsAt m d ls → 65536 ≤ d →
    OkOrFail (f #[argPtr d, argWord ls.length] m) fun r =>
      RtAlloc m r.1 ∧ ∃ p, p < 2 ^ 64 ∧ r.2 = #[argPtr p] ∧ NatObj limbRep r.1 p (lval ls)

theorem rtAlloc_self {m : MemoryState} (hinv : HeapInv m) (hn : NLA m) :
    RtAlloc m ((enter m).popFrame m.depth) := by
  rw [popFrame_depth_nla hn]; exact RtAlloc.refl hinv

theorem boxWord_lt {n : Nat} (h : n < 2 ^ 63) : boxWord n < 2 ^ 64 := by
  simp only [boxWord]; omega

/-- **Normalisation, for every number of limbs.** -/
theorem natFn_spec {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (F : Nat) :
    NatSpec (runFuncCFG T call F natFn) := by
  intro m d ls hinv hnla hl hlow
  have hdl := hl.1.lt
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hl' : LimbsAt (enter m) d ls := hl
  refine Safe.func (b := natEntry)
    (rest := [natHead, natTest, hopBlock "next" "head" [("j", .i 64)], natTop, natSmall, natBox,
      natZero, natObjB]) rfl rfl
    (P := fun r => RtAlloc m r.1 ∧ ∃ p, p < 2 ^ 64 ∧ r.2 = #[argPtr p] ∧
      NatObj limbRep r.1 p (lval ls)) ?_ F
  have b1 : blockOf natFn.blocks "head" = some natHead := rfl
  have b2 : blockOf natFn.blocks "test" = some natTest := rfl
  have b3 : blockOf natFn.blocks "top" = some natTop := rfl
  have b4 : blockOf natFn.blocks "small" = some natSmall := rfl
  have b5 : blockOf natFn.blocks "box" = some natBox := rfl
  have b6 : blockOf natFn.blocks "zero" = some natZero := rfl
  have b7 : blockOf natFn.blocks "obj" = some natObjB := rfl
  -- a box as the result
  have hbox : ∀ v, v < 2 ^ 63 → lval ls = v → RtAlloc m ((enter m).popFrame m.depth) ∧
      ∃ p, p < 2 ^ 64 ∧ #[argPtr (boxWord v)] = #[argPtr p] ∧
        NatObj limbRep ((enter m).popFrame m.depth) p (lval ls) := fun v hv he =>
    ⟨rtAlloc_self hinv hnla, _, boxWord_lt hv, rfl, .inl ⟨by omega, by rw [he]⟩⟩
  -- an object as the result
  have hobj : ∀ (regs : Regs) (k : Nat), regs "d" = some (argPtr d) → regs "k" = some (argWord k) →
      k ≤ ls.length → Norm (ls.take k) → lval (ls.take k) = lval ls → 2 ^ 63 ≤ lval ls →
      Enters T call natFn.blocks (fun r => RtAlloc m (r.2.popFrame m.depth) ∧
        ∃ p, p < 2 ^ 64 ∧ #[r.1] = #[argPtr p] ∧ NatObj limbRep (r.2.popFrame m.depth) p (lval ls))
        regs (enter m) "obj" [] := by
    intro regs k r1 r2 hk hN hv h63
    simp only [Enters, b7, natObjB]
    run_ops []
    refine Safe.step ?_
    run_ops []
    refine okOrFail_call [argWord mpzBytes] (by run_ops []) (by
      rw [hal]; exact alloc_rule (RtAlloc.refl hinv') hnla.depth_succ (by decide)) ?_
    rintro m1 rs ⟨hr1, hn1, hr2, P, rfl, hP8, hP64, hPlt, hh, hf1, hf2⟩
    refine ⟨_, rfl, ?_⟩
    have hlk := hl'.take k
    have hlen : (ls.take k).length = k := by rw [List.length_take, Nat.min_eq_left hk]
    have hsep : P + 32 ≤ d ∨ d + 8 * (ls.take k).length ≤ P := by
      obtain ⟨o, ho, hlo, -, g1, g2, -⟩ := hlk.1
      have := hf1 o ho hlo; simp only [mpzBytes] at this; omega
    obtain ⟨m2, m3, m4, m5, s1, s2, s3, s4, hr5, -, ho⟩ := header_rule hinv' hr1 hh hf2 hP8 hP64
      (hlk.mono hr2.ext) hlow hsep
    rw [hlen] at s3
    simp only [argWord, argPtr] at s1 s2 s3 s4
    simp only [mpzBytes] at hPlt
    have hP' : P < 2 ^ 64 := by omega
    run_ops [r1, r2, s1, s2, s3, s4, gep_ptr P signOff hP', gep_ptr P sizeOff hP',
      gep_ptr P digitsOff hP']
    refine .ok ⟨argPtr P, by run_ops [], rtAlloc_return hnla hr5, P, hP', rfl, .inr ⟨h63, ?_⟩⟩
    exact limbRep.mono (extends_popFrame _ _) ⟨h63, d, _, ho, hN, hv⟩
  have hloop := Safe.loop (T := T) (call := call) (bs := natFn.blocks)
    (Q := fun r => RtAlloc m (r.2.popFrame m.depth) ∧
        ∃ p, p < 2 ^ 64 ∧ #[r.1] = #[argPtr p] ∧ NatObj limbRep (r.2.popFrame m.depth) p (lval ls))
    (ops := natHead.ops.toList) (term := natHead.term)
    (I := fun k regs m' => m' = enter m ∧ regs "d" = some (argPtr d) ∧
      regs "k" = some (argWord k) ∧ k ≤ ls.length ∧ norm (ls.take k) = norm ls) ?_ ?_
  · refine Safe.step ?_
    simp only [natEntry]
    run_ops []
    refine .ok ?_
    simp only [Exits, Enters, b1, natHead]
    run_ops [Option.map_some]
    refine hloop ls.length _ _ ⟨rfl, ?_, ?_, Nat.le_refl _, by rw [List.take_length]⟩
    · run_ops []
    · run_ops []
  · -- no limb is left
    rintro regs m' ⟨rfl, r1, r2, -, hN⟩
    have h0 : lval ls = 0 := by
      rw [List.take_zero] at hN; rw [← lval_norm ls, ← hN]; rfl
    refine Safe.step ?_
    simp only [natHead]
    run_ops [r2, word_eq (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨True, inferInstance, by run_ops [argBit], fun _ => ?_, fun h => absurd trivial h⟩
    simp only [Enters, b6, natZero]
    run_ops []
    refine Safe.step ?_
    run_ops []
    exact .ok ⟨argPtr (boxWord 0), by run_ops [boxWord], hbox 0 (by decide) h0⟩
  · -- the limb `k`
    rintro k ih regs m' ⟨rfl, r1, r2, hk, hN⟩
    have hkl : k < ls.length := by omega
    have hv := hl.2.1 _ (List.getElem_mem hkl)
    have htk : ls.take (k + 1) = ls.take k ++ [ls[k]] := List.take_succ_eq_append_getElem hkl
    refine Safe.step ?_
    simp only [natHead]
    run_ops [r2, word_eq (show k + 1 < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨k + 1 = 0, inferInstance, by run_ops [argBit], fun h => absurd h (by omega),
      fun _ => ?_⟩
    simp only [Enters, b2, natTest]
    run_ops []
    refine Safe.step ?_
    have hld := load_limb hT hinv' hl'.words hkl
    simp only [argWord] at hld
    run_ops [r1, r2, word_sub (show 1 ≤ k + 1 by omega), Nat.add_sub_cancel, hld,
      word_eq hv (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨ls[k] = 0, inferInstance, by run_ops [argBit], fun h => ?_, fun h => ?_⟩
    · refine Enters.hop (t := "head") (args := [("j", .i 64)]) rfl ?_
      simp only [Enters, b1, natHead]
      run_ops [Option.map_some]
      refine ih _ _ ⟨rfl, by run_ops [r1], by run_ops [], by omega, ?_⟩
      rw [← hN, htk, h, norm_snoc_zero (hl.2.1.take k)]
    · have hNk : Norm (ls.take (k + 1)) := by
        rw [htk]; exact norm_snoc (by rw [← htk]; exact hl.2.1.take _) h
      have hval : lval (ls.take (k + 1)) = lval ls := by
        rw [← lval_norm ls, ← hN, lval_norm]
      have hib := isBox_iff hNk
      rw [hval] at hib
      simp only [Enters, b3, natTop]
      run_ops []
      refine Safe.step ?_
      run_ops [word_eq (show k < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
      refine .ok ⟨k = 0, inferInstance, by run_ops [argBit], fun h => ?_, fun h => ?_⟩
      · subst h
        rw [htk, List.take_zero, List.nil_append] at hib hval
        rw [lval_singleton] at hval
        simp only [Enters, b4, natSmall]
        run_ops []
        refine Safe.step ?_
        run_ops [word_ult hv (show 2 ^ 63 < 2 ^ 64 by decide)]
        refine .ok ⟨ls[0] < 2 ^ 63, inferInstance, by run_ops [argBit], fun h => ?_, fun h => ?_⟩
        · simp only [Enters, b5, natBox]
          run_ops []
          refine Safe.step ?_
          run_ops []
          refine .ok ⟨argPtr (boxWord ls[0]), ?_, hbox _ h hval.symm⟩
          run_ops [boxWord, Nat.two_mul]
        · refine hobj _ 1 ?_ ?_ (by omega) hNk ?_ (by omega)
          · run_ops [r1]
          · run_ops [r2]
          · rw [htk]; simp only [List.take_zero, List.nil_append, lval_singleton]; exact hval
      · refine hobj _ (k + 1) ?_ ?_ hk hNk hval ?_
        · run_ops [r1]
        · run_ops [r2]
        · rcases Nat.lt_or_ge (lval ls) (2 ^ 63) with h' | h'
          · have := hib.mpr h'
            rw [htk] at this
            cases k with
            | zero => exact absurd rfl h
            | succ k =>
              have hlen : (ls.take (k + 1) ++ [ls[k + 1]]).length = k + 2 := by
                rw [← htk, List.length_take]; omega
              match hq : ls.take (k + 1) ++ [ls[k + 1]], this, hlen with
              | [], _, h1 => simp at h1
              | [_], _, h1 => simp at h1
              | _ :: _ :: _, h2, _ => simp [isBox] at h2
          · exact h'

end PureVeir.Proof.Mpn
