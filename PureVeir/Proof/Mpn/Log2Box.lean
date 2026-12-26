module

public import PureVeir.Proof.Mpn.Runtime
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# `lean_nat_log2` returns a box

`log2Fn_spec` (`Log2.lean`) says that the result is the right number. The counted knot needs more: the call changes no
memory and the result is a box (`NatBox1N`). The code reads the numbers only through `pg_nat_len`, `pg_nat_low` and the
load of the digits, so the proof is over a view `V` of the numbers (`LogView`): once for the numbers without counts here,
and once for those with counts (`RcNumRt/Log2.lean`).
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- A function of one number whose result is a box, and which changes no memory. -/
def NatBox1N (N : NatRep) (f : Ext) (op : Nat → Nat) : Prop :=
  ∀ (m : MemoryState) (p : Pointer) (a : Nat), HeapInv m → NLA m → NatObj N m p.address.toNat a →
    OkOrFail (f #[.addr (.val p)] m) fun r => r.1 = m ∧ op a < 2 ^ 63 ∧ r.2 = #[argPtr (boxWord (op a))]

theorem NatBox1N.all {N : NatRep} {f : Ext} {op : Nat → Nat} (h : NatBox1N N f op) : NatFnAll1N N f op :=
  fun m p a hinv hn ha => (h m p a hinv hn ha).mono fun r ⟨h1, h2, h3⟩ =>
    ⟨by rw [h1]; exact RtAlloc.refl hinv, _, h3, .inl ⟨h2, ptrAt_address (boxWord_lt h2)⟩⟩

theorem NatBox1N.wrap {W : Wrapper} (hW : W.Ok) {fn : MFunc} {N : NatRep} {f : Ext} {op : Nat → Nat}
    (h : NatBox1N N f op) : NatBox1N N (W fn f) op :=
  fun m p a h1 h2 h3 => hW.ok _ _ _ _ _ (h m p a h1 h2 h3)

/-- What `lean_nat_log2` needs of the numbers as arrays of limbs, and of its callees. -/
structure LogView (T : MTy → TypeAttr) (call : CallOracle) (V : MemoryState → Nat → List Nat → Prop) : Prop where
  alloc : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m
  len : ∀ (m : MemoryState) (a : Nat) (ls : List Nat), HeapInv m → NLA m → a < 2 ^ 64 → V m a ls →
    OkOrFail (call (sym "pg_nat_len") #[argPtr a] m) fun r => r = (m, #[argWord ls.length])
  low : ∀ (m : MemoryState) (a : Nat) (ls : List Nat), HeapInv m → NLA m → a < 2 ^ 64 → V m a ls →
    OkOrFail (call (sym "pg_nat_low") #[argPtr a] m) fun r => r = (m, #[argWord (ls.headD 0)])
  clz : ClzSpec (call (sym "pg_limb_clz"))
  mono : ∀ {m m' : MemoryState} {a : Nat} {ls : List Nat}, Extends m m' → V m a ls → V m' a ls
  limbs : ∀ {m : MemoryState} {a : Nat} {ls : List Nat}, V m a ls → Limbs ls ∧ 0 < ls.length ∧
    8 * ls.length < 2 ^ 64
  many : ∀ {m : MemoryState} {a : Nat} {ls : List Nat}, V m a ls → ls.length ≠ 1 → Norm ls ∧
    ∃ d, m.llvmLoad (ptrAt (a + digitsOff)) (T .ptr) = .ok (argPtr d) ∧ WordsAt m d ls

/-- The block `top`: `v` is the top limb. -/
theorem lgTop_box (hZ : ClzSpec (call (sym "pg_limb_clz"))) {m : MemoryState}
    (hnla : NLA m) {ls : List Nat} (hls : Limbs ls) (hl : 0 < ls.length) (hs : ls.length < 2 ^ 57)
    (hv : 0 < ls[ls.length - 1]) {regs : Regs} {v : String}
    (r1 : regs v = some (argWord ls[ls.length - 1])) (r2 : regs "n" = some (argWord ls.length))
    (r3 : regs "o1" = some (argWord 1)) :
    Enters T call log2Fn.blocks
      (fun r => (r.2.popFrame m.depth, #[r.1]) = (m, #[argPtr (boxWord (lval ls).log2)]) ∧ (lval ls).log2 < 2 ^ 63)
      regs (enter m) "top" [(v, .i 64)] := by
  have b1 : blockOf log2Fn.blocks "top" = some lgTop := rfl
  have h64 := hls _ (List.getElem_mem (show ls.length - 1 < ls.length by omega))
  have hlg := log2_limbs hls hl hv
  simp only [Enters, b1, lgTop]
  run_ops [r1, bindInto, Option.map_some]
  refine Safe.step ?_
  refine okOrFail_call [argWord ls[ls.length - 1]] (by run_ops [])
    (hZ (enter m) _ hnla.depth_succ hv h64) ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  run_ops [r2, r3, word_sub (show 1 ≤ 64 * ls.length by omega),
    word_sub (show 63 - ls[ls.length - 1].log2 ≤ 64 * ls.length - 1 by omega)]
  rw [← hlg]
  have hb : (lval ls).log2 < 2 ^ 63 := by omega
  exact .ok ⟨argPtr (boxWord (lval ls).log2), by run_ops [boxWord, Nat.two_mul], return_self hnla _, hb⟩

/-- **`lean_nat_log2` returns a box and changes no memory**, every fuel. -/
theorem log2Fn_view {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    {V : MemoryState → Nat → List Nat → Prop} (hV : LogView T call V) (F : Nat)
    {m : MemoryState} {x : Nat} {as : List Nat} (hinv : HeapInv m) (hnla : NLA m) (hx : x < 2 ^ 64) (hva : V m x as) :
    OkOrFail (runFuncCFG T call F log2Fn #[argPtr x] m) fun r =>
      r = (m, #[argPtr (boxWord (lval as).log2)]) ∧ (lval as).log2 < 2 ^ 63 := by
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hva' := hV.mono (extends_depth m (m.depth + 1)) hva
  obtain ⟨hls, hap, has⟩ := hV.limbs hva
  refine Safe.func (b := lgEntry) (rest := log2Fn.blocks.tail) rfl rfl
    (P := fun r => r = (m, #[argPtr (boxWord (lval as).log2)]) ∧ (lval as).log2 < 2 ^ 63) ?_ F
  have b1 : blockOf log2Fn.blocks "one" = some lgOne := rfl
  have b2 : blockOf log2Fn.blocks "many" = some lgMany := rfl
  have b3 : blockOf log2Fn.blocks "long" = some lgLong := rfl
  have b4 : blockOf log2Fn.blocks "zero" = some natZero := rfl
  refine Safe.step ?_
  simp only [lgEntry]
  refine okOrFail_call [argPtr x] (by run_ops []) (hV.len _ x as hinv' hnla.depth_succ hx hva') ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  run_ops [word_eq (show as.length < 2 ^ 64 by omega) (show 1 < 2 ^ 64 by decide)]
  refine .ok ⟨as.length = 1, inferInstance, by run_ops [argBit], fun h1 => ?_, fun h1 => ?_⟩
  · -- a box, or one limb
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h1
    have hv := (limbs_cons.mp hls).1
    simp only [Enters, b1, lgOne]
    run_ops [bindInto]
    refine Safe.step ?_
    refine okOrFail_call [argPtr x] (by run_ops []) (hV.low _ x [v] hinv' hnla.depth_succ hx hva') ?_
    intro m' rs h; cases h
    refine ⟨_, rfl, ?_⟩
    run_ops [List.headD_cons, word_eq hv (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨v = 0, inferInstance, by run_ops [argBit], fun h0 => ?_, fun h0 => ?_⟩
    · subst h0
      simp only [Enters, b4, natZero]
      run_ops [bindInto]
      refine Safe.step ?_
      run_ops []
      exact .ok ⟨argPtr 1, by run_ops [], return_self hnla _, by decide⟩
    · refine Enters.hop (t := "top") (args := [("v1", .i 64)]) rfl ?_
      exact lgTop_box hV.clz hnla (ls := [v]) hls (by simp) (by simp)
        (Nat.pos_of_ne_zero h0) (by run_ops [List.length_singleton]; rfl) (by run_ops []) (by run_ops [])
  · -- two limbs or more: an object
    simp only [Enters, b2, lgMany]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [word_ult (show as.length < 2 ^ 64 by omega) (show 2 ^ 57 < 2 ^ 64 by decide)]
    refine .ok ⟨as.length < 2 ^ 57, inferInstance, by run_ops [argBit], fun h2 => ?_,
      fun _ => oom_enters hV.alloc rfl hinv' hnla.depth_succ⟩
    obtain ⟨hN, d, l1, hw⟩ := hV.many hva' h1
    have hv := (knuth_divisor hN hap).1
    have l2 := load_limb hT hinv' hw (k := as.length - 1) (by omega)
    simp only [argPtr] at l1
    simp only [argWord] at l2
    simp only [Enters, b3, lgLong]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [gep_ptr x digitsOff hx, l1, word_sub (show 1 ≤ as.length by omega), l2]
    refine .ok ?_
    simp only [Exits]
    exact lgTop_box hV.clz hnla hls hap h2 hv (by run_ops []) (by run_ops []) (by run_ops [])

/-- The numbers of `limbRep`. -/
theorem logView_limb {pa : LLVM.PointerType} (hP : (T .ptr).val = .llvmPointerType pa) (hC : MulCalls call)
    (hZ : ClzSpec (call (sym "pg_limb_clz"))) : LogView T call View where
  alloc := hC.limb.alloc
  len := hC.limb.len
  low := hC.low
  clz := hZ
  mono := fun he h => h.mono he
  limbs := fun h => ⟨h.limbs, h.length_pos, by have := h.size; omega⟩
  many := fun h h1 => by
    rcases h with ⟨n, -, -, rfl⟩ | ⟨d, ho, hN, -⟩
    · simp at h1
    · exact ⟨hN, d, ho.load_digits hP, ho.limbs.words⟩

/-- **`lean_nat_log2` on boxes and number objects without a count.** -/
theorem log2Fn_box {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    {pa : LLVM.PointerType} (hP : (T .ptr).val = .llvmPointerType pa) (hC : MulCalls call)
    (hZ : ClzSpec (call (sym "pg_limb_clz"))) (F : Nat) :
    NatBox1N limbRep (runFuncCFG T call F log2Fn) Nat.log2 := by
  intro m p a hinv hnla ha
  obtain ⟨as, va, rfl⟩ := ha.view
  have := log2Fn_view hT (logView_limb hP hC hZ) F hinv hnla (UInt64.toNat_lt p.address) va
  simp only [argPtr, ptrAt_self] at this
  exact this.mono fun r ⟨h1, h2⟩ => by subst h1; exact ⟨rfl, h2, rfl⟩

end PureVeir.Proof.Mpn
