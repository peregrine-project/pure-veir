module

public import PureVeir.Proof.Prim.NumStub
public import PureVeir.Proof.Prim.StubBody
public import PureVeir.Proof.RcNumRt.Contract
public import PureVeir.Proof.RcNumRt.Mul
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The stub of a primitive on arrays meets its contract

* `arrOk_view`, `unpack_take`, `lval_pack`: arrays of words as limbs.
* `unpack_pack`, `arrOk_pack`: words to a number and back. `natF_ok`: a result is an array again.
* `checkFn_spec`: `pg_arr_check` computes `arrOk`.
* `stubFn_spec`: **from `KernelSpec` to `FnCN`**, for every signature with `okB`.
-/

@[expose] public section

namespace PureVeir.Proof.Prim.Arr

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean
open PureVeir.Proof.Mpn hiding FreshIn
open PureVeir.Proof.Mpn.Cnt
open PureVeir.Proof.RcMain.Free (CntObj cntRep)

/-! ## Words and limbs -/

theorem shr_lval {ls : List Nat} (h : Limbs ls) {i : Nat} (hi : i ≤ ls.length) :
    lval ls >>> (64 * i) = lval (ls.drop i) := by
  have h1 := lval_take_drop i hi
  have h2 := lval_lt (h.take i)
  rw [List.length_take, Nat.min_eq_left hi] at h2
  rw [Nat.shiftRight_eq_div_pow, h1, Nat.add_mul_div_left _ _ (pow64_pos i), Nat.div_eq_of_lt h2, Nat.zero_add]

theorem limbW_lval {ls : List Nat} (h : Limbs ls) {i : Nat} (hi : i < ls.length) :
    limbW (lval ls) i = UInt64.ofNat ls[i] := by
  unfold limbW
  rw [shr_lval h (Nat.le_of_lt hi), List.drop_eq_getElem_cons hi, lval_cons]
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_ofNat']
  omega

theorem unpack_take {ls : List Nat} (h : Limbs ls) {n : Nat} (hl : n ≤ ls.length) :
    nats (unpackW n (lval ls)).toList = ls.take n := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hl]
  · intro i h1 h2
    have hi : i < ls.length := by simp at h2; omega
    simp only [nats, unpackW, List.getElem_map, Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_take]
    rw [limbW_lval h hi, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (h _ (List.getElem_mem hi))]

theorem lval_pack : ∀ ws : List UInt64, lval (nats ws ++ [1]) = packW ws
  | [] => by simp [nats, packW]
  | w :: ws => by
    have := lval_pack ws
    simp only [nats, List.map_cons, List.cons_append, lval_cons, packW] at this ⊢
    rw [this]

/-- The number has `n + 1` limbs. -/
theorem length_iff {ls : List Nat} (h : Norm ls) {n : Nat} :
    ls.length = n + 1 ↔ 2 ^ (64 * n) ≤ lval ls ∧ lval ls < 2 ^ (64 * (n + 1)) := by
  have h1 := lval_lt h.1
  constructor
  · intro hl
    have h2 := lval_ge h (by rintro rfl; simp at hl)
    rw [hl] at h1 h2
    exact ⟨h2, h1⟩
  · rintro ⟨h3, h4⟩
    have hne : ls ≠ [] := by
      rintro rfl
      have := pow64_pos n
      simp only [lval_nil] at h3; omega
    have h2 := lval_ge h hne
    have h5 : 64 * n < 64 * ls.length := (Nat.pow_lt_pow_iff_right (by decide)).mp (Nat.lt_of_le_of_lt h3 h1)
    have h6 : 64 * (ls.length - 1) < 64 * (n + 1) :=
      (Nat.pow_lt_pow_iff_right (by decide)).mp (Nat.lt_of_le_of_lt h2 h4)
    omega

theorem and_zero_iff {x : Nat} (hx : x < 2 ^ 64) (w : UInt64) :
    x &&& w.toNat = 0 ↔ UInt64.ofNat x &&& w = 0 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hx]
  rfl

/-- The limbs of an array: the words and the top limb 1. -/
theorem pack_limbs (ws : List UInt64) : Limbs (nats ws ++ [1]) :=
  limbs_append.mpr ⟨nats_limbs _, limbs_cons.mpr ⟨by decide, Limbs.nil⟩⟩

/-- **The words are recovered from the number.** -/
theorem unpack_pack (ws : List UInt64) : (unpackW ws.length (packW ws)).toList = ws := by
  have h := unpack_take (pack_limbs ws) (n := ws.length) (by simp)
  rw [lval_pack] at h
  have h' : nats (unpackW ws.length (packW ws)).toList = nats ws := by rw [h]; simp [nats]
  exact List.map_inj_right (fun _ _ => UInt64.toNat_inj.mp) |>.mp h'

/-- **The number of an array with allowed words is accepted.** -/
theorem arrOk_pack {ws : List UInt64} {mask : UInt64} (h : ∀ w ∈ ws, w &&& ~~~mask = 0) :
    arrOk ws.length mask (packW ws) = true := by
  simp only [arrOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  rw [← lval_pack]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [shr_lval (pack_limbs ws) (by simp), List.drop_left' (nats_length ws), lval_singleton]
  · rw [limbW_lval (pack_limbs ws) (by simp; omega), List.getElem_append_left (by simpa using hi)]
    simpa [nats] using h _ (List.getElem_mem hi)

/-- **The result of a primitive on good arguments is an array again**, with the words of `resMask`. So it can be an argument of
    the next call. -/
theorem natF_ok {A : ArrCall} (hA : A ∈ arrCalls) {xs : List Nat} (h : A.okArgs xs = true) :
    arrOk A.res A.resMask (A.natF xs) = true := by
  have h1 := arrOk_pack (arrCalls_res A hA (A.words xs))
  rw [Vector.length_toList] at h1
  rw [ArrCall.natF, ite_eq_left h]; exact h1

/-- **When a number is an array of `n` words with allowed bits**: it is an object with `n + 1` limbs, the top one is 1. -/
theorem arrOk_view {m : MemoryState} {a n : Nat} {ls : List Nat} {mask : UInt64} (hn : 0 < n) (hv : ViewC m a ls) :
    arrOk n mask (lval ls) = true ↔ (∃ d, CntObj m a d ls) ∧ ls.length = n + 1 ∧ (∀ h : n < ls.length, ls[n] = 1) ∧
      ∀ i (h : i < ls.length), i < n → ls[i] &&& (~~~mask).toNat = 0 := by
  have key : arrOk n mask (lval ls) = true ↔ lval ls >>> (64 * n) = 1 ∧
      ∀ i, i < n → limbW (lval ls) i &&& ~~~mask = 0 := by
    simp [arrOk, List.all_eq_true]
  rw [key]
  rcases hv with ⟨x, hx, rfl, rfl⟩ | ⟨d, ho, hN, -⟩
  · constructor
    · rintro ⟨h1, -⟩
      have : 2 ^ (64 * 1) ≤ 2 ^ (64 * n) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [lval_singleton, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)] at h1; omega
    · rintro ⟨-, h, -⟩; simp at h; omega
  · constructor
    · rintro ⟨h1, h⟩
      have hl : ls.length = n + 1 := (length_iff hN).mpr (by
        rw [Nat.shiftRight_eq_div_pow] at h1
        have h2 := Nat.div_add_mod (lval ls) (2 ^ (64 * n))
        have h3 := Nat.mod_lt (lval ls) (pow64_pos n)
        have h4 : 2 ^ (64 * (n + 1)) = 2 ^ 64 * 2 ^ (64 * n) := by rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
        rw [h1, Nat.mul_one] at h2
        rw [h4]; constructor <;> omega)
      refine ⟨⟨d, ho⟩, hl, fun hi => ?_, fun i hi hin => ?_⟩
      · rw [shr_lval hN.1 (Nat.le_of_lt hi), List.drop_eq_getElem_cons hi,
          List.drop_eq_nil_of_le (show ls.length ≤ n + 1 by omega), lval_singleton] at h1
        exact h1
      · rw [and_zero_iff (hN.1 _ (List.getElem_mem hi)), ← limbW_lval hN.1 hi]; exact h i hin
    · rintro ⟨-, hl, ht, h⟩
      have hi : n < ls.length := by omega
      refine ⟨by rw [shr_lval hN.1 (Nat.le_of_lt hi), List.drop_eq_getElem_cons hi,
        List.drop_eq_nil_of_le (show ls.length ≤ n + 1 by omega), lval_singleton]; exact ht hi, fun i hin => ?_⟩
      have hi : i < ls.length := by omega
      rw [limbW_lval hN.1 hi, ← and_zero_iff (hN.1 _ (List.getElem_mem hi))]; exact h i hi hin

theorem word_land (x y : Nat) : LLVM.Int.and (.val (BitVec.ofNat 64 x)) (.val (BitVec.ofNat 64 y)) =
    .val (BitVec.ofNat 64 (x &&& y)) := by
  simp only [LLVM.Int.and]
  refine congrArg LLVM.Int.val (BitVec.eq_of_toNat_eq ?_)
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.and_mod_two_pow]

/-! ## The check -/

/-- The contract of `pg_arr_check`. -/
def CheckSpec (f : Ext) : Prop :=
  ∀ (m : MemoryState) (a v n acc : Nat) (mask : UInt64), HeapInv m → NLA m → a < 2 ^ 64 →
    NatObj cntRep m a v → 0 < n → n + 1 < 2 ^ 64 → acc < 2 ^ 64 →
    OkOrFail (f #[argPtr a, argWord n, argWord (~~~mask).toNat, argWord acc] m) fun r =>
      r = (m, #[argWord (if arrOk n mask v then acc else 1)])

variable {T : MTy → TypeAttr} {call : CallOracle}

theorem checkFn_spec {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    {pa : LLVM.PointerType} (hP : (T .ptr).val = .llvmPointerType pa) (F : Nat) :
    CheckSpec (runFuncCFG T call F checkFn) := by
  intro m a v n acc mask hinv hnla ha hv hn hn64 hacc
  obtain ⟨ls, hvw, rfl⟩ := natObj_viewC hv
  replace hv := hvw
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hnm : (~~~mask).toNat < 2 ^ 64 := UInt64.toNat_lt _
  have hok := arrOk_view (mask := mask) hn hv
  generalize (~~~mask).toNat = nm at hnm hok ⊢
  refine Safe.func (b := ckEntry) (rest := [ckObj, ckWords, hopBlock "start" "head" [("n", .i 64)], ckHead, ckTest,
    hopBlock "next" "head" [("j", .i 64)], ckYes, ckNo]) rfl rfl (P := fun r => r = (m, #[argWord (if arrOk n mask (lval ls) then acc else 1)])) ?_ F
  have b1 : blockOf checkFn.blocks "obj" = some ckObj := rfl
  have b2 : blockOf checkFn.blocks "words" = some ckWords := rfl
  have b3 : blockOf checkFn.blocks "head" = some ckHead := rfl
  have b4 : blockOf checkFn.blocks "test" = some ckTest := rfl
  have b5 : blockOf checkFn.blocks "yes" = some ckYes := rfl
  have b6 : blockOf checkFn.blocks "no" = some ckNo := rfl
  have hno : ∀ regs, ¬ arrOk n mask (lval ls) = true → Enters T call checkFn.blocks
      (fun r => (r.2.popFrame m.depth, #[r.1]) = (m, #[argWord (if arrOk n mask (lval ls) then acc else 1)]))
      regs (enter m) "no" [] := fun regs h => by
    simp only [Enters, b6, ckNo]
    run_ops []
    refine Safe.step ?_
    run_ops []
    rw [ite_eq_right h]
    exact .ok ⟨argWord 1, by run_ops [], return_self hnla _⟩
  refine Safe.step ?_
  simp only [ckEntry, isObjOps]
  run_ops [even_test]
  refine .ok ⟨a % 2 = 0, inferInstance, by run_ops [argBit], fun h0 => ?_, fun h0 => hno _ fun h =>
    h0 (hok.mp h).1.choose_spec.even⟩
  rcases id hv with ⟨x, -, rfl, -⟩ | ⟨d, ho, hN, -⟩
  · simp only [boxWord] at h0; omega
  have ho' := cntObj_mono (extends_depth m (m.depth + 1)) ho
  have s1 := cntObj_load_size hT ho'
  have s2 := cntObj_load_digits hP ho'
  simp only [argWord, argPtr] at s1 s2
  have hl64 : ls.length < 2 ^ 64 := ho.size.1
  simp only [Enters, b1, ckObj]
  run_ops [bindInto]
  refine Safe.step ?_
  run_ops [gep_ptr a sizeOff ha, s1, word_eq hl64 hn64]
  refine .ok ⟨ls.length = n + 1, inferInstance, by run_ops [argBit], fun h1 => ?_, fun h1 => hno _ fun h =>
    h1 (hok.mp h).2.1⟩
  simp only [Enters, b2, ckWords]
  run_ops [bindInto]
  refine Safe.step ?_
  have hnl : n < ls.length := by omega
  have stl := load_limb hT hinv' ho'.limbs.words hnl
  simp only [argWord] at stl
  run_ops [gep_ptr a digitsOff ha, s2, stl, word_eq (hN.1 _ (List.getElem_mem hnl)) (show 1 < 2 ^ 64 by decide)]
  refine .ok ⟨ls[n] = 1, inferInstance, by run_ops [argBit], fun ht => ?_, fun ht => hno _ fun h =>
    ht ((hok.mp h).2.2.1 hnl)⟩
  have hloop := Safe.loop (T := T) (call := call) (bs := checkFn.blocks)
    (Q := fun r => (r.2.popFrame m.depth, #[r.1]) = (m, #[argWord (if arrOk n mask (lval ls) then acc else 1)]))
    (ops := ckHead.ops.toList) (term := ckHead.term)
    (I := fun k regs m' => m' = enter m ∧ regs "d" = some (argPtr d) ∧ regs "k" = some (argWord k) ∧
      regs "z" = some (argWord 0) ∧ regs "o" = some (argWord 1) ∧ regs "nm" = some (argWord nm) ∧
      regs "acc" = some (argWord acc) ∧ k ≤ n ∧ ∀ i (h : i < ls.length), k ≤ i → i < n → ls[i] &&& nm = 0) ?_ ?_
  · refine Enters.hop (t := "head") (args := [("n", .i 64)]) rfl ?_
    simp only [Enters, b3, ckHead]
    run_ops [bindInto, Option.map_some]
    refine hloop n _ _ ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, Nat.le_refl _, fun i _ h2 h3 => by omega⟩ <;> run_ops []
  · rintro regs m' ⟨rfl, r1, r2, r3, r4, r5, r6, -, hall⟩
    refine Safe.step ?_
    simp only [ckHead]
    run_ops [r2, r3, word_eq (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨True, inferInstance, by run_ops [argBit], fun _ => ?_, fun h => absurd trivial h⟩
    simp only [Enters, b5, ckYes]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops []
    rw [ite_eq_left (hok.mpr ⟨⟨d, ho⟩, h1, fun _ => ht, fun i hi hin => hall i hi (Nat.zero_le _) hin⟩)]
    exact .ok ⟨argWord acc, by run_ops [r6], return_self hnla _⟩
  · rintro k ih regs m' ⟨rfl, r1, r2, r3, r4, r5, r6, hk, hall⟩
    have hkl : k < ls.length := by omega
    have hvk := hN.1 _ (List.getElem_mem hkl)
    refine Safe.step ?_
    simp only [ckHead]
    run_ops [r2, r3, word_eq (show k + 1 < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨k + 1 = 0, inferInstance, by run_ops [argBit], fun h => absurd h (by omega), fun _ => ?_⟩
    simp only [Enters, b4, ckTest]
    run_ops [bindInto]
    refine Safe.step ?_
    have hld := load_limb hT hinv' ho'.limbs.words hkl
    simp only [argWord] at hld
    run_ops [r1, r2, r3, r4, r5, word_sub (show 1 ≤ k + 1 by omega), Nat.add_sub_cancel, hld, word_land,
      word_eq (show ls[k] &&& nm < 2 ^ 64 from Nat.lt_of_le_of_lt Nat.and_le_left hvk) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨ls[k] &&& nm = 0, inferInstance, by run_ops [argBit], fun h => ?_, fun h => hno _ fun h' =>
      h ((hok.mp h').2.2.2 k hkl (by omega))⟩
    refine Enters.hop (t := "head") (args := [("j", .i 64)]) rfl ?_
    simp only [Enters, b3, ckHead]
    run_ops [bindInto, Option.map_some]
    refine ih _ _ ⟨rfl, by run_ops [r1], by run_ops [], by run_ops [r3], by run_ops [r4], by run_ops [r5],
      by run_ops [r6], by omega, fun i hi h2 h3 => ?_⟩
    rcases Nat.eq_or_lt_of_le h2 with rfl | h2
    · exact h
    · exact hall i hi h2 h3

/-! ## The arguments -/

/-- The arguments of the kernel for the numbers `ns`. -/
def mkArgs : (as : List (Nat × UInt64)) → List Nat → StubArgs (argTys as)
  | [], _ => ()
  | a :: as, ns => (unpackW a.1 (ns.headD 0), mkArgs as ns.tail)

theorem listsOf_mk : ∀ (as : List (Nat × UInt64)) (ns : List Nat), ns.length = as.length →
    listsOf as (mkArgs as ns) = (as.zip ns).map fun p => (unpackW p.1.1 p.2).toList
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | a :: as, n :: ns, h => by
    show _ :: listsOf as (mkArgs as ns) = _
    rw [listsOf_mk as ns (by simpa using h)]; rfl

theorem allowed_mk : ∀ (as : List (Nat × UInt64)) (ns : List Nat), ns.length = as.length →
    ((as.zip ns).all fun p => arrOk p.1.1 p.1.2 p.2) = true → allowed as (mkArgs as ns)
  | [], _, _, _ => trivial
  | _ :: _, [], h, _ => by simp at h
  | a :: as, n :: ns, h, hall => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    refine ⟨fun w hw => ?_, allowed_mk as ns (by simpa using h) hall.2⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hi' : i < a.1 := Nat.lt_of_lt_of_eq hi (Vector.length_toList (xs := unpackW a.1 n))
    have h1 := hall.1
    simp only [arrOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h1
    have h2 := h1.2 i hi'
    simpa [mkArgs, unpackW] using h2

/-- The buffers `ds` hold the words of the arguments. -/
def Digs (m : MemoryState) : (as : List (Nat × UInt64)) → StubArgs (argTys as) → List Nat → Prop
  | [], _, [] => True
  | [], _, _ :: _ => False
  | _ :: _, _, [] => False
  | _ :: as, x, d :: ds => LimbsAt m d (nats (Vector.toList x.1)) ∧ Digs m as x.2 ds

/-- The registers `p_i` hold the addresses `ds`. -/
def RegsP (r : Regs) : Nat → List Nat → Prop
  | _, [] => True
  | i, d :: ds => r (rg .p i) = some (argPtr d) ∧ RegsP r (i + 1) ds

theorem RegsP.congr {r r' : Regs} : ∀ {ds : List Nat} {i : Nat}, (∀ j, i ≤ j → r' (rg .p j) = r (rg .p j)) →
    RegsP r i ds → RegsP r' i ds
  | [], _, _, _ => trivial
  | _ :: _, i, h, ⟨h1, h2⟩ => ⟨(h i (Nat.le_refl _)).trans h1, RegsP.congr (fun j hj => h j (by omega)) h2⟩

theorem Digs.imp {m m' : MemoryState} : ∀ {as : List (Nat × UInt64)} {x : StubArgs (argTys as)} {ds : List Nat},
    (∀ d ls, LimbsAt m d ls → LimbsAt m' d ls) → Digs m as x ds → Digs m' as x ds
  | [], _, [], _, _ => trivial
  | [], _, _ :: _, _, h => h.elim
  | _ :: _, _, [], _, h => h.elim
  | _ :: _, _, _ :: _, hi, h => ⟨hi _ _ h.1, Digs.imp hi h.2⟩

/-- The register `kv` is none of the registers `rg`. -/
theorem rg_ne_kv (q : Pf) (j : Nat) : rg q j ≠ "kv" :=
  fun h => not_name_of_last (fun c hc => by simp at hc; subst hc; decide) h.symm

theorem set_kv (r : Regs) (q : Pf) (j : Nat) (v : RuntimeValue) : (r.set "kv" v) (rg q j) = r (rg q j) := by
  unfold Regs.set
  rw [ite_eq_right (rg_ne_kv q j)]

/-- Evaluates operations on the registers `rg`. -/
local macro "run_rg" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [ops_const, ops_binop, ops_icmp, ops_cast, ops_gep, ops_load, ops_store, execOps_nil, execOp,
    ptrOf_word, regInt_eq, intOfVal_some, set_rg, set_kv, argPtr, argWord, castSem, LLVM.IntPred.fromNat, Interp.bind_ok,
    Interp.pure_eq, constWord, constLit, reduceCtorEq, false_and, and_false, true_and, and_self, and_true,
    List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ↓reduceIte, ↓reduceDIte,
    $ls,*])

/-- The entry block binds the parameters. -/
theorem bind_params : ∀ (as : List (Nat × UInt64)) (i : Nat) (vs : List RuntimeValue), vs.length = as.length →
    ∃ r, bindArgs (params (argTys as) i) vs = some r ∧ RegsArgs r i vs
  | [], _, [], _ => ⟨_, rfl, trivial⟩
  | [], _, _ :: _, h => by simp at h
  | _ :: _, _, [], h => by simp at h
  | a :: as, i, v :: vs, h => by
    obtain ⟨r, h1, h2⟩ := bind_params as (i + 1) vs (by simpa using h)
    refine ⟨r.set (rg .x i) v, ?_, ?_, ?_⟩
    · show (bindArgs (params (argTys as) (i + 1)) vs).map _ = _
      rw [h1]; rfl
    · rw [set_rg, ite_eq_left ⟨rfl, rfl⟩]
    · exact h2.congr fun j hj => by rw [set_rg, ite_eq_right fun h => by omega]

/-- **The checks**: `c` stays if every argument passes, and is 1 else. -/
theorem check_run (hck : CheckSpec (call (sym "pg_arr_check"))) {m : MemoryState} (hinv : HeapInv m) (hnla : NLA m)
    {os : List MOp} {R : Regs × MemoryState → Prop} : ∀ (as : List (Nat × UInt64)) (i : Nat)
    (xs : List (Pointer × Nat)) (regs : Regs) (c : Nat), xs.length = as.length →
    (∀ a ∈ as, 0 < a.1 ∧ a.1 + 1 < 2 ^ 64) → (∀ x ∈ xs, NatObj cntRep m x.1.address.toNat x.2) →
    RegsArgs regs i (linkArgs xs) → regs (rg .c i) = some (argWord c) → c < 2 ^ 64 →
    (∀ regs', Keep [.k, .m, .c] regs regs' → regs' (rg .c (i + as.length)) =
        some (argWord (if ((as.zip (xs.map (·.2))).all fun p => arrOk p.1.1 p.1.2 p.2) = true then c else 1)) →
      OkOrFail (execOps T call os (regs', m)) R) →
    OkOrFail (execOps T call (checkOps as i ++ os) (regs, m)) R
  | [], i, [], regs, c, _, _, _, _, hc, _, h => h regs (Keep.refl _ _) (by simpa using hc)
  | [], _, _ :: _, _, _, hl, _, _, _, _, _, _ => by simp at hl
  | _ :: _, _, [], _, _, hl, _, _, _, _, _, _ => by simp at hl
  | a :: as, i, x :: xs, regs, c, hl, has, hxs, hr, hc, hc64, h => by
    obtain ⟨ha1, ha2⟩ := has a (by simp)
    obtain ⟨hx1, hx2⟩ := hr
    have hx1 : regs (rg .x i) = some (argPtr x.1.address.toNat) := by rw [hx1, argPtr, ptrAt_toNat]
    simp only [checkOps, List.cons_append]
    run_rg []
    refine okOrFail_call [argPtr x.1.address.toNat, argWord a.1, argWord (~~~a.2).toNat, argWord c]
      (by run_rg [hx1, hc]) (hck m _ x.2 a.1 c a.2 hinv hnla (UInt64.toNat_lt _) (hxs x (by simp)) ha1 ha2 hc64) ?_
    intro m' rs he
    cases he
    refine ⟨_, rfl, ?_⟩
    refine check_run hck hinv hnla as (i + 1) xs _ (if arrOk a.1 a.2 x.2 = true then c else 1) (by simpa using hl)
      (fun b hb => has b (by simp [hb])) (fun y hy => hxs y (by simp [hy])) (hx2.congr fun j _ => by run_rg [])
      (by run_rg []) (by split <;> omega) fun regs' hk h' => ?_
    refine h regs' (Keep.trans (((((Keep.refl _ regs).set (by simp) i _).set (by simp) i _).set (by simp) (i + 1) _)) hk) ?_
    rw [show i + (a :: as).length = i + 1 + as.length by simp; omega, h']
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    by_cases h1 : arrOk a.1 a.2 x.2 = true
    · simp only [h1, ite_true, true_and]
    · simp only [h1, ite_false, false_and, ite_self, Bool.false_eq_true]

/-- **The addresses of the digits.** -/
theorem dig_run {pa : LLVM.PointerType} (hP : (T .ptr).val = .llvmPointerType pa) {m m1 : MemoryState}
    (he : Extends m m1) : ∀ (as : List (Nat × UInt64)) (i : Nat)
    (xs : List (Pointer × Nat)) (regs : Regs), xs.length = as.length → (∀ a ∈ as, 0 < a.1) →
    (∀ x ∈ xs, NatObj cntRep m x.1.address.toNat x.2) → RegsArgs regs i (linkArgs xs) →
    ((as.zip (xs.map (·.2))).all fun p => arrOk p.1.1 p.1.2 p.2) = true →
    ∃ regs' ds, (∀ os, execOps T call (digOps as i ++ os) (regs, m1) = execOps T call os (regs', m1)) ∧
      (∀ q j, (q ≠ .a ∧ q ≠ .p) ∨ j < i → regs' (rg q j) = regs (rg q j)) ∧ RegsP regs' i ds ∧
      Digs m as (mkArgs as (xs.map (·.2))) ds
  | [], i, xs, regs, _, _, _, _, _ => ⟨regs, [], fun _ => rfl, fun _ _ _ => rfl, trivial, trivial⟩
  | _ :: _, _, [], _, hl, _, _, _, _ => by simp at hl
  | a :: as, i, x :: xs, regs, hl, has, hxs, hr, hall => by
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨hx1, hx2⟩ := hr
    have hx1 : regs (rg .x i) = some (argPtr x.1.address.toNat) := by rw [hx1, argPtr, ptrAt_toNat]
    obtain ⟨ls, hv, hval⟩ := natObj_viewC (hxs x (by simp))
    have h1 := hall.1
    rw [← hval] at h1
    obtain ⟨⟨d, ho⟩, hlen, -⟩ := (arrOk_view (has a (by simp)) hv).mp h1
    have s1 := cntObj_load_digits hP (cntObj_mono he ho)
    simp only [argPtr] at s1
    obtain ⟨regs', ds, g1, g2, g3, g4⟩ := dig_run hP he as (i + 1) xs
      ((regs.set (rg .a i) (argPtr (x.1.address.toNat + digitsOff))).set (rg .p i) (argPtr d)) (by simpa using hl)
      (fun b hb => has b (by simp [hb])) (fun y hy => hxs y (by simp [hy])) (hx2.congr fun j _ => by run_rg []) hall.2
    refine ⟨regs', d :: ds, fun os => ?_, fun q j hq => ?_, ⟨?_, g3⟩, ?_, g4⟩
    · rw [← g1 os]
      simp only [digOps, List.cons_append]
      run_rg [hx1, gep_ptr _ digitsOff (UInt64.toNat_lt x.1.address), s1]
    · rw [g2 q j (hq.imp id fun h => by omega), set_rg, set_rg]
      rcases hq with ⟨h2, h3⟩ | h2
      · rw [ite_eq_right fun h => h3 h.1, ite_eq_right fun h => h2 h.1]
      · rw [ite_eq_right fun h => by omega, ite_eq_right fun h => by omega]
    · rw [g2 .p i (.inr (by omega)), set_rg, ite_eq_left ⟨rfl, rfl⟩]
    · show LimbsAt m d (nats (unpackW a.1 x.2).toList)
      rw [← hval, unpack_take ho.limbs.2.1 (by omega)]
      exact ho.limbs.take _

/-- The buffer of the argument `j`. -/
theorem digs_get {m : MemoryState} {r : Regs} : ∀ {as : List (Nat × UInt64)} {i j : Nat}
    {x : StubArgs (argTys as)} {ds : List Nat} {a : Nat × UInt64}, Digs m as x ds → RegsP r i ds → as[j]? = some a →
    ∃ d, r (rg .p (i + j)) = some (argPtr d) ∧ LimbsAt m d (nats (argWords (argTys as) x j)) ∧
      (argWords (argTys as) x j).length = a.1
  | [], _, _, _, _, _, _, _, h => by simp at h
  | _ :: _, _, _, _, [], _, h, _, _ => h.elim
  | b :: as, i, 0, x, d :: ds, a, h, hr, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    exact ⟨d, hr.1, h.1, Vector.length_toList (xs := x.1)⟩
  | b :: as, i, j + 1, x, d :: ds, a, h, hr, hj => by
    obtain ⟨d', h1, h2⟩ := digs_get (j := j) h.2 hr.2 (by simpa using hj)
    exact ⟨d', by rw [show i + (j + 1) = i + 1 + j by omega]; exact h1, h2⟩

/-- **The operands of the kernel.** -/
theorem kernel_args {m m2 : MemoryState} {r : Regs} {dst len : Nat} (sel : Nat → WTy → Bool)
    (hd : ∀ d ls, LimbsAt m d ls → LimbsAt m2 d ls ∧ Apart d (8 * ls.length) dst len) :
    ∀ (as : List (Nat × UInt64)) (i : Nat) (x : StubArgs (argTys as)) (ds : List Nat), Digs m as x ds → RegsP r i ds →
      ∃ vs, (kernelArgs sel (argTys as) i).mapM (fun a => r a.1) = some vs ∧
        KInsAt m2 dst len (selIns sel (argTys as) i x) vs
  | [], _, _, _, _, _ => ⟨[], rfl, trivial⟩
  | _ :: _, _, _, [], h, _ => h.elim
  | a :: as, i, x, d :: ds, h, hr => by
    obtain ⟨vs, h1, h2⟩ := kernel_args sel hd as (i + 1) x.2 ds h.2 hr.2
    obtain ⟨g1, g2⟩ := hd d _ h.1
    have hh : HeapHolds m2 d (8 * (Vector.toList x.1).length) := by simpa using g1.1
    show ∃ vs, ((if sel i (.arr `Words a.1) then [(rg .p i, MTy.ptr)] else []) ++
      kernelArgs sel (argTys as) (i + 1)).mapM (fun a => r a.1) = some vs ∧ KInsAt m2 dst len
        ((if sel i (.arr `Words a.1) then [KIn.buf (Vector.toList x.1)] else []) ++ selIns sel (argTys as) (i + 1) x.2) vs
    by_cases hs : sel i (.arr `Words a.1) = true
    · refine ⟨argPtr d :: vs, ?_, ?_⟩
      · simp only [hs, ite_true, List.cons_append, List.nil_append, List.mapM_cons, hr.1, h1, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def]
      · simp only [hs, ite_true, List.cons_append, List.nil_append]
        exact ⟨⟨d, rfl, hh, (flatAt_iff hh).mpr g1, by simpa using g2⟩, h2⟩
    · exact ⟨vs, by simpa [hs] using h1, by simpa [hs] using h2⟩

/-! ## The stub -/

theorem okB_iff {A : ArrCall} (h : okB A = true) : (∀ a ∈ A.args, 0 < a.1 ∧ 8 * (a.1 + 1) < 2 ^ 31) ∧ 0 < A.res ∧
    8 * (A.res + 1) < 2 ^ 31 ∧ ∀ j, A.inPl = some j → ∃ a, A.args[j]? = some a ∧ a.1 = A.res := by
  simp only [okB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.1, h.1.1.2, h.1.2, fun j hj => ?_⟩
  have h2 := h.2
  rw [hj] at h2
  replace h2 : (A.args[j]?.map fun a => a.1 == A.res).getD false = true := h2
  cases ha : A.args[j]? with
  | none => rw [ha] at h2; simp at h2
  | some a => rw [ha] at h2; exact ⟨a, rfl, by simpa using h2⟩

/-- **The copy of the argument that the kernel updates.** -/
theorem place_rule (hC : CallsC call) {A : ArrCall} (hA : okB A = true) {m m1 : MemoryState} (hinv : HeapInv m1)
    (hn : NLA m1) {rp : Nat} (hh : HeapHolds m1 rp (8 * A.res)) {x : StubArgs (argTys A.args)} {ds : List Nat}
    {regs : Regs} (hd : Digs m A.args x ds) (hr : RegsP regs 0 ds)
    (hm : ∀ d ls, LimbsAt m d ls → LimbsAt m1 d ls ∧ Apart d (8 * ls.length) rp (8 * A.res))
    (r1 : regs (rg .d 0) = some (argPtr rp)) {os : List MOp} {R : Regs × MemoryState → Prop}
    (h : ∀ m2 regs', Writes m1 m2 rp (8 * A.res) → FlatAt m2 rp ((sigOf A).preload x) →
      Keep [.n, .z, .u] regs regs' → OkOrFail (execOps T call os (regs', m2)) R) :
    OkOrFail (execOps T call (placeOps A ++ os) (regs, m1)) R := by
  cases hj : A.inPl with
  | none =>
    simp only [placeOps, hj, List.nil_append]
    refine h m1 regs (Writes.refl _ _ _) ?_ (Keep.refl _ _)
    simp only [StubSig.preload, sigOf, hj]
    intro k hk; simp at hk
  | some j =>
    obtain ⟨a, ha, hal⟩ := (okB_iff hA).2.2.2 j hj
    obtain ⟨d, h1, h2, h3⟩ := digs_get hd hr ha
    rw [Nat.zero_add] at h1
    obtain ⟨h4, h5⟩ := hm _ _ h2
    have hlen : (nats (argWords (argTys A.args) x j)).length = A.res := by rw [nats_length, h3, hal]
    rw [hlen] at h5
    simp only [placeOps, hj, List.cons_append, List.nil_append]
    run_rg []
    refine okOrFail_call [argPtr rp, argPtr d, argWord A.res, argWord 0] (by run_rg [r1, h1])
      (copy_rule hC.incr hinv hn hlen h4.words (LiveHolds.of_heapHolds hh) (by
        unfold Apart at h5; unfold BelowOrPast; omega)) ?_
    rintro m2 rs ⟨e, hw, hd2⟩
    refine ⟨_, e, h m2 _ hw ?_ ((((Keep.refl _ regs).set (by simp) 0 _).set (by simp) 1 _).set (by simp) 1 _)⟩
    simp only [StubSig.preload, sigOf, hj]
    have hh2 : HeapHolds m2 rp (8 * (argWords (argTys A.args) x j).length) := by
      rw [h3, hal]; exact hw.heapHolds hh
    exact (flatAt_iff hh2).mpr ⟨by simpa using hh2, hd2.2⟩

/-- **The stub meets the contract of a linked primitive**, for every signature with `okB`: if the kernel computes `A.f` on
    arrays with allowed words (`KernelSpec`, on the memories of a run), the stub computes `A.natF` on numbers. -/
theorem stubFn_spec {sg : IntegerType.Signedness} (_hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    {pa : LLVM.PointerType} (hP : (T .ptr).val = .llvmPointerType pa) (hC : CallsC call)
    (hck : CheckSpec (call (sym "pg_arr_check"))) {A : ArrCall} (hA : okB A = true)
    (hK : (sigOf A).KernelSpec A.kernel (domOf A) (funOf A) (guardOracle call)) (F : Nat) :
    FnCN (runFuncCFG T call F (stubFn A)) A.args.length A.natF := by
  intro m xs hinv hnla hl hxs
  obtain ⟨hA1, hA2, hA3, -⟩ := okB_iff hA
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hnla' : NLA (enter m) := hnla.depth_succ
  have hxs' : ∀ x ∈ xs, NatObj cntRep (enter m) x.1.address.toNat x.2 := fun x hx =>
    (hxs x hx).mono (extends_depth m _)
  obtain ⟨regs, hb, hr⟩ := bind_params A.args 0 (linkArgs xs) (by simpa using hl)
  refine Safe.func (fn := stubFn A) (b := stEntry A) (rest := [stGo A, stNo]) rfl hb (P := RetN m (A.natF (xs.map (·.2)))) ?_ F
  have b1 : blockOf (stubFn A).blocks "go" = some (stGo A) := rfl
  have b2 : blockOf (stubFn A).blocks "no" = some stNo := rfl
  refine Safe.step ?_
  simp only [stEntry]
  run_rg []
  refine check_run hck hinv' hnla' A.args 0 xs _ 0 hl (fun a ha => by have := hA1 a ha; omega) hxs'
    (hr.congr fun j _ => by run_rg []) (by run_rg []) (by decide) fun regs1 hk1 hc1 => ?_
  rw [Nat.zero_add] at hc1
  have hok : ((A.args.zip (xs.map (·.2))).all fun p => arrOk p.1.1 p.1.2 p.2) = A.okArgs (xs.map (·.2)) := rfl
  rw [hok] at hc1
  run_rg [hc1, word_eq (show (if A.okArgs (xs.map (·.2)) = true then 0 else 1) < 2 ^ 64 by split <;> decide)
    (show 0 < 2 ^ 64 by decide)]
  refine .ok ⟨A.okArgs (xs.map (·.2)) = true, inferInstance, ?_, fun h1 => ?_, fun h1 => ?_⟩
  · by_cases h1 : A.okArgs (xs.map (·.2)) = true <;> simp [h1, argBit]
  · -- the call of the kernel
    simp only [Enters, b1, stGo]
    simp only [List.mapM_nil, Option.pure_def, bindInto]
    refine Safe.step ?_
    have hr1 : RegsArgs regs1 0 (linkArgs xs) := by
      refine RegsArgs.congr (fun j _ => ?_) hr
      rw [hk1 .x j (by simp)]; run_rg []
    refine (?_ : ∀ R1 : Regs, RegsArgs R1 0 (linkArgs xs) → OkOrFail (execOps T call (goOps A) (R1, enter m)) fun s =>
      Exits T call (stubFn A).blocks (fun r => RetN m (A.natF (xs.map (·.2))) (r.2.popFrame m.depth, #[r.1])) s.1 s.2
        (.ret (rg .h 0, .ptr))) _ (hr1.congr fun j _ => by run_rg [])
    clear hc1 hk1 hr1 regs1
    intro regs1 hr1
    generalize hns : xs.map (·.2) = ns at *
    simp only [goOps]
    run_rg []
    refine okOrFail_call [argWord (8 * (A.res + 1))] (by run_rg []) (by
      rw [hC.alloc]
      exact alloc_ruleC (Own.refl hinv') hnla' (n := 8 * (A.res + 1)) (by omega)) ?_
    rintro m1 rs ⟨ho1, hn1, -, rp, rfl, -, hrp, hlt, hob, -, hfr⟩
    refine ⟨_, rfl, ?_⟩
    obtain ⟨regs2, ds, g1, g2, g3, g4⟩ := dig_run (call := call) hP ho1.ext A.args 0 xs
      ((regs1.set (rg .s 0) (argWord (8 * (A.res + 1)))).set (rg .d 0) (argPtr rp)) hl (fun a ha => (hA1 a ha).1) hxs'
      (hr1.congr fun j _ => by run_rg []) (by rw [hns, hok]; exact h1)
    rw [hns] at g4
    have g1 := g1
    simp only [argWord] at g1
    rw [g1]
    have hh1 := objAt_holds hob
    have hap : ∀ d ls, LimbsAt (enter m) d ls → Apart d (8 * ls.length) rp (8 * A.res) := fun d ls h => by
      have := hfr.apart (LiveHolds.of_heapHolds h.1)
      unfold Apart at this ⊢; omega
    refine place_rule hC hA ho1.heap hn1 (hh1.sub (Nat.le_refl _) (by omega)) g4 g3
      (fun d ls h => ⟨h.mono ho1.ext, hap d ls h⟩) (by rw [g2 .d 0 (by simp)]; run_rg []) ?_
    intro m2 regs3 w2 hpre hk3
    have hi2 := w2.heapInv ho1.heap
    have hn2 := w2.nla hn1
    have r2 : regs3 (rg .d 0) = some (argPtr rp) := by
      rw [hk3 .d 0 (by simp), g2 .d 0 (by simp)]; run_rg []
    have hrP : RegsP regs3 0 ds := g3.congr fun j _ => hk3 .p j (by simp)
    obtain ⟨vs, k1, k2⟩ := kernel_args (m2 := m2) (dst := rp) (len := 8 * A.res) (sigOf A).sel (fun d ls h =>
      ⟨w2.limbsAt (h.mono ho1.ext) (hap d ls h), hap d ls h⟩) A.args 0 _ ds g4 hrP
    have hjoin : (sigOf A).mode ≠ .join := by simp only [sigOf]; cases A.inPl <;> simp
    have hsplit : (sigOf A).mode.split = false := by simp only [sigOf]; cases A.inPl <;> rfl
    have hops : (sigOf A).operands.mapM (fun a => regs3 a.1) = some ((sigOf A).dstArg rp ++ vs) := by
      have e : (sigOf A).operands = (rg .d 0, MTy.ptr) :: kernelArgs (sigOf A).sel (argTys A.args) 0 := by
        unfold StubSig.operands
        rw [ite_eq_right hjoin]; rfl
      rw [e]
      simp only [List.mapM_cons, r2, k1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      rfl
    have hin : (sigOf A).inputs (mkArgs A.args ns) = selIns (sigOf A).sel (argTys A.args) 0 (mkArgs A.args ns) := by
      unfold StubSig.inputs
      rw [ite_eq_right hjoin]; rfl
    have hKP : (sigOf A).KernelPre m2 rp (mkArgs A.args ns) vs :=
      ⟨fun _ => w2.heapHolds (show HeapHolds m1 rp (8 * A.res) from hh1.sub (Nat.le_refl _) (by omega)), by rw [hin]; exact k2, hpre,
        fun ha => StubSig.kSep_apart hsplit ha _ _⟩
    have hns' : ns.length = A.args.length := by rw [← hns, List.length_map]; exact hl
    refine okOrFail_call _ hops (okOrFail_guard.mp (hK m2 hi2 rp (mkArgs A.args ns) vs (allowed_mk _ _ hns' h1) hKP) hn2) ?_
    rintro m3 rs ⟨w3, u, hu, hout⟩
    refine ⟨u, hu, ?_⟩
    have w3 : Writes m2 m3 rp (8 * A.res) := w3
    have hh3 := w3.heapHolds (w2.heapHolds hh1)
    have hout : FlatAt m3 rp (A.f (listsOf A.args (mkArgs A.args ns))).toList := hout
    generalize hys : A.f (listsOf A.args (mkArgs A.args ns)) = ys at hout
    have hyl : ys.toList.length = A.res := Vector.length_toList
    have hlim : LimbsAt m3 rp (nats ys.toList) :=
      (flatAt_iff (hh3.sub (Nat.le_refl _) (by rw [hyl]; omega))).mp hout
    obtain ⟨m4, st, w4, d4⟩ := store_limb (w := 1) (w3.heapInv hi2)
      (LiveHolds.of_heapHolds (hh3.sub (a' := rp + 8 * A.res) (n' := 8) (by omega) (by omega))) (by decide)
    simp only [argWord] at st
    run_rg [r2, gep_ptr rp (8 * A.res) (show rp < 2 ^ 64 by omega), st]
    have ho4 : Own (enter m) m4 [(enter m).objects.size] :=
      ((ho1.writes w2 (hfr.sub (Nat.le_refl _) (by omega)) hinv').writes w3 (hfr.sub (Nat.le_refl _) (by omega))
        hinv').writes w4 (hfr.sub (by omega) (by omega)) hinv'
    refine nat_retC hC.nat hinv hnla ho4 (w4.nla (w3.nla hn2)) (j := m.objects.size) (s := 8 * (A.res + 1))
      (n := A.res + 1) (ls := nats ys.toList ++ [1]) (Nat.le_refl _)
      (objAt_congr (objAt_congr (objAt_congr hob w2.objects) w3.objects) w4.objects) (by omega) (Nat.le_refl _)
      (limbs_append.mpr ⟨nats_limbs _, limbs_cons.mpr ⟨by decide, Limbs.nil⟩⟩) ?_ (by simp) hrp ?_ (by simp)
      (fun _ h => h) (by run_rg [r2]) (by run_rg [])
    · refine WordBytes.append (w4.limbsAt hlim (by simp)).2.2 ?_
      rw [nats_length, hyl]; exact d4.2.2
    · rw [lval_pack, ArrCall.natF, ite_eq_left h1, ← hys, listsOf_mk _ _ hns']; rfl
  · -- an argument is not an array: the result is 0
    simp only [Enters, b2, stNo]
    simp only [List.mapM_nil, Option.pure_def, bindInto]
    refine Safe.step ?_
    run_rg []
    refine .ok ⟨argPtr (boxWord 0), by run_rg [boxWord], ?_⟩
    show RetN m _ ((enter m).popFrame m.depth, #[argPtr (boxWord 0)])
    rw [return_self hnla]
    exact retN_box (Own.refl hinv) (by decide) (by rw [ArrCall.natF, ite_eq_right h1])

end PureVeir.Proof.Prim.Arr
