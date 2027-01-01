module

public import PureVeir.Proof.ReuseInv.TokenVal
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import Std.Data.String.ToNat

/-!
# The reuse with a count check

`reuseLitC t n` is `_rcb_reuse.t.n` (`reuseLit t n`) with the check that `reuse_token_step` needs:
on an even address the count word is loaded, and only a count of `1` takes the reuse in place;
another count releases the reference (`pg_dec`) and takes the fresh path.

* `reuse_chk`: the check on a count of `1`;
* `reuseLitC_inplace`: **on an object of count `1`, the run is the reuse in place** (the stores
  of `reuseLit_inplace`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- The names of the check. -/
theorem k_ne_x (n m : Nat) : s!"k{n}" ≠ s!"x{m}" := pfx_ne (by decide) (by decide) (by decide) _ _
theorem k_ne_v (n m : Nat) : s!"k{n}" ≠ s!"v{m}" := pfx_ne (by decide) (by decide) (by decide) _ _
theorem k_ne_c (n m : Nat) : s!"k{n}" ≠ s!"c{m}" := pfx_ne (by decide) (by decide) (by decide) _ _
theorem k_ne_a (n m : Nat) : s!"k{n}" ≠ s!"a{m}" := pfx_ne (by decide) (by decide) (by decide) _ _
theorem k_ne_k {n m : Nat} (h : n ≠ m) : s!"k{n}" ≠ s!"k{m}" := by simpa [Nat.repr_inj] using h

/-- The check of the count of `_rcb_reuse.t.n`, on the object `x0`: the count is compared with `q`. The emitted check has
    `q = 1`; `q = 0` stands for a check that fails (`Header.lean`). -/
def reuseChkOps (q : Int := 1) : List MOp :=
  [MOp.load s!"k{1}" (MTy.i 32) s!"x{0}", MOp.const s!"k{2}" (MTy.i 32) q,
   MOp.icmp s!"k{3}" 0 (MTy.i 32) s!"k{1}" s!"k{2}"]

/-- **The emitted reuse with the count check** `_rcb_reuse.t.n(x0 = w, x1, …, xn)`: on a box, a
    fresh object; on an object of count `1`, the reuse in place; otherwise `pg_dec(w)` and a fresh
    object. -/
def reuseLitC (t n : Nat) : MFunc :=
  { name := mangle (nameStr (RCB.reuseName t n)), params := List.replicate (n + 1) MTy.ptr,
    ret := MTy.ptr,
    blocks := [
      { label := "entry", args := (List.range' 0 (n + 1)).map fun k => (s!"x{k}", MTy.ptr),
        ops := #[MOp.cast s!"v{n + 1}" "ptrtoint" MTy.ptr (MTy.i 64) s!"x{0}",
                 MOp.const s!"c{n + 2}" (MTy.i 64) 1,
                 MOp.binop s!"v{n + 3}" "and" (MTy.i 64) s!"v{n + 1}" s!"c{n + 2}",
                 MOp.icmp s!"v{n + 4}" 0 (MTy.i 64) s!"v{n + 3}" s!"c{n + 2}"],
        term := MTerm.condBr s!"v{n + 4}" "fresh" [] "chk" [] },
      { label := "chk", args := [], ops := reuseChkOps.toArray,
        term := MTerm.condBr s!"k{3}" "inplace" [] "decf" [] },
      { label := "inplace", args := [],
        ops := (reuseFill s!"x{0}" (n + 5) (n + 6) n (reuseHW t n)).toArray,
        term := MTerm.ret (s!"x{0}", MTy.ptr) },
      { label := "decf", args := [],
        ops := #[MOp.call s!"k{4}" MTy.ptr "pg_dec" [(s!"x{0}", MTy.ptr)]],
        term := MTerm.br "fresh" [] },
      { label := "fresh", args := [],
        ops := (MOp.const s!"c{2 * n + 6}" (MTy.i 64) (ctorBytes n 0 0 : Nat) ::
                MOp.call s!"o{2 * n + 7}" MTy.ptr "pg_alloc" [(s!"c{2 * n + 6}", MTy.i 64)] ::
                reuseFill s!"o{2 * n + 7}" (2 * n + 8) (2 * n + 9) n (reuseHW t n)).toArray,
        term := MTerm.ret (s!"o{2 * n + 7}", MTy.ptr) }] }

/-- **The check on a count of `1`**: true. -/
theorem reuse_chk {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (regs : Regs) {a : Nat} (ha : a < 2 ^ 64) (h0 : a ≠ 0)
    (hx0 : regs s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat a⟩))) (m : MemoryState)
    (hs : ScalarAt m a 4 1) :
    ∃ regsK, execOps T call reuseChkOps (regs, ({ m with depth := m.depth + 1 } : MemoryState)) =
        .ok (regsK, { m with depth := m.depth + 1 }) ∧ regsK s!"k{3}" = some (.int 1 (.val 1#1)) ∧
      ∀ s, (∀ i : Nat, s ≠ s!"k{i}") → regsK s = regs s := by
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 by omega)
  have hL := load_depth_i32' hT (a := ⟨UInt64.ofNat a⟩) (m := m) (w := 1)
    (by rw [hP]; exact h0) (by rw [hP]; exact hs)
  have e21 : s!"k{2}" ≠ s!"k{1}" := k_ne_k (by decide)
  have e12 : s!"k{1}" ≠ s!"k{2}" := k_ne_k (by decide)
  have hv : LLVM.Int.icmp (LLVM.Int.val (BitVec.ofNat 32 1)) (LLVM.Int.val (BitVec.ofInt 32 1))
      LLVM.IntPred.eq = LLVM.Int.val 1#1 := by decide
  have hpr : LLVM.IntPred.fromNat 0 = some LLVM.IntPred.eq := rfl
  simp only [reuseChkOps, execOps_cons, execOp, hx0, hL, Interp.bind_ok, Interp.pure_eq,
    Regs.int, Regs.set_same, Regs.set_other _ _ e12, hpr]
  refine ⟨_, rfl, by simp only [Regs.set_same]; rw [hv], fun s hs' => ?_⟩
  rw [Regs.set_other _ _ (hs' 3), Regs.set_other _ _ (hs' 2), Regs.set_other _ _ (hs' 1)]

/-- **The emitted reuse with the count check, on an object of count `1`**, for every tag and
    number of fields: the run is the header store followed by the field stores (those of
    `reuseLit_inplace`). -/
theorem reuseLitC_inplace {sg : IntegerType.Signedness}
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) (t n : Nat) {a : Nat} (ys : List Pointer)
    (hn : ys.length = n) (ha : a + 8 + 8 * n < 2 ^ 64) (heven : a % 2 = 0) (h0 : a ≠ 0)
    (m : MemoryState) (f : Nat) (hs : ScalarAt m a 4 1) :
    runFuncCFG T call (f + 3) (reuseLitC t n)
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) :: ys.map fun q => .addr (.val q)).toArray) m =
      ((({ m with depth := m.depth + 1 } : MemoryState).llvmStore (ptrAt a)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0))))) >>= fun m₁ =>
        storeWords m₁ (a + 8) ys).map fun m' =>
        (m'.popFrame m.depth, #[.addr (.val ⟨UInt64.ofNat a⟩)])) := by
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 by omega)
  let vs : List RuntimeValue := RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) :: ys.map fun q => .addr (.val q)
  have hlen : vs.length = n + 1 := by simp [vs, hn]
  obtain ⟨regs, hb, hget, -⟩ := bindArgs_xs vs 0
  rw [hlen] at hb
  have hx0 : regs s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat a⟩)) := by
    have := hget 0 (by omega); simpa [vs] using this
  have hxs : ∀ i (h : i < ys.length), regs s!"x{i + 1}" = some (.addr (.val ys[i])) := by
    intro i h
    have := hget (i + 1) (by omega)
    simp only [Nat.zero_add] at this
    rw [this]; simp [vs]
  simp only [runFuncCFG, reuseLitC]
  rw [hb]
  obtain ⟨regsE, hE, hv4, hkeepE⟩ := reuse_entry (T := T) (call := call) n regs heven (by omega) hx0
    { m with depth := m.depth + 1 }
  have hxE : regsE s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat a⟩)) := by
    rw [hkeepE _ (fun i => Ne.symm (v_ne_x _ _)) (fun i => Ne.symm (c_ne_x _ _))]; exact hx0
  obtain ⟨regsK, hK, hk3, hkeepK⟩ := reuse_chk (call := call) hT regsE (by omega) h0 hxE m hs
  have hxK : regsK s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat a⟩)) := by
    rw [hkeepK _ (fun i => Ne.symm (k_ne_x _ _))]; exact hxE
  have h01 : ((0#1 : BitVec 1) = 1) = False := by decide
  have h11 : ((1#1 : BitVec 1) = 1) = True := by decide
  simp only [runFrom, hE, Interp.bind_ok, hv4, h01, ite_false, blockOf, List.find?, String.reduceBEq,
    List.mapM_nil, bindInto, Option.pure_def, hK, hk3, h11, ite_true,
    reuseFill, execOps_cons, execOp]
  let regs1 := regsK.set s!"c{n + 5}" (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0)))))
  have hx1 : regs1 s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat a⟩)) := by
    simp only [regs1]; rw [Regs.set_other _ _ (Ne.symm (c_ne_x _ _))]; exact hxK
  have hW : BitVec.ofInt 64 (reuseHW t n) = BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0)) :=
    BitVec.ofInt_natCast _ _
  have hxs1 : ∀ i (h : i < ys.length), 0 ≤ i → regs1 s!"x{i + 1}" = some (.addr (.val ys[i])) := by
    intro i h _
    simp only [regs1]; rw [Regs.set_other _ _ (Ne.symm (c_ne_x _ _))]
    rw [hkeepK _ (fun i => Ne.symm (k_ne_x _ _)),
      hkeepE _ (fun i => Ne.symm (v_ne_x _ _)) (fun i => Ne.symm (c_ne_x _ _))]; exact hxs i h
  obtain ⟨regs', hkeep, hrun⟩ := reuse_loop (T := T) (call := call) s!"x{0}" (n + 6) a ys n 0 regs1
    (by omega) (by omega) hx1 (fun i => Ne.symm (a_ne_x _ _)) hxs1
  have hx' : regs' s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat a⟩)) := by
    rw [hkeep _ (fun i => Ne.symm (a_ne_x _ _))]; exact hx1
  have hys : (ys.drop 0).take n = ys := by rw [List.drop_zero, ← hn, List.take_length]
  have hpa : ptrAt a = ⟨UInt64.ofNat a⟩ := rfl
  rw [Regs.set_same, Regs.set_other _ _ (Ne.symm (c_ne_x _ _)), hxK]
  simp only [hW, ← hpa]
  cases h1 : ({ m with depth := m.depth + 1 } : MemoryState).llvmStore (ptrAt a)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0))))) with
  | ok m₁ =>
    have := hrun m₁
    rw [hys, Nat.mul_zero, Nat.add_zero] at this
    simp only [Interp.bind_ok, Interp.pure_eq]
    rw [this]
    cases h2 : storeWords m₁ (a + 8) ys with
    | ok m' => simp only [Interp.map_ok, Interp.bind_ok, hx', hpa]
    | ub o => simp only [Interp.map_ub, Interp.bind_ub]
    | fail o => simp only [Interp.map_fail, Interp.bind_fail]
  | ub o => simp only [Interp.map_ub, Interp.bind_ub]
  | fail o => simp only [Interp.map_fail, Interp.bind_fail]

/-- **The emitted reuse with the count check, in place, as a step of the invariant.** On the owned-only
    invariant with a token at `a` (related on the view to `tokVal n`, held by the running code,
    count `1`) and the new fields `ys` related to `vs`, the run returns `a`; after it the counted
    heap has the new object, its value is related on a new view, and the new view is related to
    the start view `M` by `ExtendsV R (L ++ T)`. -/
theorem reuseLitC_spec_inplace {sg : IntegerType.Signedness}
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {R : RtCtx} [NoKinds R] {U G : List CEnt}
    {m M m₀ : MemoryState} {D : List Nat} {L Tl : List Nat} {a n : Nat} {ci : CtorInfo}
    {vs : List IVal} {ys : List Pointer} (f : Nat)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hext : Extends M m₀)
    (hh : CHeap U m G (a :: (ys.map (·.address.toNat) ++ (L ++ Tl))))
    (hcl : CClosed G (a :: (ys.map (·.address.toNat) ++ (L ++ Tl))))
    (hn : 0 < n) (htok : RObj R m₀ (tokVal n) a)
    (h1 : refs G (a :: (ys.map (·.address.toNat) ++ (L ++ Tl))) a = 1)
    (hci : ci.cidx < 245) (hyn : ys.length = n) (hcn : ci.size = n) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) (hvl : vs.length = ys.length) (hrc : RCVals vs)
    (hrel : ∀ k (h1 : k < vs.length) (h2 : k < ys.length), RObj R m₀ vs[k] ys[k].address.toNat) :
    OkOrFail (runFuncCFG T call (f + 3) (reuseLitC ci.cidx n)
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) :: ys.map fun q => .addr (.val q)).toArray) m)
      fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat a⟩)] ∧ ∃ (m₃ m₀' : MemoryState) (U' G' : List CEnt),
        r.1 = m₃.popFrame m.depth ∧ CountViewD (U'.map CEnt.a) D m₀' m₃ ∧ HeapInv m₀' ∧
        CHeap U' m₃ G' (a :: (L ++ Tl)) ∧ CClosed G' (a :: (L ++ Tl)) ∧
        RObj R m₀' (.ctor ci vs []) a ∧ ExtendsV R (L ++ Tl) M m₀' ∧
        total G' (a :: (L ++ Tl)) ≤ total G (a :: (ys.map (·.address.toNat) ++ (L ++ Tl))) := by
  obtain ⟨g, hgG, rfl, hc, hws, hsz, -⟩ := token_shape hv hh hcl hn List.mem_cons_self htok
  have hlt := hc.lt
  have hs : ScalarAt m g.a 4 1 := by
    have := hc.count; rw [h1] at this
    exact hc.obj.scalarAt (by omega) (by have := hc.size; omega) this
  have ha : g.a + 8 + 8 * n < 2 ^ 64 := by
    obtain ⟨o, -, -, -, hb, hs', hlt'⟩ := hc.obj; omega
  rw [reuseLitC_inplace hT ci.cidx n ys hyn ha hc.even hc.ne0 m f hs]
  let m' : MemoryState := { m with depth := m.depth + 1 }
  have hv' : CountViewD (U.map CEnt.a) D m₀ m' := hv.depth _
  have hh' : CHeap U m' G (g.a :: (ys.map (·.address.toNat) ++ (L ++ Tl))) :=
    hh.frame (DFrame.depth [] m _) (by simp) (by simp)
  obtain ⟨o, hoi, hl, -, hob, hos, holt⟩ := hc.obj
  have hlive : ∀ b k, g.a ≤ b → b + k ≤ g.a + 8 + 8 * ys.length → LiveHolds m' b k :=
    fun b k h1' h2' => ⟨o, Array.mem_of_getElem? hoi, hl, by omega, by omega, by omega⟩
  cases h1s : m'.llvmStore (ptrAt g.a)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx n (ctorBytes n 0 0))))) with
  | ok m₁ =>
    simp only [Interp.bind_ok]
    obtain ⟨ho1, -, -, -⟩ := MemoryState.llvmStore_objects h1s
    cases h2s : storeWords m₁ (g.a + 8) ys with
    | ok m₂ =>
      have h1s' : m'.llvmStore (ptrAt g.a) (.int 64 (.val (BitVec.ofNat 64
          (RC.initWord ci.cidx ys.length (ctorBytes ys.length 0 0))))) = .ok m₁ := by
        rw [hyn]; exact h1s
      obtain ⟨m₀', U', G', hv'', hinv', hch, hcl', hrv, hext', htot⟩ :=
        reuse_token_step hv' hinv hext hh' hcl hn htok h1 hci hyn hcn hus hss hvl hrc hrel h1s' h2s
      exact .inr ⟨_, rfl, rfl, m₂, m₀', U', G', rfl, hv'', hinv', hch, hcl', hrv, hext', htot⟩
    | ub o' =>
      exfalso
      have hlv : LiveHolds m₁ (g.a + 8) (8 * ys.length) := by
        obtain ⟨o', ho', hl', hb1, hb2, hb3⟩ := hlive (g.a + 8) (8 * ys.length) (by omega) (by omega)
        exact ⟨o', by rw [ho1]; exact ho', hl', hb1, hb2, hb3⟩
      obtain ⟨m₃, hm₃⟩ := storeWords_ok ys m₁ (g.a + 8) hlv (by omega)
      rw [hm₃] at h2s; cases h2s
    | fail o' => exact .inl ⟨o', rfl⟩
  | ub o' =>
    exfalso
    obtain ⟨m₁, hm₁⟩ := llvmStore_int_ok (w := 64) (.inr (.inr (.inr rfl)))
      (hlive g.a 8 (Nat.le_refl _) (by omega)) hc.ne0
      (BitVec.ofNat 64 (RC.initWord ci.cidx n (ctorBytes n 0 0)))
    rw [hm₁] at h1s; cases h1s
  | fail o' => exact .inl ⟨o', rfl⟩

/-- **The emitted reuse with the count check on a box**: as `reuseLit_freshRun`. -/
theorem reuseLitC_freshRun (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (t n : Nat)
    {w : Nat} (ys : List Pointer) (hn : ys.length = n) (hn256 : n < 256) (hodd : w % 2 = 1)
    (hw : w < 2 ^ 64) (m : MemoryState) (f : Nat) :
    runFuncCFG T call (f + 2) (reuseLitC t n)
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat w⟩) :: ys.map fun q => .addr (.val q)).toArray) m =
      (do
        let (m₁, P) ← ({ m with depth := m.depth + 1 } : MemoryState).alloc
          (UInt64.ofNat (ctorBytes n 0 0)) none
        let m₂ ← m₁.llvmStore (ptrAt P.address.toNat)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0)))))
        let m₃ ← storeWords m₂ (P.address.toNat + 8) ys
        return (m₃.popFrame m.depth, #[RuntimeValue.addr (.val P)])) := by
  let vs : List RuntimeValue := RuntimeValue.addr (.val ⟨UInt64.ofNat w⟩) :: ys.map fun q => .addr (.val q)
  have hlen : vs.length = n + 1 := by simp [vs, hn]
  obtain ⟨regs, hb, hget, -⟩ := bindArgs_xs vs 0
  rw [hlen] at hb
  have hx0 : regs s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat w⟩)) := by
    have := hget 0 (by omega); simpa [vs] using this
  have hxs : ∀ i (h : i < ys.length), regs s!"x{i + 1}" = some (.addr (.val ys[i])) := by
    intro i h
    have := hget (i + 1) (by omega)
    simp only [Nat.zero_add] at this
    rw [this]; simp [vs]
  simp only [runFuncCFG, reuseLitC]
  rw [hb]
  obtain ⟨regsE, hE, hv4, hkeepE⟩ := reuse_entry_odd (T := T) (call := call) n regs hodd hw hx0
    { m with depth := m.depth + 1 }
  have h11 : ((1#1 : BitVec 1) = 1) = True := by decide
  simp only [runFrom, hE, Interp.bind_ok, hv4, h11, ite_true, blockOf, List.find?, String.reduceBEq,
    List.mapM_nil, bindInto, reuseFill, execOps_cons, execOp, Option.pure_def, Regs.set_same,
    List.mapM_cons, Option.bind_eq_bind, Option.bind_some, hcall]
  have hB : BitVec.ofInt 64 ((ctorBytes n 0 0 : Nat) : Int) = BitVec.ofNat 64 (ctorBytes n 0 0) :=
    BitVec.ofInt_natCast _ _
  simp only [hB, pgAlloc]
  have hU : ({ toBitVec := BitVec.ofNat 64 (ctorBytes n 0 0) } : UInt64) = UInt64.ofNat (ctorBytes n 0 0) :=
    rfl
  have hW : BitVec.ofInt 64 (reuseHW t n) = BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0)) :=
    BitVec.ofInt_natCast _ _
  rw [hU]
  cases ha : ({ m with depth := m.depth + 1 } : MemoryState).alloc (UInt64.ofNat (ctorBytes n 0 0)) none with
  | ok r =>
    obtain ⟨m₁, P⟩ := r
    have hPP : (⟨UInt64.ofNat P.address.toNat⟩ : Pointer) = P := by
      cases P; simp
    let regs2 := (regsE.set s!"c{2 * n + 6}" (.int 64 (.val (BitVec.ofNat 64 (ctorBytes n 0 0))))).set
      s!"o{2 * n + 7}" (.addr (.val P))
    let regs3 := regs2.set s!"c{2 * n + 8}" (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0)))))
    have ho3 : regs3 s!"o{2 * n + 7}" = some (.addr (.val ⟨UInt64.ofNat P.address.toNat⟩)) := by
      simp only [regs3, regs2]; rw [Regs.set_other _ _ (Ne.symm (c_ne_o _ _)), Regs.set_same, hPP]
    have hxs3 : ∀ i (h : i < ys.length), 0 ≤ i → regs3 s!"x{i + 1}" = some (.addr (.val ys[i])) := by
      intro i h _
      simp only [regs3, regs2]
      rw [Regs.set_other _ _ (Ne.symm (c_ne_x _ _)), Regs.set_other _ _ (Ne.symm (o_ne_x _ _)),
        Regs.set_other _ _ (Ne.symm (c_ne_x _ _)),
        hkeepE _ (fun i => Ne.symm (v_ne_x _ _)) (fun i => Ne.symm (c_ne_x _ _))]
      exact hxs i h
    have hPlt := (alloc_ok ha).2.1
    have hbn : (UInt64.ofNat (ctorBytes n 0 0)).toNat = ctorBytes n 0 0 :=
      UInt64.toNat_ofNat_of_lt' (by simp only [ctorBytes]; have : UInt64.size = 2 ^ 64 := rfl; omega)
    rw [hbn] at hPlt
    have hcb : ctorBytes n 0 0 = 8 + 8 * n := by simp [ctorBytes]
    obtain ⟨regs', hkeep, hrun⟩ := reuse_loop (T := T) (call := call) s!"o{2 * n + 7}" (2 * n + 9)
      P.address.toNat ys n 0 regs3 (by omega) (by omega) ho3 (fun i => o_ne_a _ _) hxs3
    have ho' : regs' s!"o{2 * n + 7}" = some (.addr (.val P)) := by
      rw [hkeep _ (fun i => o_ne_a _ _), ho3, hPP]
    have hys : (ys.drop 0).take n = ys := by rw [List.drop_zero, ← hn, List.take_length]
    simp only [Interp.bind_ok, Interp.pure_eq, execOps_cons, execOp,
      Regs.set_same, hW]
    rw [Regs.set_other _ _ (Ne.symm (c_ne_o _ _)), Regs.set_same]
    have hpP : ptrAt P.address.toNat = P := hPP
    rw [hpP]
    cases h1 : m₁.llvmStore P
        (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0))))) with
    | ok m₂ =>
      have := hrun m₂
      rw [hys, Nat.mul_zero, Nat.add_zero] at this
      simp only [h1, Interp.bind_ok]
      rw [this]
      cases h2 : storeWords m₂ (P.address.toNat + 8) ys with
      | ok m₃ => simp only [Interp.map_ok, Interp.bind_ok, ho']
      | ub o => simp only [Interp.map_ub, Interp.bind_ub]
      | fail o => simp only [Interp.map_fail, Interp.bind_fail]
    | ub o => simp only [h1, Interp.bind_ub]
    | fail o => simp only [h1, Interp.bind_fail]
  | ub o => simp only [Interp.bind_ub]
  | fail o => simp only [Interp.bind_fail]

/-! ## The fresh object of the reuse on the view -/

/-- `CountViewD` depends on the memory through its objects, global symbols and bytes. -/
theorem CountViewD.congr_mem {C D : List Nat} {m₀ m m' : MemoryState} (hv : CountViewD C D m₀ m)
    (ho : m'.objects = m.objects) (hg : m'.globals = m.globals)
    (hb : ∀ b, b < 2 ^ 64 → m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)) :
    CountViewD C D m₀ m' :=
  ⟨by rw [ho]; exact hv.size, fun i hi => by rw [ho]; exact hv.objects i hi,
    by rw [hg]; exact hv.globals, fun b hb' hC => by rw [hb b hb']; exact hv.bytes b hb' hC⟩

/-- **The view of a fresh object of the reuse**: the allocation, the counted header and the fields
    written on the memory (the fresh path of `_rcb_reuse`) are, on the view, the persistent
    allocation of the owned-only constructor rule (`allocCtor`): the view extends, holds the new
    constructor value, and is a view of the memory with the new object counted. -/
theorem fresh_view {R : RtCtx} {C D : List Nat} {m₀ m m₁ m₂ m₃ : MemoryState} {P : Pointer}
    {ci : CtorInfo} {vs : List IVal} {ys : List Pointer}
    (hv : CountViewD C D m₀ m) (hinv : HeapInv m₀) (hci : ci.cidx < 245) (hn : ys.length = ci.size)
    (hn256 : ci.size < 256) (hus : ci.usize = 0) (hss : ci.ssize = 0)
    (hvl : vs.length = ci.size)
    (hrel : ∀ k (h1 : k < vs.length) (h2 : k < ys.length), RObj R m₀ vs[k] ys[k].address.toNat)
    (ha : m.alloc (UInt64.ofNat (ctorBytes ys.length 0 0)) none = .ok (m₁, P))
    (h1 : m₁.llvmStore (ptrAt P.address.toNat)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx ys.length (ctorBytes ys.length 0 0))))) =
        .ok m₂)
    (h2 : storeWords m₂ (P.address.toNat + 8) ys = .ok m₃) (hpos : 0 < ci.size)
    (hpl : CtorPlain R ci := by exact NoKinds.plain _) :
    ∃ m₀', CountViewD (P.address.toNat :: C) (D.filter (· < m₀.objects.size)) m₀' m₃ ∧
      Extends m₀ m₀' ∧ HeapInv m₀' ∧ RObj R m₀' (.ctor ci vs []) P.address.toNat := by
  have hcb : ctorBytes ci.size ci.usize ci.ssize = ctorBytes ys.length 0 0 := by rw [hus, hss, hn]
  have hcb8 : ctorBytes ys.length 0 0 = 8 + 8 * ys.length := by simp [ctorBytes]
  obtain ⟨hm1, hPlt, -, -, h64k⟩ := alloc_ok ha
  have hbn : (UInt64.ofNat (ctorBytes ys.length 0 0)).toNat = ctorBytes ys.length 0 0 :=
    UInt64.toNat_ofNat_of_lt' (by rw [hcb8]; have : UInt64.size = 2 ^ 64 := rfl; omega)
  rw [hbn] at hPlt hm1
  have hPP : ptrAt P.address.toNat = P := by cases P; simp [ptrAt]
  have hlive1 : ∀ b k, P.address.toNat ≤ b → b + k ≤ P.address.toNat + ctorBytes ys.length 0 0 →
      LiveHolds m₁ b k := fun b k hb1 hb2 => by
    rw [hm1]; exact ⟨_, Array.mem_push_self, rfl, hb1, hb2, hPlt⟩
  -- the persistent allocation on the memory
  obtain ⟨mh, hsh⟩ := llvmStore_int_ok (w := 64) (.inr (.inr (.inr rfl)))
    (hlive1 P.address.toNat 8 (Nat.le_refl _) (by omega)) (by omega)
    (BitVec.ofNat 64 (headerWord ci.cidx ci.size))
  obtain ⟨hoh, hgh, -, -⟩ := MemoryState.llvmStore_objects hsh
  have hlvh : LiveHolds mh (P.address.toNat + 8) (8 * ys.length) := by
    obtain ⟨o', ho', hl', hb1, hb2, hb3⟩ := hlive1 (P.address.toNat + 8) (8 * ys.length)
      (by omega) (by omega)
    exact ⟨o', by rw [hoh]; exact ho', hl', hb1, hb2, hb3⟩
  obtain ⟨mw, hsw⟩ := storeWords_ok ys mh (P.address.toNat + 8) hlvh (by omega)
  have hac : allocCtor m ci ys = .ok (mw, P) := by
    simp only [allocCtor, hcb, ha, Interp.bind_ok]
    rw [← hPP, hsh]
    simp only [Interp.bind_ok, ctorObjOff, Nat.mul_zero, Nat.add_zero]
    rw [hPP, hsw]; rfl
  -- the view
  obtain ⟨m₀', hac₀, hv', -⟩ := allocCtor_view (m₀ := { m₀ with heapLimit := m.heapLimit })
    ⟨hv.size, hv.objects, hv.globals, hv.bytes⟩ rfl hac (by rw [hn]) (by rw [hcb, hcb8]; omega)
  have hext0 : Extends m₀ ({ m₀ with heapLimit := m.heapLimit } : MemoryState) :=
    ⟨fun _ _ h _ => h, fun _ _ => rfl, fun _ _ h => h, rfl⟩
  obtain ⟨hext, hinv', hrv⟩ := alloc_ctor_spec (R := R)
    (m := { m₀ with heapLimit := m.heapLimit }) hinv (by omega) hn256 (by rw [hcb, hcb8]; omega)
    hvl hn (fun k h1 h2 => RObj_mono_ext hext0 _ _ (hrel k h1 h2)) hac₀
    (ctorHasFields_of_pos hpos) hpl
  obtain ⟨-, -, -, -, -, hhdr₀, -, -, -, -⟩ := allocCtor_facts hac₀ hn (by omega) hn256
    (by rw [hcb, hcb8]; omega) hus hss
  -- the counted header written on the persistent allocation: `CountViewD.init`
  obtain ⟨hoW, hgW, houtW, hfldW⟩ := storeWords_spec ys hsw (by omega)
  obtain ⟨mi, hsi⟩ := llvmStore_int_ok (w := 64) (.inr (.inr (.inr rfl)))
    (by
      obtain ⟨o', ho', hl', hb1, hb2, hb3⟩ := hlive1 P.address.toNat 8 (Nat.le_refl _) (by omega)
      exact ⟨o', by rw [hoW, hoh]; exact ho', hl', hb1, hb2, hb3⟩) (by omega)
    (BitVec.ofNat 64 (RC.initWord ci.cidx ci.size (ctorBytes ys.length 0 0)))
  have hv'' := hv'.init (c := P.address.toNat) (by omega : ci.cidx < 256) hn256 (by omega) hhdr₀ hsi
  -- the two orders of the writes give the same memory
  obtain ⟨ho1, hg1, -, -⟩ := MemoryState.llvmStore_objects h1
  obtain ⟨ho2, hg2, hout2, hfld2⟩ := storeWords_spec ys h2 (by omega)
  obtain ⟨hoI, hgI, -, -⟩ := MemoryState.llvmStore_objects hsi
  have hWi := initWord_lt (s := ctorBytes ys.length 0 0) (by omega : ci.cidx < 256) hn256
  have hpa : (ptrAt P.address.toNat).address.toNat = P.address.toNat := ptrAt_address (by omega)
  refine ⟨m₀', hv''.congr_mem (by rw [ho2, ho1, hoI, hoW, hoh]) (by rw [hg2, hg1, hgI, hgW, hgh])
    (fun b hb => ?_), hext0.trans hext, hinv', hrv⟩
  by_cases hr1 : P.address.toNat ≤ b ∧ b < P.address.toNat + 8
  · have e1 := llvmStore_int_bytes' (j := b - P.address.toNat) (w := 64) (by simp)
      (by rw [hn] at hWi ⊢; exact hWi) (by omega) h1 (by omega)
    have e2 := llvmStore_int_bytes' (j := b - P.address.toNat) (w := 64) (by simp) hWi (by omega)
      hsi (by omega)
    rw [show P.address.toNat + (b - P.address.toNat) = b by omega] at e1 e2
    rw [hout2 b hb (by omega), e1, e2, hn]
  · by_cases hr2 : P.address.toNat + 8 ≤ b ∧ b < P.address.toNat + 8 + 8 * ys.length
    · obtain ⟨k, j, hk, hj, rfl⟩ : ∃ k j, k < ys.length ∧ j < 8 ∧
          b = P.address.toNat + 8 + 8 * k + j :=
        ⟨(b - (P.address.toNat + 8)) / 8, (b - (P.address.toNat + 8)) % 8, by omega, by omega,
          by omega⟩
      rw [hfld2 k hk j hj, llvmStore_byte_other hsi hb (by rw [hpa]; simp [storeBytes]; omega)
        (by rw [hpa]; simp [storeBytes]; omega), hfldW k hk j hj]
    · rw [hout2 b hb (by omega), llvmStore_byte_other h1 hb (by rw [hpa]; simp [storeBytes]; omega)
        (by rw [hpa]; simp [storeBytes]; omega),
        llvmStore_byte_other hsi hb (by rw [hpa]; simp [storeBytes]; omega)
          (by rw [hpa]; simp [storeBytes]; omega), houtW b hb (by omega),
        llvmStore_byte_other hsh hb (by rw [hpa]; simp [storeBytes]; omega)
          (by rw [hpa]; simp [storeBytes]; omega)]

/-- **The checked reuse on a box, as a step of the invariant**: a new object with the fields `ys`
    joins the counted heap and the universe, its value is related on a view that extends the
    view before, so the start view `M` is related to it by `ExtendsV R (L ++ T)`. -/
theorem reuseLitC_spec_fresh (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {U G : List CEnt} {m M m₀ : MemoryState} {D : List Nat} {L Tl : List Nat}
    {w n : Nat} {ci : CtorInfo} {vs : List IVal} {ys : List Pointer} (f : Nat)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hext : Extends M m₀)
    (hh : CHeap U m G (w :: (ys.map (·.address.toNat) ++ (L ++ Tl))))
    (hcl : CClosed G (w :: (ys.map (·.address.toNat) ++ (L ++ Tl))))
    (hodd : w % 2 = 1) (hw : w < 2 ^ 64)
    (hci : ci.cidx < 245) (hyn : ys.length = n) (hcn : ci.size = n) (hn256 : n < 256)
    (hus : ci.usize = 0) (hss : ci.ssize = 0) (hvl : vs.length = ys.length)
    (hrel : ∀ k (h1 : k < vs.length) (h2 : k < ys.length), RObj R m₀ vs[k] ys[k].address.toNat)
    (hn : 0 < n) :
    OkOrFail (runFuncCFG T call (f + 2) (reuseLitC ci.cidx n)
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat w⟩) :: ys.map fun q => .addr (.val q)).toArray) m)
      fun r => ∃ (m₃ m₀' : MemoryState) (e : CEnt) (D' : List Nat), r.1 = m₃.popFrame m.depth ∧
        r.2 = #[.addr (.val ⟨UInt64.ofNat e.a⟩)] ∧ e.a < 2 ^ 64 ∧
        CountViewD ((e :: U).map CEnt.a) D' m₀' m₃ ∧ HeapInv m₀' ∧
        CHeap (e :: U) m₃ (e :: G) (e.a :: (L ++ Tl)) ∧ CClosed (e :: G) (e.a :: (L ++ Tl)) ∧
        total (e :: G) (e.a :: (L ++ Tl)) = total G (ys.map (·.address.toNat) ++ (L ++ Tl)) + 1 ∧
        RObj R m₀' (.ctor ci vs []) e.a ∧ ExtendsV R (L ++ Tl) M m₀' := by
  rw [reuseLitC_freshRun hcall ci.cidx n ys hyn hn256 hodd hw m f]
  have hh0 : CHeap U m G (ys.map (·.address.toNat) ++ (L ++ Tl)) :=
    CHeap.drop_odd [w] (by simpa using hodd) hh
  have hcl0 : CClosed G (ys.map (·.address.toNat) ++ (L ++ Tl)) :=
    CClosed.drop (L := [w]) hcl
  have hd : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G
      (ys.map (·.address.toNat) ++ (L ++ Tl)) := hh0.frame (DFrame.depth [] m _) (by simp) (by simp)
  have hvd : CountViewD (U.map CEnt.a) D m₀ ({ m with depth := m.depth + 1 } : MemoryState) :=
    hv.depth _
  have hcb : ctorBytes ys.length 0 0 = 8 + 8 * ys.length := by simp [ctorBytes]
  rw [← hyn]
  cases ha : ({ m with depth := m.depth + 1 } : MemoryState).alloc
      (UInt64.ofNat (ctorBytes ys.length 0 0)) none with
  | ok r =>
    obtain ⟨m₁, P⟩ := r
    have hPP : (⟨UInt64.ofNat P.address.toNat⟩ : Pointer) = P := by cases P; simp
    obtain ⟨hm1, hPlt, -, h16, h64k⟩ := alloc_ok ha
    have hbn : (UInt64.ofNat (ctorBytes ys.length 0 0)).toNat = ctorBytes ys.length 0 0 :=
      UInt64.toNat_ofNat_of_lt' (by rw [hcb]; have : UInt64.size = 2 ^ 64 := rfl; omega)
    rw [hbn] at hPlt hm1
    have hlive1 : ∀ b k, P.address.toNat ≤ b → b + k ≤ P.address.toNat + ctorBytes ys.length 0 0 →
        LiveHolds m₁ b k := fun b k hb1 hb2 => by
      rw [hm1]
      exact ⟨_, Array.mem_push_self, rfl, hb1, hb2, hPlt⟩
    simp only [Interp.bind_ok]
    cases h1 : m₁.llvmStore (ptrAt P.address.toNat)
        (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx ys.length (ctorBytes ys.length 0 0))))) with
    | ok m₂ =>
      simp only [Interp.bind_ok]
      obtain ⟨ho1, -, -, -⟩ := MemoryState.llvmStore_objects h1
      cases h2 : storeWords m₂ (P.address.toNat + 8) ys with
      | ok m₃ =>
        obtain ⟨hN, hc⟩ := freshInit_facts ha hci (by omega) h1 h2
        obtain ⟨hch, hcl', htot⟩ := CHeap.alloc hd hcl0 hN rfl hc
        obtain ⟨m₀', hv', hext', hinv', hrv⟩ := fresh_view hvd hinv hci (by omega) (by omega) hus hss
          (by omega) hrel ha h1 h2 (by omega)
        refine .inr ⟨_, rfl, m₃, m₀', _, D.filter (· < m₀.objects.size), rfl, by simp only [hPP],
          by simp; omega, ?_, hinv',
          hch, hcl', htot, hrv, (hext.trans hext').toV R _⟩
        simpa using hv'
      | ub o =>
        exfalso
        have hlv : LiveHolds m₂ (P.address.toNat + 8) (8 * ys.length) := by
          obtain ⟨o', ho', hl', hb1, hb2, hb3⟩ := hlive1 (P.address.toNat + 8) (8 * ys.length)
            (by omega) (by omega)
          exact ⟨o', by rw [ho1]; exact ho', hl', hb1, hb2, hb3⟩
        obtain ⟨m₃, hm₃⟩ := storeWords_ok ys m₂ (P.address.toNat + 8) hlv (by omega)
        rw [hm₃] at h2; cases h2
      | fail o => exact .inl ⟨o, rfl⟩
    | ub o =>
      exfalso
      obtain ⟨m₂, hm₂⟩ := llvmStore_int_ok (w := 64) (.inr (.inr (.inr rfl)))
        (hlive1 P.address.toNat 8 (Nat.le_refl _) (by omega)) (by omega)
        (BitVec.ofNat 64 (RC.initWord ci.cidx ys.length (ctorBytes ys.length 0 0)))
      rw [hm₂] at h1; cases h1
    | fail o => exact .inl ⟨o, rfl⟩
  | ub o =>
    exfalso
    unfold MemoryState.alloc at ha
    dsimp only at ha
    split at ha <;> cases ha
  | fail o => exact .inl ⟨o, rfl⟩

/-- The ops of the fresh path of `_rcb_reuse.t.n`. -/
def freshOps (t n : Nat) : List MOp :=
  MOp.const s!"c{2 * n + 6}" (MTy.i 64) (ctorBytes n 0 0 : Nat) ::
    MOp.call s!"o{2 * n + 7}" MTy.ptr "pg_alloc" [(s!"c{2 * n + 6}", MTy.i 64)] ::
    reuseFill s!"o{2 * n + 7}" (2 * n + 8) (2 * n + 9) n (reuseHW t n)

/-- **The fresh block of the emitted reuse**, from any registers holding the fields: the
    allocation, the counted header and the fields. -/
theorem fresh_block (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (t n : Nat)
    (ys : List Pointer) (hn : ys.length = n) (hn256 : n < 256) (R0 : Regs)
    (hxs : ∀ i (h : i < ys.length), R0 s!"x{i + 1}" = some (.addr (.val ys[i])))
    (m : MemoryState) (bs : List MBlock) (F : Nat) :
    runFrom T call bs (F + 1) (freshOps t n) (.ret (s!"o{2 * n + 7}", MTy.ptr)) R0 m =
      (do
        let (m₁, P) ← m.alloc (UInt64.ofNat (ctorBytes n 0 0)) none
        let m₂ ← m₁.llvmStore (ptrAt P.address.toNat)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0)))))
        let m₃ ← storeWords m₂ (P.address.toNat + 8) ys
        return (RuntimeValue.addr (.val P), m₃)) := by
  simp only [runFrom, freshOps, reuseFill, execOps_cons, execOp, Option.pure_def, Regs.set_same,
    Interp.bind_ok,
    List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some, hcall]
  have hB : BitVec.ofInt 64 ((ctorBytes n 0 0 : Nat) : Int) = BitVec.ofNat 64 (ctorBytes n 0 0) :=
    BitVec.ofInt_natCast _ _
  simp only [hB, pgAlloc]
  have hU : ({ toBitVec := BitVec.ofNat 64 (ctorBytes n 0 0) } : UInt64) = UInt64.ofNat (ctorBytes n 0 0) :=
    rfl
  have hW : BitVec.ofInt 64 (reuseHW t n) = BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0)) :=
    BitVec.ofInt_natCast _ _
  rw [hU]
  cases ha : m.alloc (UInt64.ofNat (ctorBytes n 0 0)) none with
  | ok r =>
    obtain ⟨m₁, P⟩ := r
    have hPP : (⟨UInt64.ofNat P.address.toNat⟩ : Pointer) = P := by
      cases P; simp
    let regs2 := (R0.set s!"c{2 * n + 6}" (.int 64 (.val (BitVec.ofNat 64 (ctorBytes n 0 0))))).set
      s!"o{2 * n + 7}" (.addr (.val P))
    let regs3 := regs2.set s!"c{2 * n + 8}" (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0)))))
    have ho3 : regs3 s!"o{2 * n + 7}" = some (.addr (.val ⟨UInt64.ofNat P.address.toNat⟩)) := by
      simp only [regs3, regs2]; rw [Regs.set_other _ _ (Ne.symm (c_ne_o _ _)), Regs.set_same, hPP]
    have hxs3 : ∀ i (h : i < ys.length), 0 ≤ i → regs3 s!"x{i + 1}" = some (.addr (.val ys[i])) := by
      intro i h _
      simp only [regs3, regs2]
      rw [Regs.set_other _ _ (Ne.symm (c_ne_x _ _)), Regs.set_other _ _ (Ne.symm (o_ne_x _ _)),
        Regs.set_other _ _ (Ne.symm (c_ne_x _ _))]
      exact hxs i h
    have hPlt := (alloc_ok ha).2.1
    have hbn : (UInt64.ofNat (ctorBytes n 0 0)).toNat = ctorBytes n 0 0 :=
      UInt64.toNat_ofNat_of_lt' (by simp only [ctorBytes]; have : UInt64.size = 2 ^ 64 := rfl; omega)
    rw [hbn] at hPlt
    have hcb : ctorBytes n 0 0 = 8 + 8 * n := by simp [ctorBytes]
    obtain ⟨regs', hkeep, hrun⟩ := reuse_loop (T := T) (call := call) s!"o{2 * n + 7}" (2 * n + 9)
      P.address.toNat ys n 0 regs3 (by omega) (by omega) ho3 (fun i => o_ne_a _ _) hxs3
    have ho' : regs' s!"o{2 * n + 7}" = some (.addr (.val P)) := by
      rw [hkeep _ (fun i => o_ne_a _ _), ho3, hPP]
    have hys : (ys.drop 0).take n = ys := by rw [List.drop_zero, ← hn, List.take_length]
    simp only [Interp.bind_ok, Interp.pure_eq, execOps_cons, execOp,
      Regs.set_same, hW]
    rw [Regs.set_other _ _ (Ne.symm (c_ne_o _ _)), Regs.set_same]
    have hpP : ptrAt P.address.toNat = P := hPP
    rw [hpP]
    cases h1 : m₁.llvmStore P
        (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t n (ctorBytes n 0 0))))) with
    | ok m₂ =>
      have := hrun m₂
      rw [hys, Nat.mul_zero, Nat.add_zero] at this
      simp only [h1, Interp.bind_ok]
      rw [this]
      cases h2 : storeWords m₂ (P.address.toNat + 8) ys with
      | ok m₃ => simp only [Interp.map_ok, Interp.bind_ok, ho']
      | ub o => simp only [Interp.map_ub, Interp.bind_ub]
      | fail o => simp only [Interp.map_fail, Interp.bind_fail]
    | ub o => simp only [h1, Interp.bind_ub]
    | fail o => simp only [h1, Interp.bind_fail]
  | ub o => simp only [Interp.bind_ub]
  | fail o => simp only [Interp.bind_fail]

/-- **The check on a count other than `q`**: false. -/
theorem reuse_chk_neq {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (regs : Regs) {a c q : Nat} (ha : a < 2 ^ 64) (h0 : a ≠ 0)
    (hx0 : regs s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat a⟩))) (m : MemoryState)
    (hs : ScalarAt m a 4 c) (hc : c ≠ q) (hq : q < 2 ^ 32) :
    ∃ regsK, execOps T call (reuseChkOps (q : Int)) (regs, ({ m with depth := m.depth + 1 } : MemoryState)) =
        .ok (regsK, { m with depth := m.depth + 1 }) ∧ regsK s!"k{3}" = some (.int 1 (.val 0#1)) ∧
      ∀ s, (∀ i : Nat, s ≠ s!"k{i}") → regsK s = regs s := by
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 by omega)
  have hL := load_depth_i32' hT (a := ⟨UInt64.ofNat a⟩) (m := m) (w := c)
    (by rw [hP]; exact h0) (by rw [hP]; exact hs)
  have hc32 : c < 2 ^ 32 := by have := hs.1; simpa using this
  have e12 : s!"k{1}" ≠ s!"k{2}" := k_ne_k (by decide)
  have hv : LLVM.Int.icmp (LLVM.Int.val (BitVec.ofNat 32 c)) (LLVM.Int.val (BitVec.ofInt 32 (q : Int)))
      LLVM.IntPred.eq = LLVM.Int.val 0#1 := by
    have hne : (BitVec.ofNat 32 c == BitVec.ofInt 32 (q : Int)) = false := by
      rw [beq_eq_false_iff_ne, BitVec.ofInt_natCast]
      intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc32, Nat.mod_eq_of_lt hq] at this
      exact hc this
    simp only [LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, hne]
    rfl
  have hpr : LLVM.IntPred.fromNat 0 = some LLVM.IntPred.eq := rfl
  simp only [reuseChkOps, execOps_cons, execOp, hx0, hL, Interp.bind_ok, Interp.pure_eq,
    Regs.int, Regs.set_same, Regs.set_other _ _ e12, hpr]
  refine ⟨_, rfl, by simp only [Regs.set_same]; rw [hv], fun s hs' => ?_⟩
  rw [Regs.set_other _ _ (hs' 3), Regs.set_other _ _ (hs' 2), Regs.set_other _ _ (hs' 1)]

/-- **The check on a count other than `1`**: false. -/
theorem reuse_chk_ne {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (regs : Regs) {a c : Nat} (ha : a < 2 ^ 64) (h0 : a ≠ 0)
    (hx0 : regs s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat a⟩))) (m : MemoryState)
    (hs : ScalarAt m a 4 c) (hc : c ≠ 1) :
    ∃ regsK, execOps T call reuseChkOps (regs, ({ m with depth := m.depth + 1 } : MemoryState)) =
        .ok (regsK, { m with depth := m.depth + 1 }) ∧ regsK s!"k{3}" = some (.int 1 (.val 0#1)) ∧
      ∀ s, (∀ i : Nat, s ≠ s!"k{i}") → regsK s = regs s :=
  reuse_chk_neq hT regs ha h0 hx0 m hs hc (by decide)

/-- **The checked reuse on a token of count other than `1`, as a step of the invariant**: the
    reference of the token is released (`pg_dec`, the owned-only `decCall_spec`) and a new object with
    the fields joins the counted heap; its value is related on a view that extends the view
    before. -/
theorem reuseLitC_spec_dec {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {U G : List CEnt} {m M m₀ : MemoryState} {D : List Nat} {L Tl : List Nat}
    {a n : Nat} {ci : CtorInfo} {vs : List IVal} {ys : List Pointer} (f : Nat)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hext : Extends M m₀)
    (hh : CHeap U m G (a :: (ys.map (·.address.toNat) ++ (L ++ Tl))))
    (hcl : CClosed G (a :: (ys.map (·.address.toNat) ++ (L ++ Tl))))
    (hn : 0 < n) (htok : RObj R m₀ (tokVal n) a)
    (h1 : refs G (a :: (ys.map (·.address.toNat) ++ (L ++ Tl))) a ≠ 1)
    (hci : ci.cidx < 245) (hyn : ys.length = n) (hcn : ci.size = n) (hn256 : n < 256)
    (hus : ci.usize = 0) (hss : ci.ssize = 0) (hvl : vs.length = ys.length)
    (hrel : ∀ k (h1 : k < vs.length) (h2 : k < ys.length), RObj R m₀ vs[k] ys[k].address.toNat) :
    OkOrFail (runFuncCFG T call (f + 4) (reuseLitC ci.cidx n)
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) :: ys.map fun q => .addr (.val q)).toArray) m)
      fun r => ∃ (m₃ m₀' : MemoryState) (e : CEnt) (G' : List CEnt) (D' : List Nat),
        r.1 = m₃.popFrame m.depth ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat e.a⟩)] ∧ e.a < 2 ^ 64 ∧
        G'.Sublist G ∧ CountViewD ((e :: U).map CEnt.a) D' m₀' m₃ ∧ HeapInv m₀' ∧
        CHeap (e :: U) m₃ (e :: G') (e.a :: (L ++ Tl)) ∧ CClosed (e :: G') (e.a :: (L ++ Tl)) ∧
        total (e :: G') (e.a :: (L ++ Tl)) = total G' (ys.map (·.address.toNat) ++ (L ++ Tl)) + 1 ∧
        RObj R m₀' (.ctor ci vs []) e.a ∧ ExtendsV R (L ++ Tl) M m₀' := by
  obtain ⟨g, hgG, rfl, hc, hws, hsz, -⟩ := token_shape hv hh hcl hn List.mem_cons_self htok
  have hlt := hc.lt
  have hs : ScalarAt m g.a 4 (refs G (g.a :: (ys.map (·.address.toNat) ++ (L ++ Tl))) g.a) :=
    hc.obj.scalarAt (by omega) (by have := hc.size; omega) hc.count
  have haL : g.a < 2 ^ 64 := by
    obtain ⟨o, -, -, -, hb, hs', hlt'⟩ := hc.obj; omega
  -- the run up to the call of `pg_dec`
  let vs' : List RuntimeValue :=
    RuntimeValue.addr (.val ⟨UInt64.ofNat g.a⟩) :: ys.map fun q => .addr (.val q)
  have hlen : vs'.length = n + 1 := by simp [vs', hyn]
  obtain ⟨regs, hb, hget, -⟩ := bindArgs_xs vs' 0
  rw [hlen] at hb
  have hx0 : regs s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by
    have := hget 0 (by omega); simpa [vs'] using this
  have hxs : ∀ i (h : i < ys.length), regs s!"x{i + 1}" = some (.addr (.val ys[i])) := by
    intro i h
    have := hget (i + 1) (by omega)
    simp only [Nat.zero_add] at this
    rw [this]; simp [vs']
  simp only [runFuncCFG, reuseLitC]
  rw [hb]
  obtain ⟨regsE, hE, hv4, hkeepE⟩ := reuse_entry (T := T) (call := call) n regs hc.even haL hx0
    { m with depth := m.depth + 1 }
  have hxE : regsE s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by
    rw [hkeepE _ (fun i => Ne.symm (v_ne_x _ _)) (fun i => Ne.symm (c_ne_x _ _))]; exact hx0
  obtain ⟨regsK, hK, hk3, hkeepK⟩ :=
    reuse_chk_ne (call := call) hT regsE haL hc.ne0 hxE m hs h1
  have hxK : regsK s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by
    rw [hkeepK _ (fun i => Ne.symm (k_ne_x _ _))]; exact hxE
  have h01 : ((0#1 : BitVec 1) = 1) = False := by decide
  simp only [runFrom, hE, Interp.bind_ok, hv4, h01, ite_false, blockOf, List.find?, String.reduceBEq,
    List.mapM_nil, bindInto, Option.pure_def, hK, hk3, execOps_cons, execOp,
    List.mapM_cons, hxK, Option.bind_eq_bind, Option.bind_some]
  -- the call of `pg_dec` on the token
  have hd : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G
      (g.a :: (ys.map (·.address.toNat) ++ (L ++ Tl))) :=
    hh.frame (DFrame.depth [] m _) (by simp) (by simp)
  have hvd : CountViewD (U.map CEnt.a) D m₀ ({ m with depth := m.depth + 1 } : MemoryState) :=
    hv.depth _
  rcases decCall_spec hT8 hT hT16 hTp fi hdec hfree hd haL with
    ⟨op, hop⟩ | ⟨⟨md, rs⟩, hr, hr2, G', hsub, hch', hfr⟩
  · rw [hop]; exact .inl ⟨op, rfl⟩
  simp only at hr2
  subst hr2
  rw [hr]
  simp only [Interp.bind_ok, Interp.pure_eq, execOps_nil]
  have hxs' : ∀ i (h : i < ys.length), (regsK.set s!"k{4}"
      (.addr (.val ⟨UInt64.ofNat g.a⟩))) s!"x{i + 1}" = some (.addr (.val ys[i])) := by
    intro i h
    rw [Regs.set_other _ _ (Ne.symm (k_ne_x _ _)), hkeepK _ (fun i => Ne.symm (k_ne_x _ _)),
      hkeepE _ (fun i => Ne.symm (v_ne_x _ _)) (fun i => Ne.symm (c_ne_x _ _))]
    exact hxs i h
  have hfb := fresh_block (T := T) hcall ci.cidx n ys hyn hn256 _ hxs' md (reuseLitC ci.cidx n).blocks f
  simp only [runFrom, freshOps, execOps_cons, execOp, Option.pure_def, Interp.bind_ok,
    List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some, Regs.set_same,
    Interp.pure_eq] at hfb
  simp only [Regs.set_same, Option.bind_some]
  rw [hfb]
  -- the fresh object on the memory after the release
  have hcl0 : CClosed G' (ys.map (·.address.toNat) ++ (L ++ Tl)) := hcl.after hsub hch' hd.sub
  obtain ⟨D1, hvd'⟩ := hvd.ofDFrame hfr fun e he => List.mem_map.mpr ⟨e, hd.sub e he, rfl⟩
  have hcb : ctorBytes ys.length 0 0 = 8 + 8 * ys.length := by simp [ctorBytes]
  rw [← hyn]
  cases ha : md.alloc (UInt64.ofNat (ctorBytes ys.length 0 0)) none with
  | ok r =>
    obtain ⟨m₁, P⟩ := r
    have hPP : (⟨UInt64.ofNat P.address.toNat⟩ : Pointer) = P := by cases P; simp
    obtain ⟨hm1, hPlt, -, h16, h64k⟩ := alloc_ok ha
    have hbn : (UInt64.ofNat (ctorBytes ys.length 0 0)).toNat = ctorBytes ys.length 0 0 :=
      UInt64.toNat_ofNat_of_lt' (by rw [hcb]; have : UInt64.size = 2 ^ 64 := rfl; omega)
    rw [hbn] at hPlt hm1
    have hlive1 : ∀ b k, P.address.toNat ≤ b → b + k ≤ P.address.toNat + ctorBytes ys.length 0 0 →
        LiveHolds m₁ b k := fun b k hb1 hb2 => by
      rw [hm1]
      exact ⟨_, Array.mem_push_self, rfl, hb1, hb2, hPlt⟩
    simp only [Interp.bind_ok]
    cases h1s : m₁.llvmStore (ptrAt P.address.toNat)
        (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx ys.length (ctorBytes ys.length 0 0))))) with
    | ok m₂ =>
      simp only [Interp.bind_ok]
      obtain ⟨ho1, -, -, -⟩ := MemoryState.llvmStore_objects h1s
      cases h2 : storeWords m₂ (P.address.toNat + 8) ys with
      | ok m₃ =>
        obtain ⟨hN, hc'⟩ := freshInit_facts ha hci (by omega) h1s h2
        obtain ⟨hch, hcl', htot⟩ := CHeap.alloc hch' hcl0 hN rfl hc'
        obtain ⟨m₀', hv', hext', hinv', hrv⟩ := fresh_view hvd' hinv hci (by omega) (by omega) hus hss
          (by omega) hrel ha h1s h2 (by omega)
        refine .inr ⟨_, rfl, m₃, m₀', _, G', D1.filter (· < m₀.objects.size), rfl, by simp only [hPP], by dsimp only; omega, hsub, ?_,
          hinv', hch, hcl', htot, hrv, (hext.trans hext').toV R _⟩
        simpa using hv'
      | ub o =>
        exfalso
        have hlv : LiveHolds m₂ (P.address.toNat + 8) (8 * ys.length) := by
          obtain ⟨o', ho', hl', hb1, hb2, hb3⟩ := hlive1 (P.address.toNat + 8) (8 * ys.length)
            (by omega) (by omega)
          exact ⟨o', by rw [ho1]; exact ho', hl', hb1, hb2, hb3⟩
        obtain ⟨m₃, hm₃⟩ := storeWords_ok ys m₂ (P.address.toNat + 8) hlv (by omega)
        rw [hm₃] at h2; cases h2
      | fail o => exact .inl ⟨o, rfl⟩
    | ub o =>
      exfalso
      obtain ⟨m₂, hm₂⟩ := llvmStore_int_ok (w := 64) (.inr (.inr (.inr rfl)))
        (hlive1 P.address.toNat 8 (Nat.le_refl _) (by omega)) (by omega)
        (BitVec.ofNat 64 (RC.initWord ci.cidx ys.length (ctorBytes ys.length 0 0)))
      rw [hm₂] at h1s; cases h1s
    | fail o => exact .inl ⟨o, rfl⟩
  | ub o =>
    exfalso
    unfold MemoryState.alloc at ha
    dsimp only at ha
    split at ha <;> cases ha
  | fail o => exact .inl ⟨o, rfl⟩

/-! ## The checked reuse as a callee -/

/-- **The run of the checked reuse `_rcb_reuse.t.n` meets the post-condition of `CallSpecCV`**, for
    every tag `t < 245` and number `0 < n < 256` of fields: on arguments a token (related to
    `tokVal n`) and `n` fields, the emitted function (`reuseLitC`) returns the object of the
    constructor with those fields, in place when the token is held only by the running code (count
    `1`), otherwise after `pg_dec` of the token in a new object. The λpure declaration of
    `_rcb_reuse.t.n` is assumed to return that constructor (`hdecl`). -/
theorem reuseLitC_runSpecV {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {Pg : IProg} {ci : CtorInfo} {n : Nat} (fr : Nat)
    (hdecl : ∀ vs : List IVal, vs.length = n →
      ∃ kn, callDecl Pg kn (RCB.reuseName ci.cidx n) (tokVal n :: vs) = .ok (.ctor ci vs []))
    (hn : 0 < n) (hn256 : n < 256) (hci : ci.cidx < 245) (hcn : ci.size = n) (hus : ci.usize = 0)
    (hss : ci.ssize = 0)
    (U G : List CEnt) (as Tx : List Nat) (vs : List IVal) (k : Nat) (m m₀ : MemoryState)
    (D : List Nat) (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hvl : vs.length = as.length)
    (hlen : as.length = n + 1)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (has : ∀ a ∈ as, a < 2 ^ 64) (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx))
    (hbud : total G (as ++ Tx) + ((fun _ => 0) vs + k) < 2 ^ 32)
    (hpre : ∃ vs', vs = tokVal n :: vs' ∧ RCVals vs') :
    OkOrFail (runFuncCFG T call (fr + 4) (reuseLitC ci.cidx n)
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, callDecl Pg kf (RCB.reuseName ci.cidx n) vs = .ok w) ∧ IVal.FirstClass w ∧
        ∃ p, r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ ExtendsV R Tx m₀ m₀' ∧
          RObj R m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32 := by
  obtain ⟨vs', rfl, hrc⟩ := hpre
  obtain ⟨a, as', rfl⟩ : ∃ a as', as = a :: as' := by
    cases as with
    | nil => simp at hlen
    | cons a as' => exact ⟨a, as', rfl⟩
  have hvl' : vs'.length = as'.length := by simpa using hvl
  have hlen' : as'.length = n := by simpa using hlen
  let ys : List Pointer := as'.map fun b => ⟨UInt64.ofNat b⟩
  have hya : ∀ k (h : k < ys.length), ys[k].address.toNat = as'[k]'(by simpa [ys] using h) := by
    intro k h
    simp only [ys, List.getElem_map]
    exact UInt64.toNat_ofNat_of_lt (has _ (List.mem_cons_of_mem _ (List.getElem_mem _)))
  have hys : ys.map (·.address.toNat) = as' := by
    apply List.ext_getElem (by simp [ys])
    intro k h1 h2
    rw [List.getElem_map]
    exact hya k (by simpa using h1)
  have hyn : ys.length = n := by simp [ys, hlen']
  have hvy : vs'.length = ys.length := by simp [ys, hvl']
  have htok : RObj R m₀ (tokVal n) a := hrel 0 (by simp) (by simp)
  have hrel' : ∀ k (h1 : k < vs'.length) (h2 : k < ys.length),
      RObj R m₀ vs'[k] ys[k].address.toNat := by
    intro k h1 h2
    have := hrel (k + 1) (by simp; omega) (by simp; omega)
    simp only [List.getElem_cons_succ] at this
    rw [hya k h2]; exact this
  have ha : a < 2 ^ 64 := has a List.mem_cons_self
  have hargs : ((a :: as').map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray =
      (RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) :: ys.map fun q => .addr (.val q)).toArray := by
    simp [ys, List.map_map, Function.comp_def]
  have hh : CHeap U m G (a :: (ys.map (·.address.toNat) ++ ([] ++ Tx))) := by
    rw [hys]; exact hch
  have hcl' : CClosed G (a :: (ys.map (·.address.toNat) ++ ([] ++ Tx))) := by
    rw [hys]; exact hcl
  obtain ⟨kn, hkn⟩ := hdecl vs' (by omega)
  have htot0 : total G (a :: (ys.map (·.address.toNat) ++ ([] ++ Tx))) = total G ((a :: as') ++ Tx) := by
    rw [hys]; rfl
  rw [hargs]
  by_cases h1 : refs G (a :: (ys.map (·.address.toNat) ++ ([] ++ Tx))) a = 1
  · -- in place
    refine (reuseLitC_spec_inplace hT (fr + 1) hv hinv (Extends.refl m₀) hh hcl' hn htok h1 hci hyn hcn
      hus hss hvy hrc hrel').mono ?_
    rintro r ⟨hr2, m₃, m₀', U', G', hr1, hv', hinv', hch', hcl'', hrv, hext', htot⟩
    obtain ⟨D', hvp⟩ := hv'.ofDFrame (DFrame.popFrame [] m₃ m.depth) (by simp)
    refine ⟨_, ⟨kn, hkn⟩, trivial, a, hr2, ha, U', m₀', D', G', by rw [hr1]; exact hvp, hinv', hext',
      hrv, by rw [hr1]; exact hch'.frame (DFrame.popFrame [] m₃ m.depth) (by simp) (by simp), hcl'', ?_⟩
    have : total G' (a :: Tx) ≤ total G ((a :: as') ++ Tx) := htot0 ▸ htot
    omega
  · -- a shared token: `pg_dec`, then a new object
    refine (reuseLitC_spec_dec hT8 hT hT16 hTp fi hdec hfree hcall fr hv hinv (Extends.refl m₀) hh hcl'
      hn htok h1 hci hyn hcn hn256 hus hss hvy hrel').mono ?_
    rintro r ⟨m₃, m₀', e, G', D', hr1, hr2, hea, hsub, hv', hinv', hch', hcl'', htot, hrv, hext'⟩
    obtain ⟨D'', hvp⟩ := hv'.ofDFrame (DFrame.popFrame [] m₃ m.depth) (by simp)
    refine ⟨_, ⟨kn, hkn⟩, trivial, e.a, hr2, hea, e :: U, m₀', D'', e :: G', by rw [hr1]; exact hvp, hinv',
      hext', hrv, by rw [hr1]; exact hch'.frame (DFrame.popFrame [] m₃ m.depth) (by simp) (by simp),
      hcl'', ?_⟩
    have hs := sum_length_sublist hsub
    have : total (e :: G') (e.a :: Tx) ≤ total G ((a :: as') ++ Tx) := by
      rw [← htot0]
      change total (e :: G') (e.a :: ([] ++ Tx)) ≤ _
      rw [htot]
      simp only [total, List.length_cons, List.length_append] at hs ⊢
      omega
    omega


/-- **The checked reuse `_rcb_reuse.t.n` is a callee of the generalised specification
    `CallSpecCV`** (`reuseLitC_runSpecV`). -/
theorem reuseLitC_callSpecV {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {Pg : IProg} {ci : CtorInfo} {n fr : Nat}
    (hre : ∀ args m, call (sym (mangle (nameStr (RCB.reuseName ci.cidx n)))) args m =
      runFuncCFG T call (fr + 4) (reuseLitC ci.cidx n) args m)
    (hdecl : ∀ vs : List IVal, vs.length = n →
      ∃ kn, callDecl Pg kn (RCB.reuseName ci.cidx n) (tokVal n :: vs) = .ok (.ctor ci vs []))
    (hn : 0 < n) (hn256 : n < 256) (hci : ci.cidx < 245) (hcn : ci.size = n) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) :
    CallSpecCV R Pg call (RCB.reuseName ci.cidx n) (n + 1) (fun _ => 0)
      (fun vs => ∃ vs', vs = tokVal n :: vs' ∧ RCVals vs') := by
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv _ hvl hlen hrel has hch hcl hbud hpre => ?_⟩
  rw [hre]
  exact reuseLitC_runSpecV hT8 hT hT16 hTp fi hdec hfree hcall fr hdecl hn hn256 hci hcn hus hss
    U G as Tx vs k m m₀ D hv hinv hvl hlen hrel has hch hcl hbud hpre

end PureVeir.Proof
