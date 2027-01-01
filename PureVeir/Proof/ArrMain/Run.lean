module

public import PureVeir.Proof.ArrMain.Cell
public import PureVeir.Proof.RcFree.DecLitA
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all PureVeir.Proof.LinkMask

/-!
# Runs of the code of the array functions

* `rf_br`, `rf_cond`, `rf_ret`: a block that ends in a jump, a branch or a return, for every fuel;
* `slot_run`: the address of an element; `new_run`: the code `newOps` makes a cell with its header;
* `Src m g`: the array `g` can be read, in the heap or detached from it; `Cell.inc`: `pg_inc` beside a cell.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Arr

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free.Reu (rankAny Held Keep SVal SVals SVals_iff CntR)
open PureVeir.Proof.RcMain.Free.Bor (viewPadO heapInvPadO)

attribute [local instance] rankAny

/-! ## Blocks -/

section
variable {T : MTy → TypeAttr} {call : CallOracle} {bs : List MBlock} {ops : List MOp} {regs : Regs} {m : MemoryState}
  {Q : RuntimeValue × MemoryState → Prop}

theorem rf_br {l : String} {args : List MArg} {b : MBlock} (hb : blockOf bs l = some b)
    (h : OkOrFail (execOps T call ops (regs, m)) fun s => ∃ vs r', args.mapM (fun a => s.1 a.1) = some vs ∧
      bindInto s.1 b.args vs = some r' ∧ ∀ f, OkOrFail (runFrom T call bs f b.ops.toList b.term r' s.2) Q) (f : Nat) :
    OkOrFail (runFrom T call bs f ops (.br l args) regs m) Q := by
  cases f with
  | zero => exact OkOrFail.fail0
  | succ f =>
    rw [runFrom]
    refine h.bind ?_
    rintro ⟨r, m1⟩ ⟨vs, r', h1, h2, h3⟩
    simp only [hb, h1, h2]; exact h3 f

theorem rf_cond {c l l' : String} {b b' : MBlock} (hb : blockOf bs l = some b) (hb' : blockOf bs l' = some b')
    (ha : b.args = []) (ha' : b'.args = [])
    (h : OkOrFail (execOps T call ops (regs, m)) fun s => ∃ (p : Prop) (_ : Decidable p),
      s.1 c = some (.int 1 (.val (if p then 1#1 else 0#1))) ∧
      (p → ∀ f, OkOrFail (runFrom T call bs f b.ops.toList b.term s.1 s.2) Q) ∧
      (¬ p → ∀ f, OkOrFail (runFrom T call bs f b'.ops.toList b'.term s.1 s.2) Q)) (f : Nat) :
    OkOrFail (runFrom T call bs f ops (.condBr c l [] l' []) regs m) Q := by
  cases f with
  | zero => exact OkOrFail.fail0
  | succ f =>
    rw [runFrom]
    refine h.bind ?_
    rintro ⟨r, m1⟩ ⟨p, hd, h1, h2, h3⟩
    replace h1 : r c = _ := h1
    by_cases hp : p
    · simp only [h1, hp, ite_true, hb, List.mapM_nil, ha, bindInto, pure]; exact h2 hp f
    · have h01 : ¬ (0#1 = 1#1) := by decide
      simp only [h1, hp, ite_false, h01, hb', List.mapM_nil, ha', bindInto, pure]; exact h3 hp f

theorem rf_ret {v : MArg} (h : OkOrFail (execOps T call ops (regs, m)) fun s => ∃ rv, s.1 v.1 = some rv ∧ Q (rv, s.2))
    (f : Nat) : OkOrFail (runFrom T call bs f ops (.ret v) regs m) Q := by
  cases f with
  | zero => exact OkOrFail.fail0
  | succ f =>
    rw [runFrom]
    refine h.bind ?_
    rintro ⟨r, m1⟩ ⟨rv, h1, h2⟩
    replace h1 : r v.1 = _ := h1
    simp only [h1]; exact OkOrFail.ok h2

/-- A call in a block. -/
theorem ops_call {P : Regs × MemoryState → Prop} {r f : String} {ty : MTy} {args : List MArg} {vs : List RuntimeValue}
    {os : List MOp} (hv : args.mapM (fun a => regs a.1) = some vs)
    (h : OkOrFail (call (sym f) vs.toArray m) fun x => ∃ rv, x.2 = #[rv] ∧
      OkOrFail (execOps T call os (regs.set r rv, x.1)) P) :
    OkOrFail (execOps T call (.call r ty f args :: os) (regs, m)) P := by
  rw [execOps_cons]
  simp only [execOp, hv]
  rcases h with ⟨op, h⟩ | ⟨⟨m1, rs⟩, h, rv, h1, h2⟩
  · rw [h]; exact OkOrFail.fail'
  · cases h1; rw [h]; exact h2

theorem ops_done {P : Regs × MemoryState → Prop} {regs' : Regs} {m' : MemoryState}
    (h : execOps T call ops (regs, m) = .ok (regs', m')) (hP : P (regs', m')) :
    OkOrFail (execOps T call ops (regs, m)) P := h ▸ OkOrFail.ok hP
end

/-- Operations on registers and memory, with the facts of the state. -/
macro "ops" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [execOps, execOp, regs_set_apply, castSem, binopSem, Regs.int, LLVM.IntPred.fromNat, bindInto,
    LLVM.Int.icmp, LLVM.IntPred.eval, LLVM.Int.and, LLVM.Int.zext, LLVM.Int.sub, LLVM.Int.add, LLVM.Int.mul, Id.run,
    gepSem_lit, $ts,*])

/-! ## Numbers -/

theorem w64_mul {a b : Nat} : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]

theorem w64_add {a b : Nat} : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

theorem ptrAt_add' {b k : Nat} (hb : b < 2 ^ 64) : ptrAt ((ptrAt b).address.toNat + k) = ptrAt (b + k) := by
  rw [ptrAt_address hb]

theorem ofBool_if (p : Prop) [Decidable p] : BitVec.ofBool (decide p) = if p then 1#1 else 0#1 := by
  by_cases h : p <;> simp [h]

/-! ## The address of an element -/

section
variable {T : MTy → TypeAttr} {call : CallOracle}

/-- `k < L` as the code computes it. -/
theorem op_lt {regs : Regs} {m : MemoryState} {t i n : String} {k L : Nat} (hi : regs i = some (w64 k))
    (hn : regs n = some (w64 L)) (hk : k < 2 ^ 64) (hL : L < 2 ^ 64) :
    execOp T call (.icmp t 6 (.i 64) i n) (regs, m) =
      .ok (regs.set t (.int 1 (.val (if k < L then 1#1 else 0#1))), m) := by
  unfold w64 at hi hn
  ops [hi, hn, NA.ult_word hk hL, ofBool_if]

/-- `k ≤ L` as the code computes it. -/
theorem op_le {regs : Regs} {m : MemoryState} {t i n : String} {k L : Nat} (hi : regs i = some (w64 k))
    (hn : regs n = some (w64 L)) (hk : k < 2 ^ 64) (hL : L < 2 ^ 64) :
    execOp T call (.icmp t 7 (.i 64) i n) (regs, m) =
      .ok (regs.set t (.int 1 (.val (if k ≤ L then 1#1 else 0#1))), m) := by
  unfold w64 at hi hn
  have h : (BitVec.ofNat 64 k).ule (BitVec.ofNat 64 L) = decide (k ≤ L) := by
    simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hL]
  ops [hi, hn, h, ofBool_if]

/-- `k = L` as the code computes it. -/
theorem op_eq {regs : Regs} {m : MemoryState} {t i n : String} {w k L : Nat}
    (hi : regs i = some (.int w (.val (BitVec.ofNat w k)))) (hn : regs n = some (.int w (.val (BitVec.ofNat w L))))
    (hk : k < 2 ^ w) (hL : L < 2 ^ w) :
    execOp T call (.icmp t 0 (.i w) i n) (regs, m) =
      .ok (regs.set t (.int 1 (.val (if k = L then 1#1 else 0#1))), m) := by
  have h : (BitVec.ofNat w k == BitVec.ofNat w L) = decide (k = L) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h; have := congrArg BitVec.toNat h
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hL] using this
    · rintro rfl; rfl
  ops [hi, hn, h, ofBool_if]

theorem slot_run {a i d c o p : String} {b k : Nat} {regs : Regs} {m : MemoryState} (hb : b + 24 < 2 ^ 64)
    (ha : regs a = some (wptr b)) (hi : regs i = some (w64 k)) (hn : i ≠ d ∧ i ≠ c ∧ d ≠ c ∧ d ≠ o) :
    ∃ regs' : Regs, (∀ s, s ∉ [d, c, o, p] → regs' s = regs s) ∧ regs' p = some (wptr (b + arrDataOff k)) ∧
      ∀ os, execOps T call (.gep d a 24 :: .const c (.i 64) 8 :: .binop o "mul" (.i 64) i c :: .gepDyn p d o :: os)
        (regs, m) = execOps T call os (regs', m) := by
  obtain ⟨h1, h2, h3, h4⟩ := hn
  refine ⟨(((regs.set d (wptr (b + 24))).set c (.int 64 (.val 8#64))).set o
    (.int 64 (.val (BitVec.ofNat 64 k * 8#64)))).set p (wptr (b + arrDataOff k)), fun s hs => ?_, by simp, fun os => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
    simp [regs_set_apply, hs]
  · have e1 : execOp T call (.gep d a 24) (regs, m) = .ok (regs.set d (wptr (b + 24)), m) := by
      simp only [execOp, ha, wptr]
      rw [show (24 : Int) = ((24 : Nat) : Int) from rfl, gepSem_nat, ptrAt_add' (by omega)]
    have e2 : ∀ r : Regs, execOp T call (.const c (.i 64) 8) (r, m) = .ok (r.set c (.int 64 (.val 8#64)), m) :=
      fun _ => rfl
    have e3 : execOp T call (.binop o "mul" (.i 64) i c)
        ((regs.set d (wptr (b + 24))).set c (.int 64 (.val 8#64)), m) =
        .ok (((regs.set d (wptr (b + 24))).set c (.int 64 (.val 8#64))).set o
          (.int 64 (.val (BitVec.ofNat 64 k * 8#64))), m) := by
      simp [execOp, Regs.int, regs_set_apply, h1, h2, hi, w64, binopSem, LLVM.Int.mul, Id.run]
    have e4 : execOp T call (.gepDyn p d o) (((regs.set d (wptr (b + 24))).set c (.int 64 (.val 8#64))).set o
          (.int 64 (.val (BitVec.ofNat 64 k * 8#64))), m) =
        .ok ((((regs.set d (wptr (b + 24))).set c (.int 64 (.val 8#64))).set o
          (.int 64 (.val (BitVec.ofNat 64 k * 8#64)))).set p (wptr (b + arrDataOff k)), m) := by
      have := NA.slot_addr (b + 24) k (by omega)
      rw [show b + 24 + 8 * k = b + arrDataOff k by unfold arrDataOff; omega] at this
      unfold wptr
      rw [← this]
      simp [execOp, regs_set_apply, h3, h4]
    rw [execOps_cons, e1, Interp.bind_ok, execOps_cons, e2, Interp.bind_ok, execOps_cons, e3, Interp.bind_ok,
      execOps_cons, e4, Interp.bind_ok]
end

/-! ## An array that is read -/

/-- The array `g` lies in a live object, with its elements. It is an object of the heap or detached from it. -/
structure Src (m : MemoryState) (g : CEnt) : Prop where
  obj : ObjAt m g.i g.a g.s
  uniq : ObjUniq m g.i g.a
  els : ∀ k (hk : k < g.ws.length), BytesVal m (g.a + arrDataOff k) 8 g.ws[k]
  len : arrDataOff g.ws.length ≤ g.s

theorem Src.of_cArr {m : MemoryState} {g : CEnt} {n : Nat} (h : CArr m g n) : Src m g := by
  obtain ⟨cap, hcw, hcap, hin⟩ := h.bounds
  exact ⟨h.obj, h.uniq, fun k hk => BytesVal.of_scalarAt (h.arr.2.2.2.2.elim fun _ h => h.2.2.2 k hk), by
    unfold arrDataOff; omega⟩

theorem Src.ptr {m : MemoryState} {g : CEnt} (h : Src m g) {k : Nat} (hk : k < g.ws.length) :
    PtrAt m (g.a + arrDataOff k) g.ws[k] := by
  have := h.len
  unfold arrDataOff at this ⊢
  exact h.obj.scalarAt (by omega) (by omega) (h.els k hk)

theorem Src.inObj {m m' : MemoryState} {g e : CEnt} (h : Src m g) (hi : InObj e m m')
    (hd : g.a + g.s ≤ e.a ∨ e.a + e.s ≤ g.a) : Src m' g := by
  have hl := h.len
  have hlt := objAt_lt h.obj
  refine ⟨hi.objAt h.obj, fun j o hj => h.uniq j o (by rw [← hi.objects]; exact hj), fun k hk => (h.els k hk).congr fun j hj => ?_, hl⟩
  unfold arrDataOff at hl ⊢
  exact hi.bytes _ (by omega) (by omega)

variable [NumM] [LiveB] {K U G : List CEnt} {X D Tk : List Nat} {m₀ m m' : MemoryState} {e : CEnt} {T : MTy → TypeAttr}
  {E : CallOracle}

/-- **`pg_inc` beside a cell**, on a reference of the heap. -/
theorem Cell.inc (hI : IncOK E) (h : Cell K X U D m₀ m G Tk e) {p : Nat} (hpm : p ∈ Tk ++ G.flatMap CEnt.ws)
    (hlt : p < 2 ^ 64) {n cap j : Nat} (hh : Hdr m e n cap) (hl : e.ws.length ≤ cap) (hj : Slots m e j) :
    OkOrFail (E (sym "pg_inc") #[wptr p] m) fun r => r.2 = #[wptr p] ∧
      (∃ D', Cell K X U D' m₀ r.1 G (p :: Tk) e) ∧ (∀ g ∈ G, Src m g → Src r.1 g) ∧ Hdr r.1 e n cap ∧
      Slots r.1 e j := by
  refine (hI K (e.i :: X) U G Tk p m h.heap h.closed (.inr hpm) hlt).mono ?_
  rintro r ⟨hr, hch, hf⟩
  have hcl : CClosed G (p :: Tk) := fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact h.closed q hpm
      · exact h.closed q (List.mem_append_left _ hq)
    · exact h.closed q (List.mem_append_right _ hq)
  obtain ⟨hc, hb⟩ := h.frame hf (fun f hf => ⟨h.heap.sub f hf, h.out f hf⟩) (fun _ h => h) hch hcl
  obtain ⟨h1, h2⟩ := hh.move hl hj hb
  refine ⟨hr, hc, fun g hg hs => ?_, h1, h2⟩
  have hgU := h.heap.sub g hg
  have hlg := objAt_lt hs.obj
  have hsl := hs.len
  refine ⟨(hch.obj g hg).obj, (hch.obj g hg).uniq, fun k hk => hf.byteVal (hs.els k hk) ?_ fun f hfG => ?_, hs.len⟩
  · unfold arrDataOff at hsl ⊢; omega
  · by_cases hfg : f.a = g.a
    · right; unfold arrDataOff; omega
    · have := (h.heap.udisj.disj g hgU f (h.heap.sub f hfG) (Ne.symm hfg)).2
      have := h.heap.udisj.size f (h.heap.sub f hfG)
      unfold arrDataOff at hsl ⊢
      omega

/-! ## A new array -/

omit [NumM] [LiveB] in
/-- **The block `big` stops the run**: the allocator refuses `2 ^ 64 - 1` bytes. -/
theorem big_run {wo : Arena.W} (hal : ∀ a m, E (sym "pg_alloc") a m = pgAlloc a (Arena.padO wo m)) {bs : List MBlock}
    {regs : Regs} {Q : RuntimeValue × MemoryState → Prop} (f : Nat) :
    OkOrFail (runFrom T E bs f ArrFn.big.ops.toList ArrFn.big.term regs m) Q := by
  refine rf_ret ?_ f
  have e : execOp T E (.const "mx" (.i 64) (2 ^ 64 - 1)) (regs, m) =
      .ok (regs.set "mx" (.int 64 (.val (BitVec.ofInt 64 (2 ^ 64 - 1)))), m) := rfl
  show OkOrFail (execOps T E (.const "mx" (.i 64) (2 ^ 64 - 1) :: [.call "u" .ptr "pg_alloc" [("mx", .i 64)]]) _) _
  rw [execOps_cons, e, Interp.bind_ok]
  refine ops_call (vs := [.int 64 (.val (BitVec.ofInt 64 (2 ^ 64 - 1)))]) (by simp) ?_
  rw [hal, show [RuntimeValue.int 64 (.val (BitVec.ofInt 64 (2 ^ 64 - 1)))].toArray =
    #[.int 64 (.val (BitVec.ofInt 64 (2 ^ 64 - 1)))] from rfl, pgAlloc_max_fail _ (by decide)]
  exact OkOrFail.fail0

/-- The registers that `newOps` writes. -/
def newRegs : List String := ["k8", "s8", "k24", "sz", "b", "hd", "b8", "b16", "z"]

/-- **`newOps` makes a cell** for the elements `ws`, with its header. -/
theorem new_run {wo : Arena.W} (hal : ∀ a m, E (sym "pg_alloc") a m = pgAlloc a (Arena.padO wo m)) {n c : String}
    {regs : Regs} {nv cap : Nat} (hn : regs n = some (w64 nv)) (hc : regs c = some (w64 cap)) (hnn : n ∉ newRegs)
    (hcn : c ∉ newRegs) (hnv : nv < 2 ^ 64) (hcap : 24 + 8 * cap < 2 ^ 64) {ws : List Nat} (hws : ∀ w ∈ ws, w < 2 ^ 64)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hh : Reu.CHeapX K X U m G Tk) (hcl : CClosed G Tk) :
    OkOrFail (execOps T E (ArrFn.newOps n c) (regs, m)) fun s => ∃ (e : CEnt) (D' : List Nat) (m₀' : MemoryState),
      (∀ x, x ∉ newRegs → s.1 x = regs x) ∧ s.1 "b" = some (wptr e.a) ∧ s.1 "z" = some (w64 0) ∧ e.ws = ws ∧
      Cell K X (e :: U) D' m₀' s.2 G Tk e ∧ Hdr s.2 e nv cap ∧ Keep G (Tk ++ G.map CEnt.a) m₀ G m₀' ∧
      ∀ g ∈ U, Src m g → Src s.2 g := by
  simp only [newRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnn hcn
  have hsz : BitVec.ofNat 64 cap * 8#64 + 24#64 = BitVec.ofNat 64 (24 + 8 * cap) := by
    rw [w64_mul, w64_add]; congr 1; omega
  have h1 : ∀ os, execOps T E (.const "k8" (.i 64) 8 :: .binop "s8" "mul" (.i 64) c "k8" :: .const "k24" (.i 64) 24 ::
      .binop "sz" "add" (.i 64) "s8" "k24" :: os) (regs, m) =
      execOps T E os ((((regs.set "k8" (.int 64 (.val 8#64))).set "s8"
        (.int 64 (.val (BitVec.ofNat 64 cap * 8#64)))).set "k24" (.int 64 (.val 24#64))).set "sz"
        (w64 (24 + 8 * cap)), m) := fun os => by
    ops [hc, hcn, w64, hsz]
  unfold ArrFn.newOps
  rw [h1]
  refine ops_call (vs := [w64 (24 + 8 * cap)]) (by simp) ?_
  rw [hal, show #[w64 (24 + 8 * cap)] = #[.int 64 (.val (BitVec.ofNat 64 (24 + 8 * cap)))] from rfl, pgAlloc_eq]
  obtain ⟨D₁, hv₁⟩ := viewPadO (w := wo) hv
  cases ha : (Arena.padO wo m).alloc (UInt64.ofNat (24 + 8 * cap)) none with
  | ub op => exact absurd ha (alloc_ne_ub _ _ _ op)
  | fail op => exact OkOrFail.fail'
  | ok res =>
    obtain ⟨m1, P⟩ := res
    obtain ⟨D₂, m₂, hcell, hK⟩ := cell_new hv₁ (heapInvPadO hinv) (Reu.cHeapPadO hh) hcl hcap (by omega) hws ha
    obtain ⟨n1, n2, n3, e1, e2, e3, hH, hio, m₃, hcell', hK'⟩ := hcell.header hnv (show cap < 2 ^ 64 by omega) rfl
    have hPlt : P.address.toNat < 2 ^ 64 := P.address.toNat_lt
    have hP : ptrAt P.address.toNat = P := ptrAt_toNat P
    have hqa : (ptrAt P.address.toNat).address.toNat = P.address.toNat := ptrAt_address hPlt
    replace e1 : m1.llvmStore P (.int 64 (.val (BitVec.ofNat 64 arrHdr1))) = .ok n1 := by rw [← hP]; exact e1
    refine OkOrFail.ok ⟨_, rfl, ?_⟩
    refine ops_done (regs' := ((((((((regs.set "k8" (.int 64 (.val 8#64))).set "s8"
        (.int 64 (.val (BitVec.ofNat 64 cap * 8#64)))).set "k24" (.int 64 (.val 24#64))).set "sz"
        (w64 (24 + 8 * cap))).set "b" (.addr (.val P))).set "hd" (w64 arrHdr1)).set "b8"
        (wptr (P.address.toNat + 8))).set "b16" (wptr (P.address.toNat + 16))).set "z" (w64 0)) (m' := n3) ?_
      ⟨_, D₂, m₃, ?_, ?_, ?_, rfl, hcell', hH,
      ((Reu.keepPad hinv).trans hK fun _ h => h).trans hK' fun _ h => h, fun g hg hs => ?_⟩
    · unfold w64 at hn hc e2 e3
      ops [hn, hc, hnn, hcn, e1, e2, e3, w64, wptr]
    · intro x hx
      simp only [newRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp [regs_set_apply, hx]
    · simp [regs_set_apply, wptr, hP]
    · simp [regs_set_apply, w64]
    · have hU := hcell'.heap.udisj
      have hm := (alloc_ok ha).1
      have hne : g.a ≠ P.address.toNat := fun he => (List.nodup_cons.mp hU.nodup).1 (he ▸ List.mem_map.mpr ⟨g, hg, rfl⟩)
      have hs1 : Src m1 g := by
        have ho : ObjAt (Arena.padO wo m) g.i g.a g.s ∧ ObjUniq (Arena.padO wo m) g.i g.a := by
          cases wo with
          | none => exact ⟨hs.obj, hs.uniq⟩
          | some c => exact ⟨Arena.objAtPad hs.obj, Arena.objUniqPad hs.uniq⟩
        obtain ⟨⟨o, hoi, hr⟩, hu⟩ := ho
        refine ⟨⟨o, ?_, hr⟩, fun j o' hj hb => ?_, fun k hk => (hs.els k hk).congr fun j hj => ?_, hs.len⟩
        · have hi := (Array.getElem?_eq_some_iff.mp hoi).1
          rw [hm]
          show ((Arena.padO wo m).objects.push _)[g.i]? = _
          rw [Array.getElem?_push, ite_eq_right (by omega)]; exact hoi
        · rw [hm] at hj
          replace hj : ((Arena.padO wo m).objects.push _)[j]? = some o' := hj
          rw [Array.getElem?_push] at hj
          split at hj
          · cases hj; exact absurd hb.symm hne
          · exact hu j o' hj hb
        · rw [hm]; cases wo <;> rfl
      exact hs1.inObj hio (hU.disj g (List.mem_cons_of_mem _ hg) _ List.mem_cons_self hne).2

end PureVeir.Proof.RcMain.Free.Arr
