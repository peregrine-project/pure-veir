module

public import PureVeir.Proof.Prim.StubProof
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The run of the stub: the composition

`Inv S m args a m' r L`: in the state `(r, m')` of a run that began in `m`, the parameters are in their
registers, the object of the result is at `a`, and `L` lists the new live objects. The phases
`alloc_phase`, `copy_phase`, `call_phase` and `drop_phase` follow the steps of the code; `stub_body` is
the run of the block, for every signature and both routes.
-/

@[expose] public section

namespace PureVeir.Proof.Prim

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.Mpn (Writes argPtr argWord Apart Filled LimbsAt Limbs)
open PureVeir.Proof.Mpn.Cnt (Own Fresh kill)

variable {T : MTy → TypeAttr} {call : CallOracle} {S : StubSig} {P : Prop} {sp : Nat} {fr : KFrame}

/-- A call in a block. -/
theorem okIf_call {r : String} {t : MTy} {f : String} {args : List MArg} {os : List MOp}
    {regs : Regs} {m : MemoryState} {Q : MemoryState × Array RuntimeValue → Prop}
    {R : Regs × MemoryState → Prop} (vs : List RuntimeValue)
    (hv : args.mapM (fun a => regs a.1) = some vs) (hc : OkIf P (call (sym f) vs.toArray m) Q)
    (h : ∀ m' rs, Q (m', rs) → ∃ v, rs = #[v] ∧ OkIf P (execOps T call os (regs.set r v, m')) R) :
    OkIf P (execOps T call (.call r t f args :: os) (regs, m)) R := by
  rw [execOps_cons]
  simp only [execOp, hv]
  rw [Interp.bind_assoc']
  refine hc.bind fun s hs => ?_
  obtain ⟨m', rs⟩ := s
  obtain ⟨v, rfl, h2⟩ := h m' rs hs
  exact h2

/-! ## The conditions on a signature -/

theorem StubSig.okB_res (h : S.okB = true) (hr : S.res.isArr = true) :
    0 < S.res.len ∧ arrBytes S.res.len < 2 ^ 31 := by
  simp only [okB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  have := h.1.1.2
  rw [hr] at this; simpa using this

theorem StubSig.okB_args (h : S.okB = true) {t : WTy} (ht : t ∈ S.args) (hr : t.isArr = true) :
    0 < t.len ∧ arrBytes t.len < 2 ^ 31 := by
  simp only [okB, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1.1.1 t ht
  rw [hr] at this; simpa using this

theorem StubSig.okB_buf (h : S.okB = true) (hm : S.buffered = true) :
    0 < S.bufLen ∧ 8 * S.bufLen < 2 ^ 31 := by
  simp only [okB, hm, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem StubSig.buffered_join (hm : S.mode = .join) : S.buffered = true := by simp [buffered, hm, Mode.buffered]

theorem StubSig.buffered_split (hm : S.mode.split = true) : S.buffered = true := by
  unfold buffered; revert hm; cases S.mode <;> simp [Mode.split, Mode.buffered]

theorem StubSig.split_join (hm : S.mode.split = true) : S.mode ≠ .join := by
  intro h; rw [h] at hm; simp [Mode.split] at hm

theorem StubSig.split_sel (hm : S.mode.split = true) : S.sel = fun i _ => S.bufSel i := by
  revert hm; unfold sel bufSel; cases S.mode <;> simp [Mode.split]

theorem StubSig.inPlaceB_iff {j : Nat} (h : S.inPlaceB j = true) :
    S.res.isArr = true ∧ ∃ t, S.args[j]? = some t ∧ t.isArr = true ∧ t.len = S.res.len := by
  simp only [inPlaceB, Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  cases ha : S.args[j]? with
  | none => rw [ha] at h2; simp at h2
  | some t => rw [ha] at h2; exact ⟨t, rfl, by simpa using h2⟩

/-! ## The arguments that the kernel gets -/

theorem selWords_clamp (bs : Nat → Bool) : ∀ (ts : List WTy) (i : Nat) (x : StubArgs ts),
    selWords bs ts i (clampArgs ts x) = selWords bs ts i x
  | [], _, _ => rfl
  | t :: ts, i, x => by
    simp only [selWords, clampArgs, WTy.clamp_words, selWords_clamp bs ts (i + 1) x.2]

theorem argWords_clamp : ∀ (ts : List WTy) (x : StubArgs ts) (j : Nat),
    argWords ts (clampArgs ts x) j = argWords ts x j
  | [], _, _ => rfl
  | t :: _, x, 0 => WTy.clamp_words t x.1
  | _ :: ts, x, j + 1 => argWords_clamp ts x.2 j

theorem StubSig.preload_clamp (x : StubArgs S.args) : S.preload (clampArgs S.args x) = S.preload x := by
  unfold preload; cases S.mode <;> simp only [argWords_clamp]

/-- The inputs do not overlap when at most one is a buffer. -/
theorem StubSig.kSep_apart (hs : S.mode.split = false) (ha : S.apart = true) (x : StubArgs S.args)
    (vs : List RuntimeValue) : KSep (S.inputs x) vs := by
  refine kSep_of_one ?_
  simp only [apart, hs, Bool.false_or, decide_eq_true_eq] at ha
  rw [inputs, List.countP_append, selIns_bufs]
  by_cases hj : S.mode = .join
  · simpa [hj, KIn.isBuf] using ha
  · simpa [hj] using ha

theorem StubSig.hdr_lt (S : StubSig) : S.hdr < 2 ^ 64 := by
  unfold hdr RC.initWord headerWord
  split
  · split <;> omega
  · omega

/-! ## The invariant -/

/-- The object of the result: its header is written. -/
def ResObj (S : StubSig) (m m' : MemoryState) (a : Nat) : Prop :=
  a % 16 = 0 ∧ 65536 ≤ a ∧ ObjAt m' m.objects.size a (arrBytes S.res.len) ∧ WordAt m' a S.hdr

structure Inv (S : StubSig) (m : MemoryState) (args : List RuntimeValue) (a : Nat) (m' : MemoryState)
    (r : Regs) (L : List Nat) : Prop where
  own : Own m m' L
  regs : RegsArgs r 0 args
  res : S.res.isArr = true → r (rg .o 0) = some (argPtr a) ∧ r (rg .d 0) = some (argPtr (a + 8)) ∧
    ResObj S m m' a

/-- The address of the words of the result. -/
def dstOf (S : StubSig) (a : Nat) : Nat := if S.res.isArr then a + 8 else 0

section
variable {m m' m'' : MemoryState} {args : List RuntimeValue} {a : Nat} {r r' : Regs} {L : List Nat}

theorem wordAt_writes {b len c w : Nat} (hw : Writes m' m'' b len) (h : WordAt m' c w)
    (hd : c + 8 ≤ b ∨ b + len ≤ c) : WordAt m'' c w := hw.scalarAt h hd

theorem Inv.keep (h : Inv S m args a m' r L) {qs : List Pf} (hk : Keep qs r r') (hx : Pf.x ∉ qs)
    (ho : Pf.o ∉ qs) (hd : Pf.d ∉ qs) : Inv S m args a m' r' L :=
  ⟨h.own, h.regs.keep hk hx, fun hr => by
    obtain ⟨h1, h2, h3⟩ := h.res hr
    exact ⟨(hk .o 0 ho).trans h1, (hk .d 0 hd).trans h2, h3⟩⟩

theorem Inv.set (h : Inv S m args a m' r L) (q : Pf) (i : Nat) (v : RuntimeValue) (hx : q ≠ .x)
    (ho : q ≠ .o) (hd : q ≠ .d) : Inv S m args a m' (r.set (rg q i) v) L :=
  h.keep (qs := [q]) ((Keep.refl _ r).set (by simp) i v) (by simpa using hx.symm)
    (by simpa using ho.symm) (by simpa using hd.symm)

theorem Inv.writes (h : Inv S m args a m' r L) (hinv : HeapInv m) {b len : Nat}
    (hw : Writes m' m'' b len) (hf : Fresh m b len)
    (hd : S.res.isArr = true → a + 8 ≤ b ∨ b + len ≤ a) : Inv S m args a m'' r L :=
  ⟨h.own.writes hw hf hinv, h.regs, fun hr => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.res hr
    exact ⟨h1, h2, h3, h4, Mpn.Cnt.objAt_congr h5 hw.objects, wordAt_writes hw h6 (hd hr)⟩⟩

/-- The words of the result are new bytes. -/
theorem Inv.fresh (h : Inv S m args a m' r L) : Fresh m (dstOf S a) (8 * S.res.len) := by
  unfold dstOf
  split
  · rename_i hr
    obtain ⟨-, -, -, -, h5, -⟩ := h.res hr
    exact (h.own.fresh h5 (Nat.le_refl _)).sub (by omega) (by unfold arrBytes; omega)
  · rename_i hr
    have : S.res.len = 0 := by
      revert hr; cases S.res <;> simp [WTy.isArr, WTy.len]
    rw [this]; intro o _; right; omega

theorem Inv.holds (h : Inv S m args a m' r L) (hr : S.res.isArr = true) :
    HeapHolds m' (dstOf S a) (8 * S.res.len) := by
  obtain ⟨-, -, -, -, h5, -⟩ := h.res hr
  unfold dstOf; rw [ite_eq_left hr]
  exact (Mpn.Cnt.objAt_holds h5).sub (by omega) (by unfold arrBytes; omega)

theorem len_word (hr : S.res.isArr = false) : S.res.len = 0 := by
  revert hr; cases S.res <;> simp [WTy.isArr, WTy.len]
end

/-! ## Phase 1: the object of the result -/

/-- The new live objects after phase 1. -/
def resL (S : StubSig) (m : MemoryState) : List Nat := if S.res.isArr then [m.objects.size] else []

/-- The bytes that phase 2 allocates. -/
def need2 (S : StubSig) : Nat := if S.buffered = true then 8 * S.bufLen + 16 else 0

theorem alloc_phase (hS : S.okB = true) (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {m : MemoryState} (hinv : HeapInv m) {args : List RuntimeValue} {r : Regs} (hr : RegsArgs r 0 args)
    (hroom : P → Space sp fr m S.need) :
    OkIf P (execOps T call S.allocOps (r, m)) fun s => ∃ a, Inv S m args a s.2 s.1 (resL S m) ∧
      s.2.objects.size = S.bufIdx m ∧ (P → Space sp fr s.2 (need2 S)) := by
  by_cases hA : S.res.isArr = true
  · obtain ⟨-, h31⟩ := S.okB_res hS hA
    have hroom' : P → Space sp fr m (arrBytes S.res.len + 16 + need2 S) := fun hp => by
      have := hroom hp; unfold StubSig.need at this; rw [ite_eq_left hA] at this; exact this
    have hops : S.allocOps = [.const (rg .s 0) (.i 64) ((arrBytes S.res.len : Nat) : Int),
        .call (rg .o 0) .ptr "pg_alloc" [(rg .s 0, .i 64)],
        .const (rg .h 0) (.i 64) ((S.hdr : Nat) : Int), .store (rg .h 0) (.i 64) (rg .o 0),
        .gep (rg .d 0) (rg .o 0) ((8 : Nat) : Int)] := by unfold StubSig.allocOps; rw [ite_eq_left hA]
    rw [hops, Mpn.ops_const, Mpn.constWord]
    refine okIf_call [argWord (arrBytes S.res.len)] (by simp [Regs.set, argWord])
      (by rw [hal]; exact alloc_run (.refl hinv) (by omega) hroom') ?_
    rintro m1 rs ⟨h1, -, hsz, hrm, a, hrs, h16, h64, ho⟩
    simp only at h1 hsz hrm hrs ho
    refine ⟨_, hrs, ?_⟩
    have hlt := (Mpn.Cnt.objAt_holds ho).lt
    have hh : HeapHolds m1 a (8 * 1) := (Mpn.Cnt.objAt_holds ho).sub (Nat.le_refl _) (by unfold arrBytes; omega)
    obtain ⟨m2, hst, hF⟩ := (Filled.start (LiveHolds.of_heapHolds hh)).snoc h1.heap (by simp) S.hdr_lt
    have hfr : Fresh m a (8 * 1) := (h1.fresh ho (Nat.le_refl _)).sub (Nat.le_refl _) (by unfold arrBytes; omega)
    have hw : WordAt m2 a S.hdr := by
      have := LimbsAt.word (m := m2) (a := a) (ls := [] ++ [S.hdr]) ⟨by simpa using hF.writes.heapHolds hh, hF.limbs, hF.bytes⟩
        (k := 0) (by simp)
      simpa using this
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at hst
    rw [Mpn.ops_const, Mpn.constWord, execOps_cons]
    simp only [execOp, set_rg, reduceCtorEq, false_and, and_self, ite_true, ite_false, argPtr]
    rw [show (RuntimeValue.int 64 (.val (BitVec.ofNat 64 S.hdr))) = argWord S.hdr from rfl, hst]
    simp only [Interp.bind_ok, Interp.pure_eq]
    rw [execOps_cons, gep_rg (a := a) (by simp [set_rg, argPtr]) (by omega), Interp.bind_ok, execOps_nil]
    refine .ok ⟨a, ⟨?_, ?_, fun _ => ⟨by simp [set_rg, argPtr], by simp, h16, h64,
      Mpn.Cnt.objAt_congr ho hF.writes.objects, hw⟩⟩, ?_, fun hp => ?_⟩
    · have := h1.writes hF.writes (by simpa using hfr) hinv
      unfold resL; rw [ite_eq_left hA]; exact this
    · exact hr.congr fun j _ => by simp [set_rg]
    · show m2.objects.size = _
      rw [hF.writes.objects, hsz, StubSig.bufIdx, ite_eq_left hA]
    · exact (hrm hp).congr hF.writes.objects hF.writes.heapLimit
  · have hops : S.allocOps = [] := by unfold StubSig.allocOps; rw [ite_eq_right hA]
    rw [hops, execOps_nil]
    refine .ok ⟨0, ⟨?_, hr, fun h => absurd h hA⟩, ?_, fun hp => ?_⟩
    · unfold resL; rw [ite_eq_right hA]; exact .refl hinv
    · simp [StubSig.bufIdx, hA]
    · have := hroom hp; unfold StubSig.need at this; rw [ite_eq_right hA, Nat.zero_add] at this; exact this

/-! ## Phase 2: the copies -/

/-- The argument `j`, an array. -/
theorem arg_lookup {m : MemoryState} {dst len : Nat} {r : Regs} : ∀ (ts : List WTy) (i j : Nat)
    (x : StubArgs ts) (args : List RuntimeValue) (t : WTy), ArgsIn m dst len ts x args →
    RegsArgs r i args → ts[j]? = some t → t.isArr = true →
    ∃ b, r (rg .x (i + j)) = some (argPtr b) ∧ ArrAt m b (argWords ts x j) ∧
      (argWords ts x j).length = t.len ∧ Apart b (arrBytes t.len) dst len
  | [], _, _, _, _, _, _, _, h, _ => by simp at h
  | _ :: _, _, _, _, [], _, h, _, _, _ => h.elim
  | t' :: ts, i, 0, x, v :: vs, t, hA, hr, h, ht => by
    obtain rfl : t' = t := by simpa using h
    have h1 := hA.1
    cases t' with
    | word => simp [WTy.isArr] at ht
    | count _ => simp [WTy.isArr] at ht
    | arr nm n =>
      obtain ⟨⟨b, rfl, hw⟩, hap⟩ := h1
      exact ⟨b, hr.1, hw, WTy.words_length _ _, hap b rfl rfl (by have := hw.lt; omega)⟩
  | _ :: ts, i, j + 1, x, _ :: vs, t, hA, hr, h, ht => by
    have := arg_lookup ts (i + 1) j x.2 vs t hA.2 hr.2 (by simpa using h) ht
    rw [show i + 1 + j = i + (j + 1) by omega] at this
    exact this

/-- The buffer at `t`. -/
def BufAt (S : StubSig) (m m' : MemoryState) (r : Regs) (t : Nat) : Prop :=
  r (rg .t 0) = some (argPtr t) ∧ ObjAt m' (S.bufIdx m) t (8 * S.bufLen)

/-- The new live objects after phase 2. -/
def bufL (S : StubSig) (m : MemoryState) : List Nat :=
  if S.buffered = true then S.bufIdx m :: resL S m else resL S m

theorem bufIdx_ne (hr : S.res.isArr = true) (m : MemoryState) : m.objects.size ≠ S.bufIdx m := by
  unfold StubSig.bufIdx; rw [ite_eq_left hr]; omega

/-- The buffer lies outside the object of the result. -/
theorem Inv.buf_apart {m m' : MemoryState} {args : List RuntimeValue} {a t : Nat} {r : Regs} {L : List Nat}
    (h : Inv S m args a m' r L) (ho : ObjAt m' (S.bufIdx m) t (8 * S.bufLen)) (hr : S.res.isArr = true) :
    a + arrBytes S.res.len ≤ t ∨ t + 8 * S.bufLen ≤ a := by
  have hle : m.objects.size ≤ S.bufIdx m := by unfold StubSig.bufIdx; omega
  obtain ⟨-, -, -, -, g5, -⟩ := h.res hr
  obtain ⟨o, g6, -, -, g7, g8, -⟩ := g5
  have := h.own.excl ho hle m.objects.size o g6 (bufIdx_ne hr m) (by unfold arrBytes at g8; omega)
  omega

/-- The buffer with the copies. -/
theorem buf_phase {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (hS : S.okB = true) (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {m m' : MemoryState} (hinv : HeapInv m) {args : List RuntimeValue} {x : StubArgs S.args}
    (hx : ArgsAt m S.args x args) {r : Regs} {a : Nat} (h : Inv S m args a m' r (resL S m))
    (hsz : m'.objects.size = S.bufIdx m) (hroom : P → Space sp fr m' (need2 S)) :
    OkIf P (execOps T call S.bufCopies (r, m')) fun s => ∃ t, Inv S m args a s.2 s.1 (bufL S m) ∧
      (P → Space sp fr s.2 0) ∧
      (S.buffered = true → BufAt S m s.2 s.1 t ∧ LimbsAt s.2 t (nats (selWords S.bufSel S.args 0 x))) := by
  by_cases hm : S.buffered = true
  rotate_left
  · rw [StubSig.bufCopies, ite_eq_right hm, bufL, ite_eq_right hm, execOps_nil]
    refine .ok ⟨0, h, fun hp => ?_, fun h => absurd h hm⟩
    have := hroom hp; unfold need2 at this; rwa [ite_eq_right hm] at this
  obtain ⟨h0, h31⟩ := S.okB_buf hS hm
  rw [bufL, ite_eq_left hm, StubSig.bufCopies, ite_eq_left hm]
  rw [List.cons_append, List.cons_append, List.nil_append, Mpn.ops_const, Mpn.constWord]
  have hroom' : P → Space sp fr m' (8 * S.bufLen + 16 + 0) := fun hp => by
    have := hroom hp; unfold need2 at this; rw [ite_eq_left hm] at this; exact this
  refine okIf_call [argWord (8 * S.bufLen)] (by simp [Regs.set, argWord])
    (by rw [hal]; exact alloc_run h.own (by omega) hroom') ?_
  rintro m1 rs ⟨h1, h1', -, hsp, t, hrs, h16, h64, ho⟩
  simp only at h1 h1' hsp hrs ho
  refine ⟨_, hrs, ?_⟩
  rw [hsz] at h1 ho
  have hle : m.objects.size ≤ S.bufIdx m := by unfold StubSig.bufIdx; omega
  have hfr : Fresh m t (8 * S.bufLen) := h1.fresh ho hle
  have hh : HeapHolds m1 t (8 * S.bufLen) := Mpn.Cnt.objAt_holds ho
  -- the registers and the invariant after the allocation
  have hi1 : Inv S m args a m1 ((r.set (rg .s 1) (argWord (8 * S.bufLen))).set (rg .t 0) (argPtr t))
      (S.bufIdx m :: resL S m) :=
    ⟨h1, h.regs.congr fun j _ => by simp [set_rg], fun hr => by
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h.res hr
      exact ⟨by simpa [set_rg] using g1, by simpa [set_rg] using g2, g3, g4, h1'.grow.objAt g5,
        g6.mono h1'.ext⟩⟩
  obtain ⟨r2, m2, h2, h3, h4⟩ := copyAll_run (call := call) (qd := .t) (id := 0) hT (by simp) h1.heap
    (N := S.bufLen) S.bufSel S.args 0 0 x args _ m1 [] (hx.toIn h1.ext hfr) hi1.regs rfl
    (by unfold StubSig.bufLen; omega) (by simp) (Filled.start (LiveHolds.of_heapHolds hh))
  simp only [List.nil_append] at h4
  have hlen : (nats (selWords S.bufSel S.args 0 x)).length = S.bufLen := by
    rw [nats_length, selWords_length]; rfl
  have hw : Writes m1 m2 t (8 * S.bufLen) := by have := h4.writes; rwa [hlen] at this
  rw [show (RuntimeValue.int 64 (.val (BitVec.ofNat 64 (8 * S.bufLen)))) = argWord (8 * S.bufLen) from rfl, h2]
  have hd : S.res.isArr = true → a + 8 ≤ t ∨ t + 8 * S.bufLen ≤ a := fun hr => by
    have := hi1.buf_apart ho hr
    unfold arrBytes at this; omega
  refine .ok ⟨t, (hi1.writes hinv hw hfr hd).keep h3 (by simp) (by simp) (by simp),
    fun hp => (hsp hp).congr hw.objects hw.heapLimit, fun _ => ⟨⟨(h3 .t 0 (by simp)).trans (by simp),
      Mpn.Cnt.objAt_congr ho hw.objects⟩, by rw [hlen]; exact hw.heapHolds hh, h4.limbs, h4.bytes⟩⟩

/-- The copy of the argument `j` to the object of the result, for the two modes in place. -/
theorem place_run {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    {m m' : MemoryState} (hinv : HeapInv m) {args : List RuntimeValue} {x : StubArgs S.args}
    (hx : ArgsAt m S.args x args) {r : Regs} {a t : Nat} (h : Inv S m args a m' r (bufL S m))
    (hsp : P → Space sp fr m' 0)
    (hb : S.buffered = true → BufAt S m m' r t ∧ LimbsAt m' t (nats (selWords S.bufSel S.args 0 x)))
    {j : Nat} (hj : S.inPlaceB j = true) (c : Nat) :
    OkIf P (execOps T call (copyOps (rg .x j) (rg .d 0) c S.res.len 0 0) (r, m')) fun s =>
      Inv S m args a s.2 s.1 (bufL S m) ∧ (P → Space sp fr s.2 0) ∧
      FlatAt s.2 (dstOf S a) (argWords S.args x j) ∧
      (S.buffered = true → BufAt S m s.2 s.1 t ∧ LimbsAt s.2 t (nats (selWords S.bufSel S.args 0 x))) := by
  obtain ⟨hA, ty, ht, hta, htl⟩ := S.inPlaceB_iff hj
  obtain ⟨b, hbr, hbw, hbl, hap⟩ := arg_lookup S.args 0 j x args ty (hx.toIn h.own.ext h.fresh) h.regs ht hta
  rw [Nat.zero_add] at hbr
  have hh := h.holds hA
  have hd : dstOf S a = a + 8 := by unfold dstOf; rw [ite_eq_left hA]
  obtain ⟨r1, m1, h1, h2, h3⟩ := copyOps_run (call := call) (qs := .x) (qd := .d) (is := j) (id := 0) hT
    (by simp) (by simp) h.own.heap hbw.limbs (by
      unfold Apart arrBytes at *; rw [nats_length, hbl]; omega) (N := S.res.len) c S.res.len 0 0 r m' []
    (by rw [nats_length, hbl, htl]; omega) rfl (by omega) hbr (hd ▸ (h.res hA).2.1)
    (Filled.start (LiveHolds.of_heapHolds hh))
  rw [h1]
  simp only [List.drop_zero, List.nil_append] at h3
  have hlen : (nats (argWords S.args x j)).length = S.res.len := by rw [nats_length, hbl, htl]
  have hw : Writes m' m1 (dstOf S a) (8 * S.res.len) := by have := h3.writes; rwa [hlen] at this
  have hh1 : HeapHolds m1 (dstOf S a) (8 * (argWords S.args x j).length) := by
    rw [hbl, htl]; exact hw.heapHolds hh
  refine .ok ⟨(h.writes hinv hw h.fresh fun _ => .inl (by omega)).keep h2 (by simp) (by simp) (by simp),
    fun hp => (hsp hp).congr hw.objects hw.heapLimit,
    (flatAt_iff hh1).mpr ⟨by rw [nats_length]; exact hh1, h3.limbs, h3.bytes⟩, fun hm => ?_⟩
  obtain ⟨⟨b1, b2⟩, b3⟩ := hb hm
  refine ⟨⟨(h2 .t 0 (by simp)).trans b1, Mpn.Cnt.objAt_congr b2 hw.objects⟩, hw.limbsAt b3 ?_⟩
  have := h.buf_apart b2 hA
  rw [nats_length, selWords_length, hd]
  unfold StubSig.bufLen at this; unfold arrBytes at this; omega

theorem copy_phase {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (hS : S.okB = true) (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {m m' : MemoryState} (hinv : HeapInv m) {args : List RuntimeValue} {x : StubArgs S.args}
    (hx : ArgsAt m S.args x args) {r : Regs} {a : Nat} (h : Inv S m args a m' r (resL S m))
    (hsz : m'.objects.size = S.bufIdx m) (hroom : P → Space sp fr m' (need2 S)) :
    OkIf P (execOps T call S.copies (r, m')) fun s => ∃ t, Inv S m args a s.2 s.1 (bufL S m) ∧
      (P → Space sp fr s.2 0) ∧ FlatAt s.2 (dstOf S a) (S.preload x) ∧
      (S.buffered = true → BufAt S m s.2 s.1 t ∧ LimbsAt s.2 t (nats (selWords S.bufSel S.args 0 x))) := by
  rw [StubSig.copies, execOps_append]
  refine (buf_phase hT hS hal hinv hx h hsz hroom).bind ?_
  rintro ⟨r1, m1⟩ ⟨t, h1, h2, h3⟩
  simp only [StubSig.okB, Bool.and_eq_true] at hS
  have hS := hS.2
  cases hm : S.mode with
  | direct =>
    simp only [StubSig.placeCopies, hm, StubSig.preload]
    exact .ok ⟨t, h1, h2, fun k hk => absurd hk (by simp), h3⟩
  | join =>
    simp only [StubSig.placeCopies, hm, StubSig.preload]
    exact .ok ⟨t, h1, h2, fun k hk => absurd hk (by simp), h3⟩
  | sep =>
    simp only [StubSig.placeCopies, hm, StubSig.preload]
    exact .ok ⟨t, h1, h2, fun k hk => absurd hk (by simp), h3⟩
  | inPlace j =>
    simp only [StubSig.placeCopies, hm, StubSig.preload] at hS ⊢
    exact (place_run hT hinv hx h1 h2 h3 hS _).mono fun _ h => ⟨t, h⟩
  | inPlaceSep j =>
    simp only [StubSig.placeCopies, hm, StubSig.preload] at hS ⊢
    exact (place_run hT hinv hx h1 h2 h3 hS _).mono fun _ h => ⟨t, h⟩

/-! ## Phase 3: the call -/

/-- The operands of the kernel, in the state after the copies. -/
theorem operands_run {m m' : MemoryState} {args : List RuntimeValue} {x : StubArgs S.args}
    (hx : ArgsAt m S.args x args) {r : Regs} {a t : Nat} (h : Inv S m args a m' r (bufL S m))
    (hb : S.buffered = true → BufAt S m m' r t ∧ LimbsAt m' t (nats (selWords S.bufSel S.args 0 x))) :
    ∃ r' vs, execOps T call S.addrOps (r, m') = .ok (r', m') ∧ Keep opQ r r' ∧
      S.operands.mapM (fun a => r' a.1) = some (S.dstArg (dstOf S a) ++ vs) ∧
      KInsAt m' (dstOf S a) (8 * S.res.len) (S.inputs (clampArgs S.args x)) vs ∧
      (S.apart = true → KSep (S.inputs (clampArgs S.args x)) vs) := by
  have hdst : ∀ {r' : Regs}, Keep opQ r r' →
      (if S.res.isArr then [(rg .d 0, MTy.ptr)] else [] : List MArg).mapM (fun a => r' a.1) =
        some (S.dstArg (dstOf S a)) := fun h2 => by
    unfold StubSig.dstArg dstOf
    by_cases hr : S.res.isArr = true
    · simp only [hr, ite_true]
      simp [(h2 .d 0 (by simp)).trans (h.res hr).2.1]
    · simp [hr]
  -- the buffer and the words of the result
  have hbuf : S.buffered = true → HeapHolds m' t (8 * S.bufLen) ∧
      FlatAt m' t (selWords S.bufSel S.args 0 x) ∧
      Apart t (8 * S.bufLen) (dstOf S a) (8 * S.res.len) := fun hm => by
    obtain ⟨⟨-, hbo⟩, hbl⟩ := hb hm
    have hh : HeapHolds m' t (8 * (selWords S.bufSel S.args 0 x).length) := by
      have := hbl.1; rwa [nats_length] at this
    refine ⟨by rwa [selWords_length] at hh, (flatAt_iff hh).mpr hbl, ?_⟩
    unfold Apart dstOf
    by_cases hr : S.res.isArr = true
    · have := h.buf_apart hbo hr
      rw [ite_eq_left hr]; unfold arrBytes at this; omega
    · rw [ite_eq_right hr, len_word (by simpa using hr)]; omega
  by_cases hs : S.mode.split = true
  · have hj := S.split_join hs
    have hsel := S.split_sel hs
    have hm := S.buffered_split hs
    obtain ⟨g1, g2, g3⟩ := hbuf hm
    obtain ⟨r', vs, h1, h2, -, h3, h4, h5, -⟩ := split_run (T := T) (call := call) g1 g3 S.bufSel S.args 0 0 x
      args r (hx.toIn h.own.ext h.fresh) h.regs (hb hm).1.1 (by unfold StubSig.bufLen; omega) g2
    refine ⟨r', vs, by rw [StubSig.addrOps, ite_eq_left hs]; exact h1, h2, ?_, ?_, fun _ => ?_⟩
    · unfold StubSig.operands
      rw [ite_eq_right hj, List.append_nil, hsel]
      exact mapM_append_some (hdst h2) h3
    · unfold StubSig.inputs; rw [ite_eq_right hj, hsel]; exact h4
    · unfold StubSig.inputs; rw [ite_eq_right hj, hsel]; exact h5
  obtain ⟨r', vs, h1, h2, -, h3, h4⟩ := data_run (T := T) (call := call) S.sel S.args 0 x args r
    (hx.toIn h.own.ext h.fresh) h.regs
  have hd := hdst h2
  have hsep : S.apart = true → KSep (S.inputs (clampArgs S.args x)) vs := fun ha =>
    S.kSep_apart (by simpa using hs) ha _ _
  rw [StubSig.addrOps, ite_eq_right hs]
  by_cases hm : S.mode = .join
  · obtain ⟨g1, g2, g3⟩ := hbuf (S.buffered_join hm)
    have hbr := (hb (S.buffered_join hm)).1.1
    refine ⟨r', argPtr t :: vs, h1, h2, ?_, ?_, fun ha => S.kSep_apart (by simpa using hs) ha _ _⟩
    · unfold StubSig.operands
      rw [ite_eq_left hm, List.append_assoc]
      exact mapM_append_some hd (mapM_append_some (us := [argPtr t])
        (by simp [(h2 .t 0 (by simp)).trans hbr]) h3)
    · unfold StubSig.inputs
      rw [ite_eq_left hm, selWords_clamp]
      exact ⟨⟨t, rfl, by rw [selWords_length]; exact g1, g2, by rw [selWords_length]; exact g3⟩, h4⟩
  · refine ⟨r', vs, h1, h2, ?_, ?_, hsep⟩
    · unfold StubSig.operands
      rw [ite_eq_right hm, List.append_nil]
      exact mapM_append_some hd h3
    · unfold StubSig.inputs; rw [ite_eq_right hm]; exact h4

/-! ## Phase 4: the end of the buffer -/

section
variable {m m' : MemoryState} {i a s : Nat} {ws : List UInt64}

theorem scalarAt_kill {b k w : Nat} (h : ScalarAt m b k w) (hh : HeapHolds (kill i m) b k) :
    ScalarAt (kill i m) b k w := ⟨h.1, by simpa using hh, h.2.2⟩

theorem arrAt_kill {j : Nat} (h : ArrAt m a ws) (ho : ObjAt m j a (arrBytes ws.length)) (hne : j ≠ i) :
    ArrAt (kill i m) a ws := by
  have hh := Mpn.Cnt.objAt_holds (Mpn.Cnt.objAt_kill (i := i) ho hne)
  exact ⟨hh, fun k hk => scalarAt_kill (h.words k hk) (hh.sub (by omega) (by unfold arrBytes; omega))⟩
end

/-- The result after the call. -/
def ResNow (S : StubSig) (m m' : MemoryState) (a : Nat) (r : Regs) (y : S.res.repr.α) : Prop :=
  if S.res.isArr then r (rg .o 0) = some (argPtr a) ∧ ResObj S m m' a ∧ ArrAt m' a (S.res.words y)
  else ∃ u, r (rg .u 0) = some u ∧ S.res.Out m' 0 y u

theorem out_word' : ∀ (t : WTy) {m m' : MemoryState} {d d' : Nat} {y : t.repr.α} {u : RuntimeValue},
    t.isArr = false → t.Out m d y u → t.Out m' d' y u
  | .word, _, _, _, _, _, _, _, h => h
  | .count _, _, _, _, _, _, _, _, h => h
  | .arr _ _, _, _, _, _, _, _, h, _ => by cases h

theorem out_word (hr : S.res.isArr = false) {m m' : MemoryState} {d d' : Nat} {y : S.res.repr.α}
    {u : RuntimeValue} (h : S.res.Out m d y u) : S.res.Out m' d' y u := out_word' _ hr h

theorem out_arr : ∀ (t : WTy) {m : MemoryState} {d : Nat} {y : t.repr.α} {u : RuntimeValue},
    t.isArr = true → t.Out m d y u → FlatAt m d (t.words y)
  | .word, _, _, _, _, h, _ => by cases h
  | .count _, _, _, _, _, h, _ => by cases h
  | .arr _ _, _, _, _, _, _, h => h

theorem ResNow.writes {m m' m'' : MemoryState} {a b len : Nat} {r r' : Regs} {y : S.res.repr.α}
    (h : ResNow S m m' a r y) (hw : Writes m' m'' b len)
    (hd : S.res.isArr = true → a + arrBytes S.res.len ≤ b ∨ b + len ≤ a) {qs : List Pf}
    (hk : Keep qs r r') (ho : Pf.o ∉ qs) (hu : Pf.u ∉ qs) : ResNow S m m'' a r' y := by
  unfold ResNow at *
  by_cases hr : S.res.isArr = true
  · rw [ite_eq_left hr] at h ⊢
    obtain ⟨h1, ⟨h2, h3, h4, h5⟩, h6⟩ := h
    have := hd hr
    refine ⟨(hk .o 0 ho).trans h1, ⟨h2, h3, Mpn.Cnt.objAt_congr h4 hw.objects,
      wordAt_writes hw h5 (by unfold arrBytes at this; omega)⟩, h6.writes hw ?_⟩
    rw [WTy.words_length]; omega
  · rw [ite_eq_right hr] at h ⊢
    obtain ⟨u, h1, h2⟩ := h
    exact ⟨u, (hk .u 0 hu).trans h1, out_word (by simpa using hr) h2⟩

theorem ResNow.kill {m m' : MemoryState} {a : Nat} {r r' : Regs} {y : S.res.repr.α}
    (h : ResNow S m m' a r y) {qs : List Pf} (hk : Keep qs r r') (ho : Pf.o ∉ qs) (hu : Pf.u ∉ qs) :
    ResNow S m (kill (S.bufIdx m) m') a r' y := by
  unfold ResNow at *
  by_cases hr : S.res.isArr = true
  · rw [ite_eq_left hr] at h ⊢
    obtain ⟨h1, ⟨h2, h3, h4, h5⟩, h6⟩ := h
    have hne := bufIdx_ne hr m
    have h4' := Mpn.Cnt.objAt_kill (i := S.bufIdx m) h4 hne
    refine ⟨(hk .o 0 ho).trans h1, ⟨h2, h3, h4', scalarAt_kill h5 ((Mpn.Cnt.objAt_holds h4').sub
      (Nat.le_refl _) (by unfold arrBytes; omega))⟩, arrAt_kill h6 (by rw [WTy.words_length]; exact h4) hne⟩
  · rw [ite_eq_right hr] at h ⊢
    obtain ⟨u, h1, h2⟩ := h
    exact ⟨u, (hk .u 0 hu).trans h1, out_word (by simpa using hr) h2⟩

/-- The buffer is overwritten with zeros. -/
def Wiped (S : StubSig) (m m' : MemoryState) : Prop :=
  ∃ o : MemoryObject, m'.objects[S.bufIdx m]? = some o ∧ o.size = 8 * S.bufLen ∧
    Mpn.WordBytes m' o.base.toNat (List.replicate S.bufLen 0)

theorem drop_phase (hS : S.okB = true)
    (hfr : S.buffered = true → S.rc = true → ∀ a m, call (sym "pg_free") a m = pgFreeModel a m)
    {m m' : MemoryState} (hinv : HeapInv m) {r : Regs} {a t : Nat} {y : S.res.repr.α}
    (hown : Own m m' (bufL S m)) (hres : ResNow S m m' a r y) (hb : S.buffered = true → BufAt S m m' r t) :
    OkIf P (execOps T call S.dropOps (r, m')) fun s =>
      Own m s.2 (resL S m ++ if S.buffered = true ∧ S.rc = false then [S.bufIdx m] else []) ∧
      ResNow S m s.2 a s.1 y ∧ (S.buffered = true → S.wipe = true → Wiped S m s.2) := by
  by_cases hm : S.buffered = true
  · obtain ⟨h0, h31⟩ := S.okB_buf hS hm
    obtain ⟨hbr, hbo⟩ := hb hm
    have hle : m.objects.size ≤ S.bufIdx m := by unfold StubSig.bufIdx; omega
    -- the zeros
    obtain ⟨r1, m1, h1, h2, h3, h4, h5, h6⟩ : ∃ r1 m1, execOps T call (if S.wipe then
        .const (rg .z 0) (.i 64) ((0 : Nat) : Int) :: zeroOps (rg .t 0) S.bufLen 0 else []) (r, m') =
          .ok (r1, m1) ∧ Keep [.z, .w] r r1 ∧ Own m m1 (bufL S m) ∧ ResNow S m m1 a r1 y ∧
        ObjAt m1 (S.bufIdx m) t (8 * S.bufLen) ∧ (S.wipe = true → Wiped S m m1) := by
      by_cases hw : S.wipe = true
      · have hh := Mpn.Cnt.objAt_holds hbo
        have hk0 : Keep [.z, .w] r (r.set (rg .z 0) (argWord 0)) := (Keep.refl _ r).set (by simp) _ _
        obtain ⟨r1, m1, g1, g2, g3⟩ := zeroOps_run (T := T) (call := call) (qd := .t) (id := 0) (by simp)
          hown.heap (N := S.bufLen) S.bufLen 0 (r.set (rg .z 0) (argWord 0)) m' (by omega)
          ((hk0 .t 0 (by simp)).trans hbr) (by simp) (Filled.start (LiveHolds.of_heapHolds hh))
        have gw := g3.writes
        rw [List.length_replicate] at gw
        have hk : Keep [.z, .w] r r1 := hk0.trans (g2.weaken (by simp))
        have hbo1 := Mpn.Cnt.objAt_congr hbo gw.objects
        refine ⟨r1, m1, ?_, hk, hown.writes gw (hown.fresh hbo hle) hinv, hres.writes gw (fun hr => ?_) hk
          (by simp) (by simp), hbo1, fun _ => ?_⟩
        · rw [ite_eq_left hw, Mpn.ops_const, Mpn.constWord]; exact g1
        · unfold ResNow at hres; rw [ite_eq_left hr] at hres
          obtain ⟨o, g6, -, -, g7, g8, -⟩ := hres.2.1.2.2.1
          have := hown.excl hbo hle m.objects.size o g6 (bufIdx_ne hr m) (by unfold arrBytes at g8; omega)
          omega
        · obtain ⟨o, e1, -, -, e2, e3, -⟩ := hbo1
          exact ⟨o, e1, e3, by rw [e2]; exact g3.bytes⟩
      · exact ⟨r, m', by simp [hw, execOps_nil], .refl _ _, hown, hres, hbo, fun h => absurd h hw⟩
    have hops : S.dropOps = (if S.wipe then .const (rg .z 0) (.i 64) ((0 : Nat) : Int) ::
        zeroOps (rg .t 0) S.bufLen 0 else []) ++
        (if S.rc then [.call (rg .f 0) .ptr "pg_free" [(rg .t 0, .ptr)]] else []) := by
      unfold StubSig.dropOps; rw [ite_eq_left hm]
    rw [hops, execOps_append, h1, Interp.bind_ok]
    by_cases hrc : S.rc = true
    · simp only [hrc, ite_true]
      have hbr1 : r1 (rg .t 0) = some (argPtr t) := (h2 .t 0 (by simp)).trans hbr
      refine okIf_call (Q := fun s => s = (kill (S.bufIdx m) m1, #[argPtr t])) [argPtr t] (by simp [hbr1])
        (.inr ⟨_, ?_, rfl⟩) ?_
      · rw [hfr hm hrc]
        exact pgFree_at h5 (by omega) (h3.uniq h5 hle (by omega))
      · rintro m2 rs hq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
        refine ⟨_, rfl, ?_⟩
        rw [execOps_nil]
        refine .ok ⟨?_, h4.kill (qs := [.f]) ((Keep.refl _ r1).set (by simp) _ _) (by simp) (by simp),
          fun _ hw => ?_⟩
        · refine h3.kill hle fun k hk => ?_
          unfold bufL at hk; rw [ite_eq_left hm] at hk
          rcases List.mem_cons.mp hk with rfl | hk
          · exact .inl rfl
          · exact .inr (List.mem_append_left _ hk)
        · obtain ⟨o, e1, e2, e3⟩ := h6 hw
          refine ⟨{ o with live := false }, ?_, e2, e3⟩
          rw [Mpn.Cnt.kill_get, ite_eq_left rfl, e1]; rfl
    · simp only [hrc, Bool.false_eq_true, ite_false, execOps_nil]
      refine .ok ⟨h3.sub fun k hk => ?_, h4, fun _ => h6⟩
      unfold bufL at hk; rw [ite_eq_left hm] at hk
      rw [ite_eq_left ⟨hm, trivial⟩]
      rcases List.mem_cons.mp hk with rfl | hk
      · simp
      · exact List.mem_append_left _ hk
  · have hops : S.dropOps = [] := by unfold StubSig.dropOps; rw [ite_eq_right hm]
    rw [hops, execOps_nil]
    refine .ok ⟨hown.sub fun k hk => ?_, hres, fun h => absurd h hm⟩
    unfold bufL at hk; rw [ite_eq_right hm] at hk
    exact List.mem_append_left _ hk

/-! ## The block -/

/-- **The run of the block**, from a memory `m` in which the arguments are. -/
theorem stub_body {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (hS : S.okB = true) (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hfr : S.buffered = true → S.rc = true → ∀ a m, call (sym "pg_free") a m = pgFreeModel a m)
    {k : String} {dom : StubArgs S.args → Prop} {f : StubArgs S.args → S.res.repr.α} {m : MemoryState}
    (hk : ∀ m', Own m m' (bufL S m) → S.KernelAt k dom f call m')
    (ht : P → ∀ m', Own m m' (bufL S m) → StackRoom sp fr m' → ∀ dst x vs, dom x → S.KernelPre m' dst x vs →
      ∃ r, call (sym k) (S.dstArg dst ++ vs).toArray m' = .ok r)
    (hinv : HeapInv m) (hroom : P → Space sp fr m S.need)
    {args : List RuntimeValue} {x : StubArgs S.args} (hd : dom (clampArgs S.args x))
    (hx : ArgsAt m S.args x args) {r : Regs} (hr : RegsArgs r 0 args) :
    OkIf P (execOps T call (S.ops k) (r, m)) fun s =>
      ∃ rv, s.1 S.retArg.1 = some rv ∧ S.Post m (f (clampArgs S.args x)) (s.2, #[rv]) := by
  unfold StubSig.ops
  rw [execOps_append]
  refine (alloc_phase hS hal hinv hr hroom).bind ?_
  rintro ⟨r1, m1⟩ ⟨a, h1, hsz, hrm⟩
  rw [execOps_append]
  refine (copy_phase hT hS hal hinv hx h1 hsz hrm).bind ?_
  rintro ⟨r2, m2⟩ ⟨t, h2, hspc, hpre, hbuf⟩
  simp only at h2 hspc hpre hbuf
  obtain ⟨r3, vs, h3, hk3, hops, hins, hsep⟩ := operands_run (T := T) (call := call) hx h2 hbuf
  rw [execOps_append, h3, Interp.bind_ok]
  have h3' := h2.keep hk3 (by simp) (by simp) (by simp)
  have hp2 : S.KernelPre m2 (dstOf S a) (clampArgs S.args x) vs :=
    ⟨h2.holds, hins, by rw [S.preload_clamp]; exact hpre, hsep⟩
  refine okIf_call _ hops (.of (hk m2 h2.own _ _ vs hd hp2) fun hp =>
    ht hp m2 h2.own (hspc hp).stack _ _ vs hd hp2) ?_
  rintro m4 rs ⟨hw, u, hrs, hout⟩
  simp only at hw hrs hout
  refine ⟨u, hrs, ?_⟩
  have hk4 : Keep [.u] r3 (r3.set (rg .u 0) u) := (Keep.refl _ r3).set (by simp) _ _
  have h4 := (h3'.writes hinv hw h2.fresh fun hr => .inl (by unfold dstOf; rw [ite_eq_left hr]; omega)).keep
    hk4 (by simp) (by simp) (by simp)
  have hres : ResNow S m m4 a (r3.set (rg .u 0) u) (f (clampArgs S.args x)) := by
    unfold ResNow
    by_cases hA : S.res.isArr = true
    · rw [ite_eq_left hA]
      obtain ⟨g1, -, g3⟩ := h4.res hA
      refine ⟨g1, g3, ?_, ?_⟩
      · rw [WTy.words_length]; exact Mpn.Cnt.objAt_holds g3.2.2.1
      · unfold dstOf at hout; rw [ite_eq_left hA] at hout
        exact out_arr S.res hA hout
    · rw [ite_eq_right hA]
      exact ⟨u, by simp, out_word (by simpa using hA) hout⟩
  refine (drop_phase (t := t) hS hfr hinv h4.own hres fun hm => ?_).mono ?_
  · obtain ⟨⟨g1, g2⟩, -⟩ := hbuf hm
    exact ⟨(hk4 .t 0 (by simp)).trans ((hk3 .t 0 (by simp)).trans g1), Mpn.Cnt.objAt_congr g2 hw.objects⟩
  · rintro ⟨r5, m5⟩ ⟨g1, g2, g3⟩
    simp only at g1 g2 g3
    unfold ResNow at g2
    by_cases hA : S.res.isArr = true
    · rw [ite_eq_left hA] at g2
      obtain ⟨e1, ⟨e2, e3, e4, e5⟩, e6⟩ := g2
      refine ⟨argPtr a, by unfold StubSig.retArg; rw [ite_eq_left hA]; exact e1, g1, ⟨_, rfl, ?_⟩, g3⟩
      unfold StubSig.ResAt; rw [ite_eq_left hA]
      exact ⟨a, rfl, e2, e3, e4, e5, e6⟩
    · rw [ite_eq_right hA] at g2
      obtain ⟨u', e1, e2⟩ := g2
      refine ⟨u', by unfold StubSig.retArg; rw [ite_eq_right hA]; exact e1, g1, ⟨_, rfl, ?_⟩, g3⟩
      unfold StubSig.ResAt; rw [ite_eq_right hA]; exact e2

end PureVeir.Proof.Prim
