module

public import PureVeir.Proof.ArrMain.Updates
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic

/-!
# The runs of the entries that make an array

* `Cell.toStA`: a filled cell enters the heap;
* `rep_loop`, `run_repl`: `Array.replicate`, one more reference to the value for each element;
* `run_empty`: `Array.mkEmpty` and `Array.emptyWithCapacity`; the capacity is any word.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Arr

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free.Reu (rankAny Held Keep SVal SVals SVals_iff CntR CntBound total_sublist)

attribute [local instance] rankAny

variable [NumM] [LiveB] {R : RtCtx} {K U G : List CEnt} {D Tx Tk Tf : List Nat} {m₀ m M : MemoryState} {e : CEnt}
  {T : MTy → TypeAttr} {E : CallOracle}

/-- **A filled cell enters the heap** as an array of count 1. -/
theorem Cell.toStA [HasArr] (h : Cell K [] U D m₀ m G Tk e) (hp : Tk = e.ws ++ Tf) {n cap : Nat} (hn : e.ws.length = n)
    (hh : Hdr m e n cap) (hl : n ≤ cap) (hs : Slots m e n) :
    StA K U D m₀ m (e :: G) (e.a :: Tf) ∧ ArrObjAt m₀ e.a e.ws ∧ total (e :: G) (e.a :: Tf) = total G Tk + 1 := by
  subst hp hn
  obtain ⟨a1, a2, -, a4, a5⟩ := h.enter hh hl hs
  exact ⟨⟨h.view, h.inv, a1, a2⟩, a4, a5⟩

/-! ## `Array.replicate` -/

/-- The state at the head of the loop after `i` elements. -/
structure RpSt (K U G : List CEnt) (Tx : List Nat) (M : MemoryState) (e : CEnt) (v n i : Nat) (regs : Regs)
    (m : MemoryState) : Prop where
  b : regs "b" = some (wptr e.a)
  nn : regs "n" = some (w64 n)
  x2 : regs "x2" = some (wptr v)
  cell : ∃ D m₀, Cell K [] U D m₀ m G (List.replicate i v ++ v :: Tx) e ∧ Keep G ((v :: Tx) ++ G.map CEnt.a) M G m₀
  hdr : Hdr m e n n
  slots : Slots m e i

def rCp : MBlock := ArrFn.blk "cp" [("i", .i 64)] [.icmp "t" 6 (.i 64) "i" "n"] (.condBr "t" "body" [] "fin" [])
def rBody : MBlock :=
  ArrFn.blk "body" [] [.gep "gd" "b" 24, .const "ge" (.i 64) 8, .binop "go" "mul" (.i 64) "i" "ge", .gepDyn "gp" "gd" "go",
    .store "x2" .ptr "gp", .call "w1" .ptr "pg_inc" [("x2", .ptr)], .const "one" (.i 64) 1,
    .binop "i1" "add" (.i 64) "i" "one"] (.br "cp" [("i1", .i 64)])
def rFin : MBlock := ArrFn.blk "fin" [] [.call "r1" .ptr "pg_dec" [("x2", .ptr)]] (.ret ("b", .ptr))

/-- **The loop** writes the elements that are left. -/
theorem rep_loop (hI : IncOK E) {bs : List MBlock} (bcp : blockOf bs "cp" = some rCp)
    (bbody : blockOf bs "body" = some rBody) (bfin : blockOf bs "fin" = some rFin) {v n : Nat} (hv : v < 2 ^ 64)
    (hew : e.ws = List.replicate n v) {Q : RuntimeValue × MemoryState → Prop}
    (hfin : ∀ regs m, RpSt K U G Tx M e v n n regs m → ∀ f, OkOrFail (runFrom T E bs f rFin.ops.toList rFin.term regs m) Q) :
    ∀ (r i : Nat), i + r = n → ∀ regs m, RpSt K U G Tx M e v n i regs m → regs "i" = some (w64 i) →
      ∀ f, OkOrFail (runFrom T E bs f rCp.ops.toList rCp.term regs m) Q := by
  have hel : e.ws.length = n := by rw [hew]; simp
  intro r
  induction r with
  | zero =>
    intro i hi regs m h hri
    obtain rfl : i = n := by omega
    obtain ⟨D, m₀, hc, -⟩ := h.cell
    have hclt := hc.lt
    have hcs : e.s = 24 + 8 * i := h.hdr.len
    refine rf_cond bbody bfin rfl rfl (ops_step (op_lt hri h.nn (by omega) (by omega)) (ops_nil
      ⟨i < i, inferInstance, by simp, fun hh => absurd hh (Nat.lt_irrefl _), fun _ => ?_⟩))
    exact hfin _ _ { h with b := by simp [regs_set_apply, h.b], nn := by simp [regs_set_apply, h.nn],
                            x2 := by simp [regs_set_apply, h.x2] }
  | succ r ih =>
    intro i hi regs m h hri
    obtain ⟨D, m₀, hc, hK⟩ := h.cell
    have hclt := hc.lt
    have hcs : e.s = 24 + 8 * n := h.hdr.len
    have hne0 := hc.ne0
    have hin : i < e.ws.length := by omega
    have hw : e.ws[i] = v := by simp [hew]
    refine rf_cond bbody bfin rfl rfl (ops_step (op_lt hri h.nn (by omega) (by omega)) (ops_nil
      ⟨i < n, inferInstance, by simp, fun _ => ?_, fun hh => absurd (by omega) hh⟩))
    obtain ⟨r₁, hf₁, hp₁, hs₁⟩ := slot_run (T := T) (call := E) (a := "b") (i := "i") (d := "gd") (c := "ge") (o := "go")
      (p := "gp") (m := m) (b := e.a) (k := i) (regs := regs.set "t" (.int 1 (.val (if i < n then 1#1 else 0#1))))
      (by omega) (by simp [regs_set_apply, h.b]) (by simp [regs_set_apply, hri]) (by decide)
    have g1 : r₁ "b" = some (wptr e.a) := (hf₁ _ (by decide)).trans (by simp [regs_set_apply, h.b])
    have g2 : r₁ "n" = some (w64 n) := (hf₁ _ (by decide)).trans (by simp [regs_set_apply, h.nn])
    have g3 : r₁ "x2" = some (wptr v) := (hf₁ _ (by decide)).trans (by simp [regs_set_apply, h.x2])
    have g4 : r₁ "i" = some (w64 i) := (hf₁ _ (by decide)).trans (by simp [regs_set_apply, hri])
    obtain ⟨m', hst, hH', hS', -, m₀', hc', hK'⟩ := hc.slot h.hdr (by omega) h.slots hin (by rw [hw]; exact hv)
    rw [hw] at hst
    have hK₂ : Keep G ((v :: Tx) ++ G.map CEnt.a) M G m₀' := hK.trans hK' fun q hq => by
      rcases List.mem_append.mp hq with hq | hq
      · exact List.mem_append_left _ (List.mem_append_right _ hq)
      · exact List.mem_append_right _ hq
    refine rf_br bcp ?_
    show OkOrFail (execOps T E (.gep "gd" "b" 24 :: .const "ge" (.i 64) 8 :: .binop "go" "mul" (.i 64) "i" "ge" ::
      .gepDyn "gp" "gd" "go" :: [.store "x2" .ptr "gp", .call "w1" .ptr "pg_inc" [("x2", .ptr)], .const "one" (.i 64) 1,
      .binop "i1" "add" (.i 64) "i" "one"]) (_, m)) _
    rw [hs₁]
    refine ops_step (op_store g3 hp₁ hst) (ops_call (vs := [wptr v]) (by simp [g3])
      ((hc'.inc hI (List.mem_append_left _ (by simp)) hv hH' (by omega) hS').mono ?_))
    rintro x ⟨hx, ⟨D', hc''⟩, -, hH'', hS''⟩
    refine ⟨_, hx, ops_step (r₁ := (r₁.set "w1" (wptr v)).set "one" (w64 1)) rfl (ops_step (op_add (x := i) (y := 1)
      (by simp [regs_set_apply, g4]) (by simp)) (ops_nil ⟨[w64 (i + 1)], _, by simp, rfl, ih (i + 1) (by omega) _ x.1 ?_
      (by simp)⟩))⟩
    exact ⟨by simp [regs_set_apply, g1], by simp [regs_set_apply, g2], by simp [regs_set_apply, g3], ⟨D', m₀', hc'', hK₂⟩,
      hH'', hS''⟩

/-- `Array.replicate`: a number of elements above `arrMax` stops the run. -/
theorem run_repl [HasArr] [CntR R] [CntBound] {wo : Arena.W}
    (hal : ∀ a m, E (sym "pg_alloc") a m = pgAlloc a (Arena.padO wo m)) (hI : IncOK E) (hD : DecOK E) {vv : IVal}
    {x0 i v j k F : Nat} (h : StA K U D m₀ m G (v :: Tx)) (hv : RObj R.arrs m₀ vv v) (hsv : SVal vv) (hvlt : v < 2 ^ 64)
    (hi : RObj R.arrs m₀ (.num j) i) (hilt : i < 2 ^ 64) (hk : total G (v :: Tx) + (j + k) < CntBound.W) (name : String) :
    OkOrFail (runFuncCFG T E F (ArrFn.replFn name) #[wptr x0, wptr i, wptr v] m)
      fun r => ∃ p, r.2 = #[wptr p] ∧ ObjRet R K G Tx m₀ k (Impure.arrI (List.replicate j vv)) p r.1 := by
  have h := h.depth (m.depth + 1)
  have bbig : blockOf (ArrFn.replFn name).blocks "big" = some ArrFn.big := rfl
  have bbox : blockOf (ArrFn.replFn name).blocks "box" = some (ArrFn.blk "box" [] [.binop "n" "lshr" (.i 64) "xi" "one0",
    .const "lim" (.i 64) arrMax, .icmp "l" 7 (.i 64) "n" "lim"] (.condBr "l" "new" [] "big" [])) := rfl
  have bnew : blockOf (ArrFn.replFn name).blocks "new" = some (ArrFn.blk "new" [] (ArrFn.newOps "n" "n")
    (.br "cp" [("z", .i 64)])) := rfl
  have bcp : blockOf (ArrFn.replFn name).blocks "cp" = some rCp := rfl
  have bbody : blockOf (ArrFn.replFn name).blocks "body" = some rBody := rfl
  have bfin : blockOf (ArrFn.replFn name).blocks "fin" = some rFin := rfl
  refine run_fn (regs := regs3 (wptr x0) (wptr i) (wptr v)) rfl rfl (rf_cond bbox bbig rfl rfl ?_ F)
  obtain ⟨r₁, hf₁, hxi, ho, hb, hs₁⟩ := box_run (T := T) (E := E) (m := { m with depth := m.depth + 1 }) (x := "x1") (p := i)
    (regs := regs3 (wptr x0) (wptr i) (wptr v)) (by simp [regs3, regs_set_apply]) hilt
  have h2 : r₁ "x2" = some (wptr v) := (hf₁ _ (by decide)).trans (by simp [regs3, regs_set_apply])
  refine ops_done (regs' := r₁) (m' := { m with depth := m.depth + 1 }) ?_
    ⟨i % 2 = 1, inferInstance, hb, fun hodd => ?_, fun _ => big_run hal⟩
  · show execOps T E (ArrFn.boxTest "x1") _ = _
    rw [← List.append_nil (ArrFn.boxTest "x1"), hs₁]; rfl
  have hij : i / 2 = j ∧ j < 2 ^ 63 := by rcases num_word hi with h | h <;> omega
  refine rf_cond bnew bbig rfl rfl (ops_step (op_shr hxi ho hilt) (ops_step (r₁ := (r₁.set "n" (w64 (i / 2))).set "lim"
    (w64 arrMax)) rfl (ops_step (op_le (k := j) (L := arrMax) (by simp [regs_set_apply, hij.1]) (by simp) (by omega)
    (by decide)) (ops_nil ⟨j ≤ arrMax, inferInstance, by simp, fun hj => ?_, fun _ => big_run hal⟩))))
  have hj' : j ≤ 2 ^ 31 := hj
  refine rf_br bcp ((new_run (nv := j) (cap := j) hal (by simp [regs_set_apply, hij.1]) (by simp [regs_set_apply, hij.1])
    (by decide) (by decide) (by omega) (by omega) (ws := List.replicate j v)
    (fun w hw => (List.eq_of_mem_replicate hw) ▸ hvlt) h.view h.inv h.heap h.closed).mono ?_)
  rintro ⟨r, m1⟩ ⟨e, D', m₀', hr, hb, hz, hew, hc, hH, hK, -⟩
  replace hr : ∀ x, x ∉ newRegs → r x = _ := hr
  replace hb : r "b" = some (wptr e.a) := hb
  replace hz : r "z" = some (w64 0) := hz
  refine ⟨[w64 0], r.set "i" (w64 0), by simp [hz], rfl, rep_loop (K := K) (U := e :: U) (G := G) (Tx := Tx) (M := m₀)
    (e := e) hI bcp bbody bfin hvlt hew ?_ j 0 (by omega) _ m1 ⟨?_, ?_, ?_, ⟨D', m₀', by simpa using hc, hK⟩, hH,
    fun k _ hk => absurd hk (Nat.not_lt_zero _)⟩ (by simp)⟩
  · intro regs m' hst f
    obtain ⟨D₁, m₁, hc₁, hK₁⟩ := hst.cell
    obtain ⟨hS, hobj, htot⟩ := hc₁.toStA (Tf := v :: Tx) (by rw [hew]) (by rw [hew]; simp) hst.hdr (Nat.le_refl _) hst.slots
    have hval : RObj R.arrs m₁ (Impure.arrI (List.replicate j vv)) e.a :=
      robj_new h.view h.heap h.closed hK₁ (arrOfI?_arrI _)
        (sVal_arrI ((SVals_iff _).mpr fun x hx => (List.eq_of_mem_replicate hx) ▸ hsv))
        (rxl_iff.mpr ⟨by simp, fun a h1 h2 => by simpa using arrs_iff.mp hv⟩)
        (fun w hw => .root w (by rw [List.eq_of_mem_replicate hw]; exact List.mem_cons_self)) (hew ▸ hobj)
    have hS' := hS.perm (List.Perm.swap v e.a Tx)
    have helt := hc₁.lt
    refine rf_ret (ops_call (vs := [wptr v]) (by simp [hst.x2]) ((hS'.dec hD hvlt).mono ?_)) f
    rintro x ⟨hx, D₂, G', hsub, hS₂⟩
    refine ⟨_, hx, ops_nil ⟨wptr e.a, by simp [regs_set_apply, hst.b], e.a, rfl, by omega, _, D₂, m₁, G', hS₂,
      hS'.keepDec hS₂ hsub ((hK₁.mono fun _ he => List.mem_cons_of_mem _ he).mono_T fun a ha =>
        List.mem_append_left _ (List.mem_cons_of_mem _ ha)) (fun q hq => List.mem_cons_of_mem _ hq), hval, ?_⟩⟩
    have := total_sublist hsub (e.a :: Tx)
    simp only [total, List.length_cons, List.length_append, List.length_replicate] at this htot hk ⊢
    omega
  · simp [regs_set_apply, hb]
  · rw [regs_set_apply, ite_eq_right (by decide), hr _ (by decide)]; simp [regs_set_apply, hij.1]
  · rw [regs_set_apply, ite_eq_right (by decide), hr _ (by decide)]; simp [regs_set_apply, h2]

/-! ## The empty arrays -/

/-- `Array.mkEmpty` and `Array.emptyWithCapacity`: the capacity is any word. -/
theorem run_empty [HasArr] [CntR R] [CntBound] {wo : Arena.W}
    (hal : ∀ a m, E (sym "pg_alloc") a m = pgAlloc a (Arena.padO wo m)) {x0 i k F : Nat} (h : StA K U D m₀ m G Tx)
    (hilt : i < 2 ^ 64) (hk : total G Tx + (1 + k) < CntBound.W) (name : String) :
    OkOrFail (runFuncCFG T E F (ArrFn.emptyFn name) #[wptr x0, wptr i] m)
      fun r => ∃ p, r.2 = #[wptr p] ∧ ObjRet R K G Tx m₀ k (Impure.arrI []) p r.1 := by
  have h := h.depth (m.depth + 1)
  have bnone : blockOf (ArrFn.emptyFn name).blocks "none" = some (ArrFn.blk "none" [] [] (.br "new" [("z0", .i 64)])) := rfl
  have bbox : blockOf (ArrFn.emptyFn name).blocks "box" = some (ArrFn.blk "box" [] [.binop "c" "lshr" (.i 64) "xi" "one0",
    .const "lim" (.i 64) arrMax, .icmp "l" 7 (.i 64) "c" "lim"] (.condBr "l" "some" [] "none" [])) := rfl
  have bsome : blockOf (ArrFn.emptyFn name).blocks "some" = some (ArrFn.blk "some" [] [] (.br "new" [("c", .i 64)])) := rfl
  have bnew : blockOf (ArrFn.emptyFn name).blocks "new" = some (ArrFn.blk "new" [("cn", .i 64)] (ArrFn.newOps "z0" "cn")
    (.ret ("b", .ptr))) := rfl
  -- the block `new`
  have hnew : ∀ cap, cap ≤ 2 ^ 31 → ∀ regs : Regs, regs "z0" = some (w64 0) → regs "cn" = some (w64 cap) → ∀ f,
      OkOrFail (runFrom T E (ArrFn.emptyFn name).blocks f (ArrFn.newOps "z0" "cn") (.ret ("b", .ptr)) regs
        { m with depth := m.depth + 1 }) (RetQ R K G Tx m₀ k (Impure.arrI [])) := fun cap hcap regs hz hcn f => by
    refine rf_ret ((new_run (nv := 0) (cap := cap) hal hz hcn (by decide) (by decide) (by omega) (by omega) (ws := [])
      (List.forall_mem_nil _) h.view h.inv h.heap h.closed).mono ?_) f
    rintro ⟨r, m1⟩ ⟨e, D', m₀', -, hb, -, hew, hc, hH, hK, -⟩
    obtain ⟨hS, hobj, htot⟩ := hc.toStA (Tf := Tx) (by rw [hew]; rfl) (by rw [hew]; rfl) hH (Nat.zero_le _)
      (fun k _ hk => absurd hk (Nat.not_lt_zero _))
    have helt := hc.lt
    exact ⟨_, hb, e.a, rfl, by omega, _, D', m₀', e :: G, hS, (hK.mono fun _ he => List.mem_cons_of_mem _ he).mono_T
      fun a ha => List.mem_append_left _ ha, arrs_iff.mpr (.arr (arrOfI?_arrI _) hobj (hew ▸ rxl_iff.mpr
        ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)), by omega⟩
  have hnone : ∀ regs : Regs, regs "z0" = some (w64 0) → ∀ f, OkOrFail (runFrom T E (ArrFn.emptyFn name).blocks f []
      (.br "new" [("z0", .i 64)]) regs { m with depth := m.depth + 1 }) (RetQ R K G Tx m₀ k (Impure.arrI [])) :=
    fun regs hz f => rf_br bnew (ops_nil ⟨[w64 0], regs.set "cn" (w64 0), by simp [hz], rfl,
      hnew 0 (by omega) _ (by simp [regs_set_apply, hz]) (by simp)⟩) f
  refine run_fn (regs := regs2 (wptr x0) (wptr i)) rfl rfl (rf_cond bbox bnone rfl rfl ?_ F)
  obtain ⟨r₁, hf₁, hxi, ho, hb, hs₁⟩ := box_run (T := T) (E := E) (m := { m with depth := m.depth + 1 }) (x := "x1") (p := i)
    (regs := regs2 (wptr x0) (wptr i)) (by simp [regs2, regs_set_apply]) hilt
  show OkOrFail (execOps T E (ArrFn.boxTest "x1" ++ [.const "z0" (.i 64) 0]) _) _
  rw [hs₁]
  refine ops_step (r₁ := r₁.set "z0" (w64 0)) rfl (ops_nil ⟨i % 2 = 1, inferInstance,
    by simp only [regs_set_apply]; exact hb, fun hodd => ?_, fun _ => hnone _ (by simp)⟩)
  refine rf_cond bsome bnone rfl rfl (ops_step (op_shr (p := i) (by simp [regs_set_apply, hxi]) (by simp [regs_set_apply, ho])
    hilt) (ops_step (r₁ := ((r₁.set "z0" (w64 0)).set "c" (w64 (i / 2))).set "lim" (w64 arrMax)) rfl
    (ops_step (op_le (k := i / 2) (L := arrMax) (by simp [regs_set_apply]) (by simp) (by omega) (by decide)) (ops_nil
      ⟨i / 2 ≤ arrMax, inferInstance, by simp, fun hj => ?_, fun _ => hnone _ (by simp [regs_set_apply])⟩))))
  have hj' : i / 2 ≤ 2 ^ 31 := hj
  exact rf_br bnew (ops_nil ⟨[w64 (i / 2)], _, by simp [regs_set_apply], rfl,
    hnew (i / 2) hj' _ (by simp [regs_set_apply]) (by simp)⟩)

end PureVeir.Proof.RcMain.Free.Arr
