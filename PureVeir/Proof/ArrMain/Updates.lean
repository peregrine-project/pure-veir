module

public import PureVeir.Proof.ArrMain.Reads
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic

/-!
# The runs of the entries that change an array

* `pop_robj`, `pop_of_excl`: the removal of the last element, on values and from the contracts;
* `write_run`, `keep_run`: the code `writeOps`, and the block `out` of an index out of bounds;
* `run_set4`, `run_set5`, `run_uset`, `run_push`, `run_pop`: `Array.set!`, `Array.set`, `Array.uset`, `Array.push`,
  `Array.pop`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Arr

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free.Reu (rankAny Held Keep SVal SVals SVals_iff CntR CntBound total_sublist)

attribute [local instance] rankAny

/-! ## Operations -/

section
variable {T : MTy → TypeAttr} {E : CallOracle} {regs : Regs} {m m' : MemoryState}

theorem op_store {v fp : String} {ty : MTy} {rv : RuntimeValue} {q : Nat} (hv : regs v = some rv)
    (hp : regs fp = some (wptr q)) (hs : m.llvmStore (ptrAt q) rv = .ok m') :
    execOp T E (.store v ty fp) (regs, m) = .ok (regs, m') := by
  simp only [execOp, hv, hp, wptr, hs]; rfl

theorem op_gep {d a : String} {b k : Nat} (ha : regs a = some (wptr b)) (hb : b < 2 ^ 64) :
    execOp T E (.gep d a (k : Int)) (regs, m) = .ok (regs.set d (wptr (b + k)), m) := by
  simp only [execOp, ha, wptr]
  rw [gepSem_nat, ptrAt_add' hb]
end

variable [NumM] [LiveB] {R : RtCtx} {K U G : List CEnt} {D Tx Tk : List Nat} {m₀ m : MemoryState}
  {T : MTy → TypeAttr} {E : CallOracle}

omit [NumM] [LiveB] in
/-- The array as the canonical value of its elements. -/
theorem ArrV.val {xs : List IVal} {a : Nat} {g : CEnt} (h : ArrV R G Tk m₀ m xs a g) : RObj R.arrs m₀ (Impure.arrI xs) a :=
  arrs_iff.mpr (.arr (arrOfI?_arrI _) (h.addr ▸ h.obj) h.rel)

omit [NumM] [LiveB] in
theorem ArrV.room {xs : List IVal} {a : Nat} {g : CEnt} (h : ArrV R G Tk m₀ m xs a g) :
    a + 24 < 2 ^ 64 ∧ a ≠ 0 := by
  have h1 := h.arr.size
  have h2 := h.arr.lt
  have h3 := h.arr.ne0
  have h4 := h.addr
  omega

/-! ## The removal of the last element -/

/-- **`Array.pop` in place on the main heap**, for an array of count 1 that is not empty. -/
theorem pop_robj [HasArr] [CntR R] {va : IVal} {xs : List IVal} {a : Nat}
    (h : StA K U D m₀ m G (a :: Tk)) (hx : arrOfI? va = some xs) (ha : RObj R.arrs m₀ va a) (hsa : SVal va)
    (hne : xs ≠ []) (hc : BytesVal m a 4 1) :
    ∃ m' old, PtrAt m (a + arrDataOff (xs.length - 1)) old ∧
      m.llvmStore (ptrAt (a + 8)) (w64 (xs.length - 1)) = .ok m' ∧
      ∃ (m₀' : MemoryState) (U' G' : List CEnt), StA K U' D m₀' m' G' (a :: old :: Tk) ∧ Keep G Tk m₀ G' m₀' ∧
        RObj R.arrs m₀' (Impure.arrI xs.dropLast) a ∧ total G' (a :: old :: Tk) = total G (a :: Tk) := by
  obtain ⟨g, hg, rfl, hobj, hxs, hA⟩ := h.arr hx ha (.inr (by simp))
  have h1 : refs G (g.a :: Tk) g.a = 1 := BytesVal.unique_le4 (by omega) hA.count hc
  have hl := hxs.length
  have hrx := (SVals_iff xs).mp (sVals_arr hx hsa)
  have hpos : 0 < xs.length := List.length_pos_iff.mpr hne
  have hk : g.ws ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨m', hs, m₀', U', G', e, -, -, -, h', hK, hobj', htot, hvals⟩ := h.pop (R := R) hg h1 hobj hk
  have hpt := (Src.of_cArr hA).ptr (k := xs.length - 1) (by omega)
  refine ⟨m', g.ws.getLast hk, ?_, by rw [hl]; exact hs, m₀', U', G', h', hK, ?_, htot⟩
  · rw [List.getLast_eq_getElem]
    simpa only [hl] using hpt
  · refine arrs_iff.mpr (.arr (arrOfI?_arrI _) hobj' (rxl_iff.mpr ⟨by simp [hl], fun j h2 h3 => ?_⟩))
    simp only [List.length_dropLast] at h2 h3
    rw [List.getElem_dropLast, List.getElem_dropLast]
    exact arrs_iff.mp (hvals _ _ (hrx _ (List.getElem_mem (by omega)))
      (List.mem_append_left _ (List.getElem_mem (by omega)))
      (arrs_iff.mpr ((rxl_iff.mp hxs).2 j (by omega) (by omega))))

/-- **`Array.pop` from the contracts**: `pg_arr_excl`, the store of the size, `pg_dec` on the last element. -/
theorem pop_of_excl [HasArr] [CntR R] (hE : ExclOK R E) (hD : DecOK E) {va : IVal} {xs : List IVal} {a : Nat}
    (h : StA K U D m₀ m G (a :: Tx)) (hx : arrOfI? va = some xs) (ha : RObj R.arrs m₀ va a) (hsa : SVal va)
    (halt : a < 2 ^ 64) (hne : xs ≠ []) :
    OkOrFail (E (sym "pg_arr_excl") #[wptr a, w64 0] m) fun r => ∃ p, r.2 = #[wptr p] ∧ p + 24 < 2 ^ 64 ∧
      ∃ m' old, PtrAt r.1 (p + arrDataOff (xs.length - 1)) old ∧
        r.1.llvmStore (ptrAt (p + 8)) (w64 (xs.length - 1)) = .ok m' ∧
        OkOrFail (E (sym "pg_dec") #[wptr old] m') fun r' => r'.2 = #[wptr old] ∧
          ∃ (U' : List CEnt) (D' : List Nat) (m₀' : MemoryState) (G' : List CEnt),
            StA K U' D' m₀' r'.1 G' (p :: Tx) ∧ Keep G Tx m₀ G' m₀' ∧
            RObj R.arrs m₀' (Impure.arrI xs.dropLast) p ∧ total G' (p :: Tx) ≤ total G (a :: Tx) + xs.length := by
  refine (hE K U G Tx a 0 va xs m m₀ D h hx ha hsa halt (by omega)).mono ?_
  rintro r ⟨p, hr, hp, -, U₁, D₁, m₁, G₁, cap, h₁, hK₁, ha₁, hc, -, -, ht₁⟩
  obtain ⟨g, hA⟩ := h₁.arrV hx ha₁ (.inr (by simp))
  obtain ⟨m', old, hold, hs, m₂, U₂, G₂, h₂, hK₂, ha₂, ht₂⟩ := pop_robj h₁ hx ha₁ hsa hne hc
  refine ⟨p, hr, hA.room.1, m', old, hold, hs, ?_⟩
  have h₂' := h₂.perm (List.Perm.swap old p Tx)
  refine (h₂'.dec hD (by simpa using hold.1)).mono ?_
  rintro r' ⟨hr', D', G', hsub, h₃⟩
  refine ⟨hr', U₂, D', m₂, G', h₃, h₂'.keepDec h₃ hsub (hK₁.trans hK₂ fun q hq => hq)
    (fun q hq => List.mem_cons_of_mem _ hq), ha₂, ?_⟩
  have := total_sublist hsub (p :: Tx)
  simp only [total, List.length_cons] at this ht₁ ht₂ ⊢
  omega

/-! ## Common parts of the updates -/

/-- **The write** `writeOps` and the return, for an index in bounds. -/
theorem write_run [HasArr] [CntR R] [CntBound] (hT : RcLink.TOK T) (hX : ExclOK R E) (hD : DecOK E) {va vv : IVal}
    {xs : List IVal} {a v i k : Nat} (h : StA K U D m₀ m G (a :: v :: Tx)) (hx : arrOfI? va = some xs)
    (ha : RObj R.arrs m₀ va a) (hv : RObj R.arrs m₀ vv v) (hsa : SVal va) (hsv : SVal vv) (halt : a < 2 ^ 64)
    (hvlt : v < 2 ^ 64) (hi : i < xs.length) (hk : total G (a :: v :: Tx) + (xs.length + k) < CntBound.W)
    {j : String} (hj : j ∉ ["z0", "a1", "fd", "fe"]) {regs : Regs} (h1 : regs "x1" = some (wptr a))
    (hix : regs j = some (w64 i)) (h3 : regs "x3" = some (wptr v)) {bs : List MBlock} (f : Nat) :
    OkOrFail (runFrom T E bs f (ArrFn.writeOps "x1" j "x3") (.ret ("a1", .ptr)) regs m)
      (RetQ R K G Tx m₀ k (Impure.arrI (xs.set i vv))) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  refine rf_ret (ops_step (r₁ := regs.set "z0" (w64 0)) rfl (ops_call (vs := [wptr a, w64 0])
    (by simp [regs_set_apply, h1]) ((set_of_excl (Tx := Tx) hX hD h hx ha hv hsa hsv halt hvlt hi).mono ?_))) f
  rintro ⟨m1, rs⟩ ⟨p, hrs, m', old, hold, hst, hdec⟩
  have hb := hold.2.1.lt
  unfold arrDataOff at hb
  simp only [leBytes_length] at hb
  refine ⟨_, hrs, ?_⟩
  obtain ⟨r₁, hf₁, hp₁, hs₁⟩ := slot_run (T := T) (call := E) (a := "a1") (i := j) (d := "fd") (c := "fe") (o := "fo")
    (p := "fp") (m := m1) (regs := (regs.set "z0" (w64 0)).set "a1" (wptr p)) (b := p) (k := i) (by omega) (by simp)
    (by simp [regs_set_apply, hj, hix]) ⟨hj.2.2.1, hj.2.2.2, by decide, by decide⟩
  show OkOrFail (execOps T E (.gep "fd" "a1" 24 :: .const "fe" (.i 64) 8 :: .binop "fo" "mul" (.i 64) j "fe" ::
    .gepDyn "fp" "fd" "fo" :: [.load "old" .ptr "fp", .store "x3" .ptr "fp", .call "r1" .ptr "pg_dec" [("old", .ptr)]])
    (_, m1)) _
  rw [hs₁]
  have h3' : r₁ "x3" = some (wptr v) := (hf₁ _ (by decide)).trans (by simp [regs_set_apply, h3])
  have h1' : r₁ "a1" = some (wptr p) := (hf₁ _ (by decide)).trans (by simp [regs_set_apply])
  refine ops_step (load_run hT hp₁ (by unfold arrDataOff; omega) hold) (ops_step (op_store (rv := wptr v)
    (by simp [regs_set_apply, h3']) (by simp only [regs_set_apply]; exact hp₁) hst)
    (ops_call (vs := [wptr old]) (by simp) (hdec.mono ?_)))
  rintro x ⟨hx', U', D', m₀', G', hS', hK', hr', ht'⟩
  exact ⟨_, hx', ops_nil ⟨wptr p, by simp [regs_set_apply, h1'], p, rfl, by omega, U', D', m₀', G', hS', hK', hr',
    by omega⟩⟩

/-- **The block `out`**: the value `v` is released, and the array is returned as it is. -/
theorem keep_run [CntBound] (hD : DecOK E) {w : IVal} {a v k : Nat} (h : StA K U D m₀ m G (a :: v :: Tx))
    (ha : RObj R.arrs m₀ w a) (halt : a < 2 ^ 64) (hvlt : v < 2 ^ 64) (hk : total G (a :: v :: Tx) + k < CntBound.W)
    {regs : Regs} (h1 : regs "x1" = some (wptr a)) (h3 : regs "x3" = some (wptr v)) {bs : List MBlock} (f : Nat) :
    OkOrFail (runFrom T E bs f [.call "r0" .ptr "pg_dec" [("x3", .ptr)]] (.ret ("x1", .ptr)) regs m)
      (RetQ R K G Tx m₀ k w) := by
  have h' := h.perm (List.Perm.swap v a Tx)
  refine rf_ret (ops_call (vs := [wptr v]) (by simp [h3]) ((h'.dec hD hvlt).mono ?_)) f
  rintro x ⟨hx, D', G', hsub, h₃⟩
  refine ⟨_, hx, ops_nil ⟨wptr a, by simp [regs_set_apply, h1], a, rfl, halt, U, D', m₀, G', h₃,
    h'.keepDec h₃ hsub (Keep.refl G Tx m₀) (fun q hq => List.mem_cons_of_mem _ hq), ha, ?_⟩⟩
  have := total_sublist hsub (a :: Tx)
  simp only [total, List.length_cons] at this hk ⊢
  omega

/-! ## The functions -/

omit [NumM] [LiveB] in
theorem set_none {xs : List IVal} {j : Nat} {v : IVal} (h : xs.length ≤ j) : xs.set j v = xs := List.set_eq_of_length_le h

/-- The body of `Array.set` and `Array.set!`, for an index of any size. -/
theorem set_body [HasArr] [CntR R] [CntBound] (hT : RcLink.TOK T) (hX : ExclOK R E) (hD : DecOK E) {va vv : IVal}
    {xs : List IVal} {a v i j k : Nat} (h : StA K U D m₀ m G (a :: v :: Tx)) (hx : arrOfI? va = some xs)
    (ha : RObj R.arrs m₀ va a) (hv : RObj R.arrs m₀ vv v) (hsa : SVal va) (hsv : SVal vv) (halt : a < 2 ^ 64)
    (hvlt : v < 2 ^ 64) (hi : RObj R.arrs m₀ (.num j) i) (hilt : i < 2 ^ 64)
    (hk : total G (a :: v :: Tx) + (xs.length + k) < CntBound.W)
    {regs : Regs} (h1 : regs "x1" = some (wptr a)) (h2 : regs "x2" = some (wptr i)) (h3 : regs "x3" = some (wptr v))
    (ar : Nat) (name : String) (f : Nat) :
    OkOrFail (runFrom T E (ArrFn.setFn ar name).blocks f (ArrFn.size "x1" ++ ArrFn.boxTest "x2")
      (.condBr "isb" "box" [] "out" []) regs m) (RetQ R K G Tx m₀ k (Impure.arrI (xs.set j vv))) := by
  obtain ⟨g, hA⟩ := h.arrV hx ha (.inr (by simp))
  have hn := hA.small
  have bout : blockOf (ArrFn.setFn ar name).blocks "out" = some (ArrFn.keep "x1" "x3") := rfl
  have bbox : blockOf (ArrFn.setFn ar name).blocks "box" = some (ArrFn.blk "box" [] [.binop "j" "lshr" (.i 64) "xi" "one0",
    .icmp "l" 6 (.i 64) "j" "n"] (.condBr "l" "go" [] "out" [])) := rfl
  have bgo : blockOf (ArrFn.setFn ar name).blocks "go" = some (ArrFn.blk "go" [] (ArrFn.writeOps "x1" "j" "x3")
    (.ret ("a1", .ptr))) := rfl
  have hout : xs.length ≤ j → ∀ regs : Regs, regs "x1" = some (wptr a) → regs "x3" = some (wptr v) → ∀ f,
      OkOrFail (runFrom T E (ArrFn.setFn ar name).blocks f [.call "r0" .ptr "pg_dec" [("x3", .ptr)]] (.ret ("x1", .ptr))
        regs m) (RetQ R K G Tx m₀ k (Impure.arrI (xs.set j vv))) := fun hj regs h1 h3 f =>
    keep_run hD h (by rw [set_none hj]; exact hA.val) halt hvlt (by omega) h1 h3 f
  refine rf_cond bbox bout rfl rfl ?_ f
  obtain ⟨r₁, hf₁, hn₁, hs₁⟩ := size_run (T := T) (E := E) hT h1 hA.lt hA.size
  obtain ⟨r₂, hf₂, hxi, ho, hb, hs₂⟩ := box_run (T := T) (E := E) (m := m) (x := "x2") (p := i)
    (regs := r₁) ((hf₁ _ (by decide)).trans h2) hilt
  have h1' : r₂ "x1" = some (wptr a) := (hf₂ _ (by decide)).trans ((hf₁ _ (by decide)).trans h1)
  have h3' : r₂ "x3" = some (wptr v) := (hf₂ _ (by decide)).trans ((hf₁ _ (by decide)).trans h3)
  have hnn : r₂ "n" = some (w64 xs.length) := (hf₂ _ (by decide)).trans hn₁
  refine ops_done (regs' := r₂) (m' := m) ?_ ⟨i % 2 = 1, inferInstance, hb, fun hodd => ?_, fun hev => ?_⟩
  · rw [hs₁, ← List.append_nil (ArrFn.boxTest "x2"), hs₂]; rfl
  · have hij : i / 2 = j ∧ j < 2 ^ 63 := by rcases num_word hi with h | h <;> omega
    refine rf_cond bgo bout rfl rfl (ops_step (op_shr hxi ho hilt) (ops_step (op_lt (k := j) (L := xs.length)
      (by simp [hij.1]) (by simp [regs_set_apply, hnn]) (by omega) (by omega)) (ops_nil
      ⟨j < xs.length, inferInstance, by simp, fun hj => ?_, fun hj => ?_⟩)))
    · exact write_run hT hX hD h hx ha hv hsa hsv halt hvlt hj hk (j := "j") (by decide) (by simp [regs_set_apply, h1'])
        (by simp [regs_set_apply, hij.1]) (by simp [regs_set_apply, h3'])
    · exact hout (by omega) _ (by simp [regs_set_apply, h1']) (by simp [regs_set_apply, h3'])
  · have hj : 2 ^ 63 ≤ j := by rcases num_word hi with h | h <;> omega
    exact hout (by omega) _ h1' h3'

/-- `Array.set!`. -/
theorem run_set4 [HasArr] [CntR R] [CntBound] (hT : RcLink.TOK T) (hX : ExclOK R E) (hD : DecOK E) {va vv : IVal}
    {xs : List IVal} {x0 a v i j k F : Nat} (h : StA K U D m₀ m G (a :: v :: Tx)) (hx : arrOfI? va = some xs)
    (ha : RObj R.arrs m₀ va a) (hv : RObj R.arrs m₀ vv v) (hsa : SVal va) (hsv : SVal vv) (halt : a < 2 ^ 64)
    (hvlt : v < 2 ^ 64) (hi : RObj R.arrs m₀ (.num j) i) (hilt : i < 2 ^ 64)
    (hk : total G (a :: v :: Tx) + (xs.length + k) < CntBound.W) (name : String) :
    OkOrFail (runFuncCFG T E F (ArrFn.setFn 4 name) #[wptr x0, wptr a, wptr i, wptr v] m)
      fun r => ∃ p, r.2 = #[wptr p] ∧ ObjRet R K G Tx m₀ k (Impure.arrI (xs.set j vv)) p r.1 :=
  run_fn (regs := regs4 (wptr x0) (wptr a) (wptr i) (wptr v)) rfl rfl (set_body hT hX hD (h.depth (m.depth + 1)) hx ha hv
    hsa hsv halt hvlt hi hilt hk (by simp [regs4, regs_set_apply]) (by simp [regs4, regs_set_apply])
    (by simp [regs4, regs_set_apply]) 4 name F)

/-- `Array.set`. -/
theorem run_set5 [HasArr] [CntR R] [CntBound] (hT : RcLink.TOK T) (hX : ExclOK R E) (hD : DecOK E) {va vv : IVal}
    {xs : List IVal} {x0 a v i x4 j k F : Nat} (h : StA K U D m₀ m G (a :: v :: Tx)) (hx : arrOfI? va = some xs)
    (ha : RObj R.arrs m₀ va a) (hv : RObj R.arrs m₀ vv v) (hsa : SVal va) (hsv : SVal vv) (halt : a < 2 ^ 64)
    (hvlt : v < 2 ^ 64) (hi : RObj R.arrs m₀ (.num j) i) (hilt : i < 2 ^ 64)
    (hk : total G (a :: v :: Tx) + (xs.length + k) < CntBound.W) (name : String) :
    OkOrFail (runFuncCFG T E F (ArrFn.setFn 5 name) #[wptr x0, wptr a, wptr i, wptr v, wptr x4] m)
      fun r => ∃ p, r.2 = #[wptr p] ∧ ObjRet R K G Tx m₀ k (Impure.arrI (xs.set j vv)) p r.1 :=
  run_fn (regs := regs5 (wptr x0) (wptr a) (wptr i) (wptr v) (wptr x4)) rfl rfl (set_body hT hX hD (h.depth (m.depth + 1))
    hx ha hv hsa hsv halt hvlt hi hilt hk (by simp [regs5, regs_set_apply]) (by simp [regs5, regs_set_apply])
    (by simp [regs5, regs_set_apply]) 5 name F)

/-- `Array.uset`: the index is an `i64`. -/
theorem run_uset [HasArr] [CntR R] [CntBound] (hT : RcLink.TOK T) (hX : ExclOK R E) (hD : DecOK E) {va vv : IVal}
    {xs : List IVal} {x0 a v x4 j k F : Nat} (h : StA K U D m₀ m G (a :: v :: Tx)) (hx : arrOfI? va = some xs)
    (ha : RObj R.arrs m₀ va a) (hv : RObj R.arrs m₀ vv v) (hsa : SVal va) (hsv : SVal vv) (halt : a < 2 ^ 64)
    (hvlt : v < 2 ^ 64) (hj : j < 2 ^ 64)
    (hk : total G (a :: v :: Tx) + (xs.length + k) < CntBound.W) (name : String) :
    OkOrFail (runFuncCFG T E F (ArrFn.usetFn name) #[wptr x0, wptr a, w64 j, wptr v, wptr x4] m)
      fun r => ∃ p, r.2 = #[wptr p] ∧ ObjRet R K G Tx m₀ k (Impure.arrI (xs.set j vv)) p r.1 := by
  have h := h.depth (m.depth + 1)
  obtain ⟨g, hA⟩ := h.arrV hx ha (.inr (by simp))
  have hn := hA.small
  have bout : blockOf (ArrFn.usetFn name).blocks "out" = some (ArrFn.keep "x1" "x3") := rfl
  have bgo : blockOf (ArrFn.usetFn name).blocks "go" = some (ArrFn.blk "go" [] (ArrFn.writeOps "x1" "x2" "x3")
    (.ret ("a1", .ptr))) := rfl
  refine run_fn (regs := regs5 (wptr x0) (wptr a) (w64 j) (wptr v) (wptr x4)) rfl rfl (rf_cond bgo bout rfl rfl ?_ F)
  obtain ⟨r₁, hf₁, hn₁, hs₁⟩ := size_run (T := T) (E := E) hT (a := "x1") (p := a)
    (regs := regs5 (wptr x0) (wptr a) (w64 j) (wptr v) (wptr x4)) (by simp [regs5, regs_set_apply]) hA.lt hA.size
  have h1 : r₁ "x1" = some (wptr a) := (hf₁ _ (by decide)).trans (by simp [regs5, regs_set_apply])
  have h2 : r₁ "x2" = some (w64 j) := (hf₁ _ (by decide)).trans (by simp [regs5, regs_set_apply])
  have h3 : r₁ "x3" = some (wptr v) := (hf₁ _ (by decide)).trans (by simp [regs5, regs_set_apply])
  show OkOrFail (execOps T E (ArrFn.size "x1" ++ [.icmp "l" 6 (.i 64) "x2" "n"]) _) _
  rw [hs₁]
  refine ops_step (op_lt h2 hn₁ hj (by omega)) (ops_nil ⟨j < xs.length, inferInstance, by simp, fun hj => ?_, fun hj => ?_⟩)
  · exact write_run hT hX hD h hx ha hv hsa hsv halt hvlt hj hk (j := "x2") (by decide) (by simp [regs_set_apply, h1])
      (by simp [regs_set_apply, h2]) (by simp [regs_set_apply, h3])
  · exact keep_run hD h (by rw [set_none (by omega)]; exact hA.val) halt hvlt (by omega) (by simp [regs_set_apply, h1])
      (by simp [regs_set_apply, h3])

/-- `Array.push`. -/
theorem run_push [HasArr] [CntR R] [CntBound] (hT : RcLink.TOK T) (hX : ExclOK R E) {va vv : IVal}
    {xs : List IVal} {x0 a v k F : Nat} (h : StA K U D m₀ m G (a :: v :: Tx)) (hx : arrOfI? va = some xs)
    (ha : RObj R.arrs m₀ va a) (hv : RObj R.arrs m₀ vv v) (hsa : SVal va) (hsv : SVal vv) (halt : a < 2 ^ 64)
    (hvlt : v < 2 ^ 64) (hk : total G (a :: v :: Tx) + (xs.length + k) < CntBound.W) (name : String) :
    OkOrFail (runFuncCFG T E F (ArrFn.pushFn name) #[wptr x0, wptr a, wptr v] m)
      fun r => ∃ p, r.2 = #[wptr p] ∧ ObjRet R K G Tx m₀ k (Impure.arrI (xs ++ [vv])) p r.1 := by
  have h := h.depth (m.depth + 1)
  obtain ⟨g, hA⟩ := h.arrV hx ha (.inr (by simp))
  have hn := hA.small
  refine run_fn (regs := regs3 (wptr x0) (wptr a) (wptr v)) rfl rfl (rf_ret ?_ F)
  obtain ⟨r₁, hf₁, hn₁, hs₁⟩ := size_run (T := T) (E := E) hT (a := "x1") (p := a)
    (regs := regs3 (wptr x0) (wptr a) (wptr v)) (by simp [regs3, regs_set_apply]) hA.lt hA.size
  have h1 : r₁ "x1" = some (wptr a) := (hf₁ _ (by decide)).trans (by simp [regs3, regs_set_apply])
  have h2 : r₁ "x2" = some (wptr v) := (hf₁ _ (by decide)).trans (by simp [regs3, regs_set_apply])
  show OkOrFail (execOps T E (ArrFn.size "x1" ++ (.const "one" (.i 64) 1 :: .binop "n1" "add" (.i 64) "n" "one" ::
    .call "a1" .ptr "pg_arr_excl" [("x1", .ptr), ("n1", .i 64)] :: .gep "fd" "a1" 24 :: .const "fe" (.i 64) 8 ::
    .binop "fo" "mul" (.i 64) "n" "fe" :: .gepDyn "fp" "fd" "fo" :: [.store "x2" .ptr "fp", .gep "p8" "a1" (8 : Nat),
    .store "n1" (.i 64) "p8"])) _) _
  rw [hs₁]
  refine ops_step (r₁ := r₁.set "one" (w64 1)) rfl (ops_step (op_add (x := xs.length) (y := 1)
    (by simp [regs_set_apply, hn₁]) (by simp)) (ops_call (vs := [wptr a, w64 (xs.length + 1)])
    (by simp [regs_set_apply, h1]) ((push_of_excl (Tx := Tx) hX h hx ha hv hsa hsv halt hvlt (by omega)).mono ?_)))
  rintro ⟨m1, rs⟩ ⟨p, hrs, -, m2, m3, hst1, hst2, U', D', m₀', G', hS', hK', hr', ht'⟩
  obtain ⟨g', hA'⟩ := hS'.arrV (arrOfI?_arrI _) hr' (.inr (by simp))
  have hroom := hA'.room
  refine ⟨_, hrs, ?_⟩
  generalize hr₂ : (((r₁.set "one" (w64 1)).set "n1" (w64 (xs.length + 1))).set "a1" (wptr p)) = r₂
  have g1 : r₂ "a1" = some (wptr p) := by simp [← hr₂]
  have g2 : r₂ "x2" = some (wptr v) := by simp [← hr₂, regs_set_apply, h2]
  have g3 : r₂ "n1" = some (w64 (xs.length + 1)) := by simp [← hr₂, regs_set_apply]
  have g4 : r₂ "n" = some (w64 xs.length) := by simp [← hr₂, regs_set_apply, hn₁]
  obtain ⟨r₃, hf₃, hp₃, hs₃⟩ := slot_run (T := T) (call := E) (a := "a1") (i := "n") (d := "fd") (c := "fe") (o := "fo")
    (p := "fp") (m := m1) (b := p) hroom.1 g1 g4 (by decide)
  have g1' : r₃ "a1" = some (wptr p) := (hf₃ _ (by decide)).trans g1
  rw [hs₃]
  refine ops_step (op_store ((hf₃ _ (by decide)).trans g2) hp₃ hst1) (ops_step (op_gep (k := 8) g1' (by omega))
    (ops_step (op_store (rv := w64 (xs.length + 1)) (by simp [regs_set_apply, (hf₃ "n1" (by decide)).trans g3]) (by simp) hst2)
    (ops_nil ⟨wptr p, by simp [regs_set_apply, g1'], p, rfl, by omega, U', D', m₀', G', hS', hK', hr', by omega⟩)))

/-- `Array.pop`. -/
theorem run_pop [HasArr] [CntR R] [CntBound] (hT : RcLink.TOK T) (hX : ExclOK R E) (hD : DecOK E) {va : IVal}
    {xs : List IVal} {x0 a k F : Nat} (h : StA K U D m₀ m G (a :: Tx)) (hx : arrOfI? va = some xs)
    (ha : RObj R.arrs m₀ va a) (hsa : SVal va) (halt : a < 2 ^ 64)
    (hk : total G (a :: Tx) + (xs.length + k) < CntBound.W) (name : String) :
    OkOrFail (runFuncCFG T E F (ArrFn.popFn name) #[wptr x0, wptr a] m)
      fun r => ∃ p, r.2 = #[wptr p] ∧ ObjRet R K G Tx m₀ k (Impure.arrI xs.dropLast) p r.1 := by
  have h := h.depth (m.depth + 1)
  obtain ⟨g, hA⟩ := h.arrV hx ha (.inr (by simp))
  have hn := hA.small
  have bsame : blockOf (ArrFn.popFn name).blocks "same" = some (ArrFn.blk "same" [] [] (.ret ("x1", .ptr))) := rfl
  have bless : blockOf (ArrFn.popFn name).blocks "less" = some (ArrFn.blk "less" [] (
    .call "a1" .ptr "pg_arr_excl" [("x1", .ptr), ("z0", .i 64)] :: .const "one" (.i 64) 1 ::
    .binop "n1" "sub" (.i 64) "n" "one" :: .gep "fd" "a1" 24 :: .const "fe" (.i 64) 8 ::
    .binop "fo" "mul" (.i 64) "n1" "fe" :: .gepDyn "fp" "fd" "fo" :: [.load "old" .ptr "fp", .gep "p8" "a1" (8 : Nat),
    .store "n1" (.i 64) "p8", .call "r1" .ptr "pg_dec" [("old", .ptr)]]) (.ret ("a1", .ptr))) := rfl
  refine run_fn (regs := regs2 (wptr x0) (wptr a)) rfl rfl (rf_cond bsame bless rfl rfl ?_ F)
  obtain ⟨r₁, hf₁, hn₁, hs₁⟩ := size_run (T := T) (E := E) hT (a := "x1") (p := a)
    (regs := regs2 (wptr x0) (wptr a)) (by simp [regs2, regs_set_apply]) hA.lt hA.size
  have h1 : r₁ "x1" = some (wptr a) := (hf₁ _ (by decide)).trans (by simp [regs2, regs_set_apply])
  show OkOrFail (execOps T E (ArrFn.size "x1" ++ [.const "z0" (.i 64) 0, .icmp "e" 0 (.i 64) "n" "z0"]) _) _
  rw [hs₁]
  refine ops_step (r₁ := r₁.set "z0" (w64 0)) rfl (ops_step (op_eq (k := xs.length) (L := 0)
    (by simp [regs_set_apply, hn₁, w64]) (by simp [w64]) (by omega) (by omega)) (ops_nil
    ⟨xs.length = 0, inferInstance, by simp, fun h0 => ?_, fun h0 => ?_⟩))
  · obtain rfl : xs = [] := List.length_eq_zero_iff.mp h0
    exact rf_ret (ops_nil ⟨wptr a, by simp [regs_set_apply, h1], a, rfl, halt, U, D, m₀, G, h, Keep.refl G Tx m₀, hA.val,
      by omega⟩)
  · have hne : xs ≠ [] := fun h => h0 (by rw [h]; rfl)
    refine rf_ret (ops_call (vs := [wptr a, w64 0]) (by simp [regs_set_apply, h1])
      ((pop_of_excl (Tx := Tx) hX hD h hx ha hsa halt hne).mono ?_))
    rintro ⟨m1, rs⟩ ⟨p, hrs, hroom, m', old, hold, hst, hdec⟩
    refine ⟨_, hrs, ?_⟩
    generalize hr₂ : (((r₁.set "z0" (w64 0)).set "e" (.int 1 (.val (if xs.length = 0 then 1#1 else 0#1)))).set "a1"
      (wptr p)) = r₂
    have g1 : r₂ "a1" = some (wptr p) := by simp [← hr₂]
    have g4 : r₂ "n" = some (w64 xs.length) := by simp [← hr₂, regs_set_apply, hn₁]
    refine ops_step (r₁ := r₂.set "one" (w64 1)) rfl (ops_step (op_sub (x := xs.length) (y := 1)
      (by simp [regs_set_apply, g4]) (by simp) (by omega) (by omega)) ?_)
    obtain ⟨r₃, hf₃, hp₃, hs₃⟩ := slot_run (T := T) (call := E) (a := "a1") (i := "n1") (d := "fd") (c := "fe") (o := "fo")
      (p := "fp") (m := m1) (b := p) (k := xs.length - 1) (regs := (r₂.set "one" (w64 1)).set "n1" (w64 (xs.length - 1)))
      hroom (by simp [regs_set_apply, g1]) (by simp) (by decide)
    have g1' : r₃ "a1" = some (wptr p) := (hf₃ _ (by decide)).trans (by simp [regs_set_apply, g1])
    have g3' : r₃ "n1" = some (w64 (xs.length - 1)) := (hf₃ _ (by decide)).trans (by simp)
    rw [hs₃]
    refine ops_step (load_run hT hp₃ (by unfold arrDataOff; omega) hold) (ops_step (op_gep (k := 8) (b := p)
      (by simp [regs_set_apply, g1']) (by omega)) (ops_step (op_store (rv := w64 (xs.length - 1))
      (by simp [regs_set_apply, g3']) (by simp) hst) (ops_call (vs := [wptr old]) (by simp [regs_set_apply]) (hdec.mono ?_))))
    rintro x ⟨hx', U', D', m₀', G', hS', hK', hr', ht'⟩
    exact ⟨_, hx', ops_nil ⟨wptr p, by simp [regs_set_apply, g1'], p, rfl, by omega, U', D', m₀', G', hS', hK', hr',
      by omega⟩⟩

end PureVeir.Proof.RcMain.Free.Arr
