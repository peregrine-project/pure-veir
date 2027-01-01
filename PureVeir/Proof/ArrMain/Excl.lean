module

public import PureVeir.Proof.ArrMain.Run
public import PureVeir.Proof.ArrMain.Contract
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic

/-!
# The run of `pg_arr_excl`

The new array is a cell (`Cell.lean`) while the loop `cp` fills it. With `mv` (the count of the old array is 1) the old
array is detached from the heap, and its elements move; without it each element gets one more reference by `pg_inc`.

* `cp_loop`: the loop; `new_loop`: from the block `new` to the block `fin`, where the cell is an array of the heap;
* **`exclOK_emitted`**: the code meets its contract.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Arr

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free.Reu (rankAny Held Keep SVal SVals SVals_iff CntR total_sublist)

attribute [local instance] rankAny

/-! ## The blocks -/

def xBig : MBlock := ArrFn.big
def xRoom : MBlock := ArrFn.blk "room" [] [] (.condBr "fits" "fit" [] "grow" [])
def xFit : MBlock := ArrFn.blk "fit" [] [] (.condBr "un" "same" [] "copy" [])
def xSame : MBlock := ArrFn.blk "same" [] [] (.ret ("x0", .ptr))
def xCopy : MBlock := ArrFn.blk "copy" [] [] (.br "new" [("c", .i 64)])
def xGrow : MBlock :=
  ArrFn.blk "grow" [] [.const "two" (.i 64) 2, .binop "c2" "mul" (.i 64) "x1" "two"] (.br "new" [("c2", .i 64)])
def xNew : MBlock := ArrFn.blk "new" [("cn", .i 64)] (ArrFn.newOps "n" "cn") (.br "cp" [("z", .i 64)])
def xCp : MBlock := ArrFn.blk "cp" [("i", .i 64)] [.icmp "t" 6 (.i 64) "i" "n"] (.condBr "t" "body" [] "fin" [])
def xBody : MBlock :=
  ArrFn.blk "body" [] [.gep "fd" "x0" 24, .const "fe" (.i 64) 8, .binop "fo" "mul" (.i 64) "i" "fe", .gepDyn "fp" "fd" "fo",
    .load "w" .ptr "fp", .gep "gd" "b" 24, .const "ge" (.i 64) 8, .binop "go" "mul" (.i 64) "i" "ge",
    .gepDyn "gp" "gd" "go", .store "w" .ptr "gp"] (.condBr "un" "next" [] "incr" [])
def xIncr : MBlock := ArrFn.blk "incr" [] [.call "w1" .ptr "pg_inc" [("w", .ptr)]] (.br "next" [])
def xNext : MBlock :=
  ArrFn.blk "next" [] [.const "one" (.i 64) 1, .binop "i1" "add" (.i 64) "i" "one"] (.br "cp" [("i1", .i 64)])
def xFin : MBlock := ArrFn.blk "fin" [] [] (.condBr "un" "move" [] "drop" [])
def xMove : MBlock := ArrFn.blk "move" [] [.call "r1" .ptr "pg_free" [("x0", .ptr)]] (.ret ("b", .ptr))
def xDrop : MBlock := ArrFn.blk "drop" [] [.call "r2" .ptr "pg_dec" [("x0", .ptr)]] (.ret ("b", .ptr))

abbrev xbs : List MBlock := ArrFn.exclFn.blocks

theorem xb_big : blockOf xbs "big" = some xBig := rfl
theorem xb_room : blockOf xbs "room" = some xRoom := rfl
theorem xb_fit : blockOf xbs "fit" = some xFit := rfl
theorem xb_same : blockOf xbs "same" = some xSame := rfl
theorem xb_copy : blockOf xbs "copy" = some xCopy := rfl
theorem xb_grow : blockOf xbs "grow" = some xGrow := rfl
theorem xb_new : blockOf xbs "new" = some xNew := rfl
theorem xb_cp : blockOf xbs "cp" = some xCp := rfl
theorem xb_body : blockOf xbs "body" = some xBody := rfl
theorem xb_incr : blockOf xbs "incr" = some xIncr := rfl
theorem xb_next : blockOf xbs "next" = some xNext := rfl
theorem xb_fin : blockOf xbs "fin" = some xFin := rfl
theorem xb_move : blockOf xbs "move" = some xMove := rfl
theorem xb_drop : blockOf xbs "drop" = some xDrop := rfl

/-! ## The loop -/

/-- The registers of the loop: the old array, the new one, the size, and whether the elements move. -/
structure LR (mv : Prop) [Decidable mv] (regs : Regs) (a b n : Nat) : Prop where
  x0 : regs "x0" = some (wptr a)
  b : regs "b" = some (wptr b)
  n : regs "n" = some (w64 n)
  un : regs "un" = some (.int 1 (.val (if mv then 1#1 else 0#1)))

theorem LR.frame {mv : Prop} [Decidable mv] {regs regs' : Regs} {a b n : Nat} (h : LR mv regs a b n)
    (hf : ∀ s ∈ ["x0", "b", "n", "un"], regs' s = regs s) : LR mv regs' a b n :=
  ⟨(hf _ (by simp)).trans h.x0, (hf _ (by simp)).trans h.b, (hf _ (by simp)).trans h.n, (hf _ (by simp)).trans h.un⟩

/-- The held references after `i` elements: a copy has one more reference to each. -/
def tk (mv : Prop) [Decidable mv] (ws : List Nat) (i : Nat) (Tk : List Nat) : List Nat :=
  if mv then Tk else (ws.take i).reverse ++ Tk

theorem mem_tk {mv : Prop} [Decidable mv] {ws Tk : List Nat} {i q : Nat} (h : q ∈ Tk) : q ∈ tk mv ws i Tk := by
  unfold tk; split
  · exact h
  · exact List.mem_append_right _ h

variable [NumM] [LiveB] {K U G : List CEnt} {X D Tk : List Nat} {m₀ m M : MemoryState} {g e : CEnt} {T : MTy → TypeAttr}
  {E : CallOracle} {Q : RuntimeValue × MemoryState → Prop}

/-- The state at the head of the loop after `i` elements. -/
structure CpSt (mv : Prop) [Decidable mv] (K : List CEnt) (X : List Nat) (U G : List CEnt) (Tk : List Nat)
    (M : MemoryState) (g e : CEnt) (cap i : Nat) (regs : Regs) (m : MemoryState) : Prop where
  regs : LR mv regs g.a e.a g.ws.length
  cell : ∃ D m₀, Cell K X U D m₀ m G (tk mv g.ws i Tk) e ∧ Keep G (Tk ++ G.map CEnt.a) M G m₀
  hdr : Hdr m e g.ws.length cap
  slots : Slots m e i
  src : Src m g

/-- **The loop** writes the elements that are left. -/
theorem cp_loop {mv : Prop} [Decidable mv] (hT : RcLink.TOK T) (hI : IncOK E) (hmv : ¬ mv → g ∈ G) (hgU : g ∈ U)
    (hga : g.a ≠ e.a) (hew : e.ws = g.ws) {cap : Nat} (hcap : g.ws.length ≤ cap)
    (hfin : ∀ regs m, CpSt mv K X U G Tk M g e cap g.ws.length regs m → ∀ f,
      OkOrFail (runFrom T E xbs f xFin.ops.toList xFin.term regs m) Q) :
    ∀ (r i : Nat), i + r = g.ws.length → ∀ regs m, CpSt mv K X U G Tk M g e cap i regs m →
      regs "i" = some (w64 i) → ∀ f, OkOrFail (runFrom T E xbs f xCp.ops.toList xCp.term regs m) Q := by
  obtain ⟨pa, hp⟩ := hT.ptr
  intro r
  induction r with
  | zero =>
    intro i hi regs m h hri
    obtain rfl : i = g.ws.length := by omega
    have hlt := objAt_lt h.src.obj
    have hsl := h.src.len
    unfold arrDataOff at hsl
    refine rf_cond xb_body xb_fin rfl rfl (ops_done
      (show execOps T E [.icmp "t" 6 (.i 64) "i" "n"] _ = _ by rw [execOps_cons, op_lt hri h.regs.n (by omega) (by omega)]; rfl)
      ⟨g.ws.length < g.ws.length, inferInstance, by simp, fun hh => absurd hh (Nat.lt_irrefl _), fun _ => ?_⟩)
    exact hfin _ _ { h with regs := h.regs.frame (by simp [regs_set_apply]) }
  | succ r ih =>
    intro i hi regs m h hri
    have hlt := objAt_lt h.src.obj
    have hsl := h.src.len
    unfold arrDataOff at hsl
    have hin : i < g.ws.length := by omega
    refine rf_cond xb_body xb_fin rfl rfl (ops_done
      (show execOps T E [.icmp "t" 6 (.i 64) "i" "n"] _ = _ by rw [execOps_cons, op_lt hri h.regs.n (by omega) (by omega)]; rfl)
      ⟨i < g.ws.length, inferInstance, by simp, fun _ => ?_, fun hh => absurd hin hh⟩)
    -- the next index
    have hnext : ∀ regs m, CpSt mv K X U G Tk M g e cap (i + 1) regs m → regs "i" = some (w64 i) → ∀ f,
        OkOrFail (runFrom T E xbs f xNext.ops.toList xNext.term regs m) Q := fun regs m h hri => by
      refine rf_br xb_cp (ops_done (regs' := (regs.set "one" (w64 1)).set "i1" (w64 (i + 1))) (m' := m) ?_
        ⟨[w64 (i + 1)], _, by simp, rfl, ih (i + 1) (by omega) _ m
          { h with regs := h.regs.frame (by simp [regs_set_apply]) } (by simp [regs_set_apply])⟩)
      unfold w64 at hri ⊢
      show execOps T E [.const "one" (.i 64) 1, .binop "i1" "add" (.i 64) "i" "one"] _ = _
      ops [hri, BitVec.ofNat_add]
    -- the load and the store
    have hw : g.ws[i] < 2 ^ 64 := by simpa using (h.src.els i hin).1
    obtain ⟨D, m₀, hc, hK⟩ := h.cell
    have hclt := hc.lt
    have hcs : e.s = 24 + 8 * cap := h.hdr.len
    have hne0 := hc.ne0
    generalize hr₀ : regs.set "t" (.int 1 (.val (if i < g.ws.length then 1#1 else 0#1))) = r₀
    have hR₀ : LR mv r₀ g.a e.a g.ws.length := h.regs.frame (by simp [← hr₀, regs_set_apply])
    have hi₀ : r₀ "i" = some (w64 i) := by simp [← hr₀, regs_set_apply, hri]
    obtain ⟨r₁, hf₁, hp₁, hs₁⟩ := slot_run (T := T) (call := E) (a := "x0") (i := "i") (d := "fd") (c := "fe") (o := "fo")
      (p := "fp") (m := m) (by omega) hR₀.x0 hi₀ (by decide)
    generalize hr₂ : r₁.set "w" (wptr g.ws[i]) = r₂
    have hR₂ : LR mv r₂ g.a e.a g.ws.length := hR₀.frame fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rw [← hr₂, regs_set_apply, ite_eq_right (by rcases hs with rfl | rfl | rfl | rfl <;> decide)]
      exact hf₁ s (by rcases hs with rfl | rfl | rfl | rfl <;> decide)
    have hi₂ : r₂ "i" = some (w64 i) := by
      rw [← hr₂, regs_set_apply, ite_eq_right (by decide), hf₁ _ (by decide)]; exact hi₀
    obtain ⟨r₃, hf₃, hp₃, hs₃⟩ := slot_run (T := T) (call := E) (a := "b") (i := "i") (d := "gd") (c := "ge") (o := "go")
      (p := "gp") (m := m) (by omega) hR₂.b hi₂ (by decide)
    have hR₃ : LR mv r₃ g.a e.a g.ws.length := hR₂.frame fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      exact hf₃ s (by rcases hs with rfl | rfl | rfl | rfl <;> decide)
    have hi₃ : r₃ "i" = some (w64 i) := (hf₃ _ (by decide)).trans hi₂
    have hw₃ : r₃ "w" = some (wptr g.ws[i]) := (hf₃ _ (by decide)).trans (by rw [← hr₂]; simp)
    have hload : execOp T E (.load "w" .ptr "fp") (r₁, m) = .ok (r₂, m) := by
      have := llvmLoad_ptr_of_wordAt (h.src.ptr hin) (by unfold arrDataOff; omega) hp
      simp only [execOp, hp₁, wptr, this, Interp.bind_ok, ← hr₂]; rfl
    have hcap' : e.ws.length ≤ cap := by rw [hew]; exact hcap
    obtain ⟨m', hst, hH', hS', hio, m₀', hc', hK'⟩ := hc.slot h.hdr hcap' h.slots (by rw [hew]; exact hin)
      (by simpa only [hew] using hw)
    simp only [hew] at hst
    have hsto : execOp T E (.store "w" .ptr "gp") (r₃, m) = .ok (r₃, m') := by
      simp only [execOp, hw₃, hp₃, wptr] at hst ⊢
      rw [hst]; rfl
    have hsrc' : Src m' g := h.src.inObj hio (hc.heap.udisj.disj g hgU e hc.mem hga).2
    have hK₂ : Keep G (Tk ++ G.map CEnt.a) M G m₀' := hK.trans hK' fun q hq => by
      rcases List.mem_append.mp hq with hq | hq
      · exact List.mem_append_left _ (mem_tk hq)
      · exact List.mem_append_right _ hq
    refine rf_cond xb_next xb_incr rfl rfl (ops_done (regs' := r₃) (m' := m') ?_
      ⟨mv, inferInstance, hR₃.un, fun hm => ?_, fun hm => ?_⟩)
    · show execOps T E (.gep "fd" "x0" 24 :: .const "fe" (.i 64) 8 :: .binop "fo" "mul" (.i 64) "i" "fe" ::
        .gepDyn "fp" "fd" "fo" :: .load "w" .ptr "fp" :: .gep "gd" "b" 24 :: .const "ge" (.i 64) 8 ::
        .binop "go" "mul" (.i 64) "i" "ge" :: .gepDyn "gp" "gd" "go" :: [.store "w" .ptr "gp"]) (r₀, m) = _
      rw [hs₁, execOps_cons, hload, Interp.bind_ok, hs₃, execOps_cons, hsto]; rfl
    · refine hnext r₃ m' ⟨hR₃, ⟨D, m₀', ?_, hK₂⟩, hH', hS', hsrc'⟩ hi₃
      simpa only [tk, hm, ite_true] using hc'
    · refine rf_br xb_next (ops_call (vs := [wptr g.ws[i]]) (by simp [hw₃]) ?_)
      refine (hc'.inc hI (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hmv hm, List.getElem_mem hin⟩)) hw hH' hcap'
        hS').mono ?_
      rintro x ⟨hx, ⟨D', hc''⟩, hsr, hH'', hS''⟩
      have hsrc'' := hsr g (hmv hm) hsrc'
      refine ⟨_, hx, OkOrFail.ok ⟨[], _, rfl, rfl, ?_⟩⟩
      refine hnext _ _ ⟨hR₃.frame (by simp [regs_set_apply]), ⟨D', m₀', ?_, hK₂⟩, hH'', hS'', hsrc''⟩
        (by simp [regs_set_apply, hi₃])
      have : tk mv g.ws (i + 1) Tk = g.ws[i] :: tk mv g.ws i Tk := by
        simp only [tk, hm, ite_false, List.take_add_one, List.getElem?_eq_getElem hin, Option.toList_some,
          List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append]
      rw [this]; exact hc''

/-! ## From `new` to `fin` -/

/-- The state at the block `fin`: the new array `e` is an object of the heap, and the references `Tf` are held. -/
structure FinSt (mv : Prop) [Decidable mv] (K : List CEnt) (X : List Nat) (G : List CEnt) (Tk Tf : List Nat)
    (M : MemoryState) (g : CEnt) (cap : Nat) (regs : Regs) (m : MemoryState) (e : CEnt) (U : List CEnt) (D : List Nat)
    (m₀ : MemoryState) : Prop where
  regs : LR mv regs g.a e.a g.ws.length
  view : CountViewD (U.map CEnt.a) D m₀ m
  inv : HeapInv m₀
  heap : Reu.CHeapX K X U m (e :: G) (e.a :: Tf)
  closed : CClosed (e :: G) (e.a :: Tf)
  arr : CArr m e 1
  arr₀ : ArrObjAt m₀ e.a g.ws
  capa : WordAt m (e.a + 16) cap
  capa₀ : WordAt m₀ (e.a + 16) cap
  tot : total (e :: G) (e.a :: Tf) = total G (g.ws ++ Tf) + 1
  keep : Keep G (Tk ++ G.map CEnt.a) M G m₀
  gU : g ∈ U
  ne : g.a ≠ e.a
  src : Src m g

/-- **The copy**: from the block `new` with the capacity `cap` to the block `fin`. -/
theorem new_loop [HasArr] {mv : Prop} [Decidable mv] (hT : RcLink.TOK T) (hI : IncOK E) {wo : Arena.W}
    (hal : ∀ a m, E (sym "pg_alloc") a m = pgAlloc a (Arena.padO wo m)) (hmv : ¬ mv → g ∈ G) (hgU : g ∈ U)
    {cap : Nat} (hcap : g.ws.length ≤ cap) (hc64 : 24 + 8 * cap < 2 ^ 64) {Tf : List Nat}
    (hp : (tk mv g.ws g.ws.length Tk).Perm (g.ws ++ Tf)) (hs : Src m g)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hh : Reu.CHeapX K X U m G Tk) (hcl : CClosed G Tk)
    {regs : Regs} (h0 : regs "x0" = some (wptr g.a)) (hn : regs "n" = some (w64 g.ws.length))
    (hun : regs "un" = some (.int 1 (.val (if mv then 1#1 else 0#1)))) (hcn : regs "cn" = some (w64 cap))
    (hfin : ∀ regs m e U D m₁, FinSt mv K X G Tk Tf m₀ g cap regs m e U D m₁ → ∀ f,
      OkOrFail (runFrom T E xbs f xFin.ops.toList xFin.term regs m) Q) (f : Nat) :
    OkOrFail (runFrom T E xbs f xNew.ops.toList xNew.term regs m) Q := by
  have hw : ∀ w ∈ g.ws, w < 2 ^ 64 := fun w hw => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    simpa using (hs.els k hk).1
  refine rf_br xb_cp ((new_run hal hn hcn (by decide) (by decide) (by omega) hc64 hw hv hinv hh hcl).mono ?_) f
  rintro ⟨r, m1⟩ ⟨e, D', m₀', hr, hb, hz, hew, hc, hH, hK, hsrc⟩
  have hga : g.a ≠ e.a := fun he => (List.nodup_cons.mp hc.heap.udisj.nodup).1 (he ▸ List.mem_map.mpr ⟨g, hgU, rfl⟩)
  have hgU' : g ∈ e :: U := List.mem_cons_of_mem _ hgU
  replace hr : ∀ x, x ∉ newRegs → r x = regs x := hr
  replace hb : r "b" = some (wptr e.a) := hb
  replace hz : r "z" = some (w64 0) := hz
  have h0' : r "x0" = some (wptr g.a) := (hr _ (by decide)).trans h0
  have hn' : r "n" = some (w64 g.ws.length) := (hr _ (by decide)).trans hn
  have hun' : r "un" = some (.int 1 (.val (if mv then 1#1 else 0#1))) := (hr _ (by decide)).trans hun
  refine ⟨[w64 0], r.set "i" (w64 0), by simp [hz], rfl, cp_loop (K := K) (X := X)
    (U := e :: U) (G := G) (Tk := Tk) (M := m₀) hT hI hmv hgU' hga hew hcap ?_ g.ws.length 0 (by omega) _ m1
    ⟨⟨?_, ?_, ?_, ?_⟩, ⟨D', m₀', ?_, hK⟩, hH, fun k _ hk => absurd hk (Nat.not_lt_zero _), hsrc g hgU hs⟩ (by simp)⟩
  · intro regs m h
    obtain ⟨D₁, m₁, hc₁, hK₁⟩ := h.cell
    have hc₂ : Cell K X (e :: U) D₁ m₁ m G (e.ws ++ Tf) e :=
      ⟨hc₁.view, hc₁.inv, hc₁.heap.perm (hew ▸ hp), closed_perm hc₁.closed (hew ▸ hp), hc₁.mem, hc₁.out, hc₁.even,
        hc₁.ne0, hc₁.obj, hc₁.uniq, hc₁.excl⟩
    have hlt := hc₂.lt
    have hlen : e.s = 24 + 8 * cap := h.hdr.len
    obtain ⟨a1, a2, a3, a4, a5⟩ := hc₂.enter (cap := cap) (by rw [hew]; exact h.hdr) (by rw [hew]; exact hcap)
      (by rw [hew]; exact h.slots)
    exact hfin regs m e (e :: U) D₁ m₁ ⟨h.regs, hc₂.view, hc₂.inv, a1, a2, a3, hew ▸ a4,
      hc₂.obj.scalarAt (by omega) (by omega) h.hdr.capa, hc₂.viewVal (by omega) (by omega) h.hdr.capa,
      by rw [a5, hew], hK₁, hgU', hga, h.src⟩
  · simp [regs_set_apply, h0']
  · simp [regs_set_apply, hb]
  · simp [regs_set_apply, hn']
  · simp only [regs_set_apply, hun']; rfl
  · simpa [tk] using hc

/-! ## The value of the new array -/

/-- An array of the view with the elements of an array value that was held is related to the value. -/
theorem robj_new {R : RtCtx} [CntR R] {G' : List CEnt} {m₀' : MemoryState} {va : IVal} {xs : List IVal} {ws : List Nat}
    {p : Nat} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hh : Reu.CHeapX K X U m G Tk) (hcl : CClosed G Tk)
    (hK : Keep G (Tk ++ G.map CEnt.a) m₀ G' m₀') (hx : arrOfI? va = some xs) (hs : SVal va)
    (hxs : RXL R encL noInt m₀ xs ws) (hH : ∀ w ∈ ws, Held G Tk w) (ha : ArrObjAt m₀' p ws) :
    RObj R.arrs m₀' va p := by
  have hrx := (SVals_iff xs).mp (sVals_arr hx hs)
  obtain ⟨hl, he⟩ := rxl_iff.mp hxs
  refine arrs_iff.mpr (.arr hx ha (rxl_iff.mpr ⟨hl, fun j h2 h3 => arrs_iff.mp ?_⟩))
  refine robj_keepA hv hh.toCHeapX hcl (T := Tk ++ G.map CEnt.a) (fun a ha => ?_) hK (hrx _ (List.getElem_mem h2))
    ((hH _ (List.getElem_mem h3)).mono_T fun a ha => List.mem_append_left _ ha) (arrs_iff.mpr (he j h2 h3))
  rcases List.mem_append.mp ha with ha | ha
  · exact hcl a (List.mem_append_left _ ha)
  · exact .inr ha

/-! ## The two ends -/

omit [NumM] [LiveB] in
theorem refs_sublist {G G' : List CEnt} (hs : G'.Sublist G) (T : List Nat) (c : Nat) : refs G' T c ≤ refs G T c := by
  have : (G'.map fun e => e.ws.count c).sum ≤ (G.map fun e => e.ws.count c).sum := by
    induction hs with
    | slnil => simp
    | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
    | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  unfold refs; omega

/-- **The result of `pg_arr_excl`** at the address `p`, before the frame is removed; `lim` bounds the references. -/
def ExclR (R : RtCtx) (K G : List CEnt) (Tx : List Nat) (M : MemoryState) (k : Nat) (va : IVal) (lim p : Nat)
    (m : MemoryState) : Prop :=
  p < 2 ^ 64 ∧ k ≤ arrMax ∧ ∃ (U' : List CEnt) (D' : List Nat) (m₀' : MemoryState) (G' : List CEnt) (cap : Nat),
    StA K U' D' m₀' m G' (p :: Tx) ∧ Keep G Tx M G' m₀' ∧ RObj R.arrs m₀' va p ∧ BytesVal m p 4 1 ∧
    WordAt m (p + 16) cap ∧ k ≤ cap ∧ total G' (p :: Tx) ≤ lim

theorem StA.popFrame (h : StA K U D m₀ m G Tk) (d : Nat) : StA K U D (m₀.popFrame d) (m.popFrame d) G Tk :=
  ⟨h.view.popFrame d, heapInv_popFrame h.inv _, h.heap.frame (DFrame.popFrame [] _ _) (by simp) (by simp), h.closed⟩

theorem StA.depth (h : StA K U D m₀ m G Tk) (d : Nat) : StA K U D m₀ { m with depth := d } G Tk :=
  ⟨h.view.depth d, h.inv, h.heap.frame (DFrame.depth [] _ _) (by simp) (by simp), h.closed⟩

theorem ExclR.popFrame {R : RtCtx} {Tx : List Nat} {k lim p : Nat} {va : IVal} (h : ExclR R K G Tx M k va lim p m)
    (d : Nat) : ExclR R K G Tx M k va lim p (m.popFrame d) := by
  obtain ⟨h1, h2, U', D', m₀', G', cap, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, U', D', _, G', cap, h3.popFrame d, h4.ext h3.view (fun e he => ⟨_, h3.heap.obj e he⟩)
    (extends_popFrame _ _), RObj_mono_ext (extends_popFrame _ _) _ _ h5, h6, h7.mono (extends_popFrame _ _), h8⟩

/-- The count and the capacity of the new array at the end. -/
theorem StA.new_facts {Tx : List Nat} {ws : List Nat} {cap : Nat} (h : StA K U D m₀ m G (e.a :: Tx)) (he : e ∈ G)
    (h1 : refs G (e.a :: Tx) e.a = 1) (ha : ArrObjAt m₀ e.a ws) (hc : WordAt m₀ (e.a + 16) cap) :
    BytesVal m e.a 4 1 ∧ WordAt m (e.a + 16) cap := by
  have heU := h.heap.sub e he
  have ho := h.heap.obj e he
  have hA := (cArr_ws_view h.view h.heap.udisj heU ho ha).1
  have hs := hA.size
  exact ⟨h1 ▸ hA.count, view_scalar h.view h.heap.udisj heU ho hc (by omega) (by omega)⟩

/-- **The end of the copy**: `pg_dec` on the old array. -/
theorem drop_end {R : RtCtx} [CntR R] {mv : Prop} [Decidable mv] (hmv : ¬ mv) (hD : DecOK E) {Tx : List Nat} {cap k lim : Nat}
    {va : IVal} {regs : Regs} (h : FinSt mv K [] G (g.a :: Tx) (g.a :: Tx) M g cap regs m e U D m₀)
    (hr : RObj R.arrs m₀ va e.a) (hk : k ≤ arrMax) (hkc : k ≤ cap)
    (hlim : total G (g.a :: Tx) + g.ws.length ≤ lim) (f : Nat) :
    OkOrFail (runFrom T E xbs f xFin.ops.toList xFin.term regs m)
      fun r => ∃ p, r.1 = wptr p ∧ ExclR R K G Tx M k va lim p r.2 := by
  refine rf_cond xb_move xb_drop rfl rfl (ops_done (execOps_nil _ _ _)
    ⟨mv, inferInstance, h.regs.un, fun hh => absurd hh hmv, fun _ => ?_⟩) f
  have hS : StA K U D m₀ m (e :: G) (e.a :: g.a :: Tx) := ⟨h.view, h.inv, h.heap, h.closed⟩
  have hS' := hS.perm (List.Perm.swap g.a e.a Tx)
  have hglt := objAt_lt h.src.obj
  refine rf_ret (ops_call (vs := [wptr g.a]) (by simp [h.regs.x0]) ((hS'.dec hD (by omega)).mono ?_))
  rintro x ⟨hx, D', G', hsub, hS₁⟩
  refine ⟨_, hx, OkOrFail.ok ⟨wptr e.a, by simp [regs_set_apply, h.regs.b], e.a, rfl, ?_⟩⟩
  have helt := h.arr.lt
  have hev := h.arr.even
  have heG : e ∈ G' := by
    rcases hS₁.closed e.a (by simp) with h1 | h1
    · omega
    · obtain ⟨e', he', hea⟩ := List.mem_map.mp h1
      have := hS₁.heap.udisj.eq_of_a (hS₁.heap.sub e' he') (hS.heap.sub e List.mem_cons_self) hea
      exact this ▸ he'
  have href : refs G' (e.a :: Tx) e.a = 1 := by
    have h1 : refs (e :: G) (e.a :: g.a :: Tx) e.a = 1 :=
      BytesVal.unique_le4 (by omega) (cArr_ws_view h.view h.heap.udisj (h.heap.sub e List.mem_cons_self)
        (h.heap.obj e List.mem_cons_self) h.arr₀).1.count h.arr.count
    have h2 := refs_sublist hsub (e.a :: Tx) e.a
    have h3 := refs_cons_self G' Tx e.a
    rw [refs_cons_self, refs_cons_ne (Ne.symm h.ne)] at h1
    rw [refs_cons_self (e :: G)] at h2
    omega
  obtain ⟨h1, h2⟩ := hS₁.new_facts heG href h.arr₀ h.capa₀
  refine ⟨by omega, hk, U, D', m₀, G', cap, hS₁, hS'.keepDec hS₁ hsub
    ((h.keep.mono fun _ he => List.mem_cons_of_mem _ he).mono_T fun a ha => List.mem_append_left _ (List.mem_cons_of_mem _ ha))
    (fun a ha => List.mem_cons_of_mem _ ha), hr, h1, h2, hkc, ?_⟩
  have h3 := total_sublist hsub (e.a :: Tx)
  have h4 := h.tot
  simp only [total, List.length_cons, List.length_append] at h3 h4 hlim ⊢
  omega

/-- **The end of the move**: `pg_free` on the old array, which is detached. -/
theorem move_end {R : RtCtx} [CntR R] {mv : Prop} [Decidable mv] (hmv : mv) (hF : FreeOK E) {Tx : List Nat} {cap k lim : Nat}
    {va : IVal} {regs : Regs} {G₀ : List CEnt} {M₀ : MemoryState}
    (h : FinSt mv K [g.i] G (g.ws ++ Tx) Tx M g cap regs m e U D m₀)
    (hn : arrI g = none) (hgG : ∀ e ∈ G, e.a ≠ g.a) (hK : Keep G₀ Tx M₀ G M)
    (hr : RObj R.arrs m₀ va e.a) (hk : k ≤ arrMax) (hkc : k ≤ cap)
    (hlim : total G (g.ws ++ Tx) + 1 ≤ lim) (f : Nat) :
    OkOrFail (runFrom T E xbs f xFin.ops.toList xFin.term regs m)
      fun r => ∃ p, r.1 = wptr p ∧ ExclR R K G₀ Tx M₀ k va lim p r.2 := by
  refine rf_cond xb_move xb_drop rfl rfl (ops_done (execOps_nil _ _ _)
    ⟨mv, inferInstance, h.regs.un, fun _ => ?_, fun hh => absurd hmv hh⟩) f
  have hglt := objAt_lt h.src.obj
  have hgs := h.heap.udisj.size g h.gU
  have hfr : E (sym "pg_free") #[wptr g.a] m =
      .ok ({ m with objects := m.objects.modify g.i fun o => { o with live := false } }, #[wptr g.a]) := by
    unfold wptr PureVeir.Proof.ptrAt
    rw [hF.free (by omega) fun hal => h.heap.udisj.al hal g h.gU hn]
    exact pgFree_at h.src.obj (by omega) h.src.uniq
  refine rf_ret (ops_call (vs := [wptr g.a]) (by simp [h.regs.x0]) ?_)
  rw [show [wptr g.a].toArray = #[wptr g.a] from rfl, hfr]
  refine OkOrFail.ok ⟨_, rfl, OkOrFail.ok ⟨wptr e.a, by simp [regs_set_apply, h.regs.b], e.a, rfl, ?_⟩⟩
  obtain ⟨D', hv⟩ := (DFrame.kill_at g).view h.view (by simpa using h.gU)
  have hS₁ : StA K U D' m₀ { m with objects := m.objects.modify g.i fun o => { o with live := false } } (e :: G)
      (e.a :: Tx) := ⟨hv, h.inv, h.heap.kill h.gU fun e' he' => by
        rcases List.mem_cons.mp he' with rfl | he'
        · exact Ne.symm h.ne
        · exact hgG e' he', h.closed⟩
  have helt := h.arr.lt
  have href : refs (e :: G) (e.a :: Tx) e.a = 1 :=
    BytesVal.unique_le4 (by omega) (cArr_ws_view h.view h.heap.udisj (h.heap.sub e List.mem_cons_self)
      (h.heap.obj e List.mem_cons_self) h.arr₀).1.count h.arr.count
  obtain ⟨h1, h2⟩ := hS₁.new_facts List.mem_cons_self href h.arr₀ h.capa₀
  exact ⟨by omega, hk, U, D', m₀, e :: G, cap, hS₁, (hK.trans h.keep fun a ha =>
    List.mem_append_left _ (List.mem_append_right _ ha)).mono fun _ he => List.mem_cons_of_mem _ he, hr, h1, h2, hkc,
    by rw [h.tot]; exact hlim⟩

/-! ## The function -/

/-- **From the block `new` to the end**, for a shared array and for one of count 1. -/
theorem new_end [HasArr] {R : RtCtx} [CntR R] (hT : RcLink.TOK T) {wo : Arena.W}
    (hal : ∀ a m, E (sym "pg_alloc") a m = pgAlloc a (Arena.padO wo m)) (hF : FreeOK E) (hI : IncOK E) (hD : DecOK E)
    {Tx : List Nat} {va : IVal} {xs : List IVal} (hS : StA K U D m₀ m G (g.a :: Tx)) (hg : g ∈ G)
    (hA : CArr m g (refs G (g.a :: Tx) g.a)) (hx : arrOfI? va = some xs) (hsv : SVal va)
    (hxs : RXL R encL noInt m₀ xs g.ws) {cap k : Nat} (hcap : g.ws.length ≤ cap) (hc64 : 24 + 8 * cap < 2 ^ 64)
    (hk : k ≤ arrMax) (hkc : k ≤ cap) {regs : Regs} (h0 : regs "x0" = some (wptr g.a))
    (hn : regs "n" = some (w64 g.ws.length))
    (hun : regs "un" = some (.int 1 (.val (if refs G (g.a :: Tx) g.a = 1 then 1#1 else 0#1))))
    (hcn : regs "cn" = some (w64 cap)) (f : Nat) :
    OkOrFail (runFrom T E xbs f xNew.ops.toList xNew.term regs m)
      fun r => ∃ p, r.1 = wptr p ∧ ExclR R K G Tx m₀ k va (total G (g.a :: Tx) + xs.length) p r.2 := by
  have hl := hxs.length
  have hgU := hS.heap.sub g hg
  have hs := Src.of_cArr hA
  have hni := cArr_arrI hA
  by_cases h1 : refs G (g.a :: Tx) g.a = 1
  · -- the old array leaves the heap, and its elements are held
    have hcl₁ : ∀ {s t : List CEnt}, G = s ++ g :: t → CClosed (s ++ t) (g.ws ++ Tx) := fun h => by
      subst h; exact closed_detach hS.closed h1
    obtain ⟨s, t, hst⟩ := List.append_of_mem hg
    have hcl := hcl₁ hst
    obtain ⟨hch, -, -, hne⟩ := (hst ▸ hS.heap : Reu.CHeapX K [] U m (s ++ g :: t) (g.a :: Tx)).detach
      (by rw [← hst]; exact h1) hni
    have hsub : ∀ e ∈ s ++ t, e ∈ G := fun e he => by
      rw [hst]; exact (List.Sublist.append_left (List.sublist_cons_self g t) s).subset he
    have hK : Keep G Tx m₀ (s ++ t) m₀ := (Keep.refl G Tx m₀).sub (Tk := g.ws ++ Tx)
      (fun a ha => List.mem_append_right _ ha) hsub hS.heap.nodup (fun e he => (hS.heap.obj e he).even) hcl
    refine new_loop (mv := refs G (g.a :: Tx) g.a = 1) (X := [g.i]) (G := s ++ t) (Tk := g.ws ++ Tx) (Tf := Tx) hT hI hal
      (fun hh => absurd h1 hh) hgU hcap hc64 (by simp [tk, h1]) hs hS.view hS.inv hch hcl h0 hn hun hcn ?_ f
    intro regs m' e U' D' m₁ hfin
    have hr : RObj R.arrs m₁ va e.a := robj_new hS.view hch hcl hfin.keep hx hsv hxs
      (fun w hw => .root w (List.mem_append_left _ hw)) hfin.arr₀
    refine move_end h1 hF hfin hni hne hK hr hk hkc ?_
    have hw := wlen_of_none hni
    rw [hst]
    simp only [total, List.length_cons, List.length_append, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons]
    omega
  · refine new_loop (mv := refs G (g.a :: Tx) g.a = 1) (X := []) (G := G) (Tk := g.a :: Tx) (Tf := g.a :: Tx) hT hI hal
      (fun _ => hg) hgU hcap hc64 ?_ hs hS.view hS.inv hS.heap hS.closed h0 hn hun hcn ?_ f
    · simp only [tk, h1, ite_false, List.take_length]
      exact List.Perm.append_right _ (List.reverse_perm _)
    · intro regs m' e U' D' m₁ hfin
      have hr : RObj R.arrs m₁ va e.a := robj_new hS.view hS.heap hS.closed hfin.keep hx hsv hxs
        (fun w hw => .field g w hg (.root _ List.mem_cons_self) hw) hfin.arr₀
      exact drop_end h1 hD hfin hr hk hkc (by omega)

/-- The operations of the first block. -/
def xEntry : List MOp :=
  [.load "rc" (.i 32) "x0", .gep "ps" "x0" 8, .load "n" (.i 64) "ps", .gep "pc" "x0" 16, .load "c" (.i 64) "pc",
    .const "o32" (.i 32) 1, .icmp "un" 0 (.i 32) "rc" "o32", .icmp "fits" 7 (.i 64) "x1" "c", .const "lim" (.i 64) arrMax,
    .icmp "ok" 7 (.i 64) "x1" "lim"]

/-- The registers after the first block. -/
structure EntR (regs : Regs) (a n c k cnt : Nat) : Prop where
  x0 : regs "x0" = some (wptr a)
  x1 : regs "x1" = some (w64 k)
  nn : regs "n" = some (w64 n)
  cc : regs "c" = some (w64 c)
  un : regs "un" = some (.int 1 (.val (if cnt = 1 then 1#1 else 0#1)))
  fits : regs "fits" = some (.int 1 (.val (if k ≤ c then 1#1 else 0#1)))
  ok : regs "ok" = some (.int 1 (.val (if k ≤ arrMax then 1#1 else 0#1)))

omit [NumM] [LiveB] in
theorem entry_run (hT : RcLink.TOK T) {a n c k cnt : Nat} (ha : a < 2 ^ 64) (h0 : a ≠ 0) (hk : k < 2 ^ 64)
    (h4 : ScalarAt m a 4 cnt) (h8 : WordAt m (a + 8) n) (h16 : WordAt m (a + 16) c) {regs : Regs}
    (hx : regs "x0" = some (wptr a)) (hx1 : regs "x1" = some (w64 k)) :
    ∃ regs', execOps T E xEntry (regs, m) = .ok (regs', m) ∧ EntR regs' a n c k cnt := by
  obtain ⟨sg, h32⟩ := hT.int 32
  obtain ⟨sg', h64⟩ := hT.int 64
  have l4 := llvmLoad_i32_of_scalarAt h4 h0 h32
  have l8 := llvmLoad_i64_of_wordAt h8 (by omega) h64
  have l16 := llvmLoad_i64_of_wordAt h16 (by omega) h64
  have hc32 : cnt < 2 ^ 32 := by simpa using h4.1
  have hc : c < 2 ^ 64 := by simpa using h16.1
  have hqa : (ptrAt a).address.toNat = a := ptrAt_address ha
  generalize hr : ((((((regs.set "rc" (.int 32 (.val (BitVec.ofNat 32 cnt)))).set "ps" (wptr (a + 8))).set "n" (w64 n)).set
    "pc" (wptr (a + 16))).set "c" (w64 c)).set "o32" (.int 32 (.val (BitVec.ofNat 32 1)))) = r₁
  have e1 : ∀ os, execOps T E (.load "rc" (.i 32) "x0" :: .gep "ps" "x0" 8 :: .load "n" (.i 64) "ps" ::
      .gep "pc" "x0" 16 :: .load "c" (.i 64) "pc" :: .const "o32" (.i 32) 1 :: os) (regs, m) =
      execOps T E os (r₁, m) := fun os => by
    unfold wptr at hx
    rw [← hr]
    ops [hx, l4, l8, l16, hqa, wptr, w64]
  have hr0 : r₁ "x0" = some (wptr a) := by rw [← hr]; simp [regs_set_apply, hx]
  have hr1 : r₁ "x1" = some (w64 k) := by rw [← hr]; simp [regs_set_apply, hx1]
  have hrn : r₁ "n" = some (w64 n) := by rw [← hr]; simp [regs_set_apply]
  have hrc : r₁ "c" = some (w64 c) := by rw [← hr]; simp [regs_set_apply]
  have hrr : r₁ "rc" = some (.int 32 (.val (BitVec.ofNat 32 cnt))) := by rw [← hr]; simp [regs_set_apply]
  have hro : r₁ "o32" = some (.int 32 (.val (BitVec.ofNat 32 1))) := by rw [← hr]; simp [regs_set_apply]
  refine ⟨(((r₁.set "un" (.int 1 (.val (if cnt = 1 then 1#1 else 0#1)))).set "fits"
    (.int 1 (.val (if k ≤ c then 1#1 else 0#1)))).set "lim" (w64 arrMax)).set "ok"
    (.int 1 (.val (if k ≤ arrMax then 1#1 else 0#1))), ?_, ?_⟩
  · unfold xEntry
    rw [e1, execOps_cons, op_eq hrr hro hc32 (by decide), Interp.bind_ok, execOps_cons,
      op_le (k := k) (L := c) (by simp [regs_set_apply, hr1]) (by simp [regs_set_apply, hrc]) hk hc, Interp.bind_ok, execOps_cons,
      show execOp T E (.const "lim" (.i 64) arrMax) (_, m) = .ok (Regs.set _ "lim" (w64 arrMax), m) from rfl,
      Interp.bind_ok, execOps_cons, op_le (k := k) (L := arrMax) (by simp [regs_set_apply, hr1])
        (by simp [regs_set_apply]) hk (by decide), Interp.bind_ok]
    rfl
  · constructor <;> simp [regs_set_apply, hr0, hr1, hrn, hrc]

/-- **The emitted `pg_arr_excl` meets its contract.** -/
theorem exclOK_emitted [HasArr] {R : RtCtx} [CntR R] (hT : RcLink.TOK T) {wo : Arena.W}
    (hal : ∀ a m, E (sym "pg_alloc") a m = pgAlloc a (Arena.padO wo m)) (hF : FreeOK E) (hI : IncOK E) (hD : DecOK E)
    (F : Nat) {call : CallOracle}
    (hc : ∀ a m, call (sym "pg_arr_excl") a m = runFuncCFG T E F ArrFn.exclFn a m) : ExclOK R call := by
  intro K U G Tx a k va xs m m₀ D h hx ha hsv halt hk
  rw [hc]
  obtain ⟨g, hg, rfl, hobj, hxs, hA⟩ := h.arr hx ha (.inr (by simp))
  have hS := h.depth (m.depth + 1)
  have hA' : CArr { m with depth := m.depth + 1 } g (refs G (g.a :: Tx) g.a) :=
    (cArr_ws_view hS.view hS.heap.udisj (hS.heap.sub g hg) (hS.heap.obj g hg) hobj).1
  have hl := hxs.length
  have hsz := hA'.size
  have hlt := hA'.lt
  obtain ⟨c, hcw, hcap, hin⟩ := hA'.bounds
  obtain ⟨regs, hrun, hR⟩ := entry_run (E := E) hT (k := k)
    (regs := Regs.set (Regs.set (fun _ => none) "x1" (w64 k)) "x0" (wptr g.a)) (by omega)
    hA'.ne0 hk (hA'.obj.scalarAt (by omega) (by omega) hA'.count) hA'.arr.2.2.2.1 hcw (by simp [regs_set_apply])
    (by simp [regs_set_apply])
  show OkOrFail (runFrom T E xbs F xEntry (.condBr "ok" "room" [] "big" [])
    (Regs.set (Regs.set (fun _ => none) "x1" (w64 k)) "x0" (wptr g.a)) { m with depth := m.depth + 1 } >>= _) _
  refine OkOrFail.bind (Q := fun r => ∃ p, r.1 = wptr p ∧
    ExclR R K G Tx m₀ k va (total G (g.a :: Tx) + xs.length) p r.2) ?_ ?_
  · refine rf_cond xb_room xb_big rfl rfl (ops_done hrun ⟨k ≤ arrMax, inferInstance, hR.ok, fun hk1 => ?_, fun _ => ?_⟩) F
    · refine rf_cond xb_fit xb_grow rfl rfl (ops_done (execOps_nil _ _ _)
        ⟨k ≤ c, inferInstance, hR.fits, fun hk2 => ?_, fun hk2 => ?_⟩)
      · refine rf_cond xb_same xb_copy rfl rfl (ops_done (execOps_nil _ _ _)
          ⟨refs G (g.a :: Tx) g.a = 1, inferInstance, hR.un, fun h1 => ?_, fun _ => ?_⟩)
        · refine rf_ret (ops_done (execOps_nil _ _ _) ⟨_, hR.x0, g.a, rfl, halt, hk1, U, D, m₀, G, c, hS,
            Keep.refl G Tx m₀, ha, h1 ▸ hA'.count, hcw, hk2, Nat.le_add_right _ _⟩)
        · exact rf_br xb_new (ops_done (execOps_nil _ _ _) ⟨[w64 c], regs.set "cn" (w64 c), by simp [hR.cc], rfl,
            new_end hT hal hF hI hD hS hg hA' hx hsv hxs hcap (by omega) hk1 hk2 (by simp [regs_set_apply, hR.x0])
              (by simp [regs_set_apply, hR.nn]) (by simp only [regs_set_apply, hR.un]; rfl) (by simp)⟩)
      · have hkm : k ≤ 2 ^ 31 := hk1
        refine rf_br xb_new (ops_done (regs' := (regs.set "two" (w64 2)).set "c2" (w64 (k * 2)))
          (m' := { m with depth := m.depth + 1 }) ?_ ⟨[w64 (k * 2)],
          ((regs.set "two" (w64 2)).set "c2" (w64 (k * 2))).set "cn" (w64 (k * 2)), by simp, rfl,
          new_end (cap := k * 2) hT hal hF hI hD hS hg hA' hx hsv hxs (by omega) (by omega) hk1 (by omega)
            (by simp [regs_set_apply, hR.x0]) (by simp [regs_set_apply, hR.nn])
            (by simp only [regs_set_apply, hR.un]; rfl) (by simp)⟩)
        have hx1 := hR.x1
        unfold w64 at hx1 ⊢
        show execOps T E [.const "two" (.i 64) 2, .binop "c2" "mul" (.i 64) "x1" "two"] _ = _
        ops [hx1, ← w64_mul]
    · exact big_run hal
  · rintro ⟨rv, m'⟩ ⟨p, hp, hX⟩
    replace hp : rv = wptr p := hp
    subst hp
    obtain ⟨h1, h2, U', D', m₀', G', cap, h3⟩ := hX.popFrame m.depth
    exact OkOrFail.ok ⟨p, rfl, h1, h2, U', D', m₀', G', cap, h3⟩

end PureVeir.Proof.RcMain.Free.Arr
