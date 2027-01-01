module

public import PureVeir.Proof.ArrMain.BytHeap
public import PureVeir.Proof.ArrMain.Updates
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic

/-!
# The run of `pg_bytes_excl`

As `Excl.lean`, without a loop: the bytes are copied by one `memcpy`, and they own nothing.

* `op_gepDyn`, `op_memcpy`, `op_and1`: single operations;
* `newB_run`: the code `BytFn.newOps` makes a cell with the header of a byte array;
* `Cell.copyB`: the copy of bytes of an object into the cell;
* **`ExclB`**: the contract of `pg_bytes_excl`; **`exclB_emitted`**: the code meets it.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Arr

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free.Reu (rankAny Held Keep SVal SVals SVals_iff CntR CntBound total_sublist)
open PureVeir.Proof.RcMain.Free.Bor (viewPadO heapInvPadO)

attribute [local instance] rankAny

/-! ## Operations -/

section
variable {T : MTy → TypeAttr} {E : CallOracle} {regs : Regs} {m m' : MemoryState}

theorem gepDyn_at (a i : Nat) :
    (⟨UInt64.ofInt (((ptrAt a).address.toNat : Int) + (BitVec.ofNat 64 i).toInt)⟩ : Pointer) = ptrAt (a + i) := by
  have ha : ((ptrAt a).address.toNat : Int) = (a % 2 ^ 64 : Nat) := by simp [ptrAt, UInt64.toNat_ofNat']
  have hi := BitVec.toInt_eq_toNat_cond (BitVec.ofNat 64 i)
  rw [BitVec.toNat_ofNat] at hi
  unfold ptrAt at ha ⊢
  congr 1
  apply UInt64.toNat_inj.mp
  rw [ha, hi]
  unfold UInt64.ofInt
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  split <;> omega

/-- The address of a byte. -/
theorem op_gepDyn {d a i : String} {b k : Nat} (ha : regs a = some (wptr b)) (hi : regs i = some (w64 k)) :
    execOp T E (.gepDyn d a i) (regs, m) = .ok (regs.set d (wptr (b + k)), m) := by
  unfold wptr w64 at *
  simp only [execOp, ha, hi]
  rw [gepDyn_at]

theorem op_memcpy {d s n : String} {q p len : Nat} (hd : regs d = some (wptr q)) (hs : regs s = some (wptr p))
    (hn : regs n = some (w64 len)) (hl : len < 2 ^ 64) (hc : m.memcpy (ptrAt q) (ptrAt p) len = .ok m') :
    execOp T E (.memcpy d s n) (regs, m) = .ok (regs, m') := by
  unfold wptr w64 at *
  have h1 : (BitVec.ofNat 64 len).toNat = len := by simpa using hl
  simp only [execOp, hd, hs, hn, h1]
  by_cases h0 : len = 0
  · subst h0
    rw [memcpy_eq _ _ _ _ (by omega)] at hc
    cases hc
    rfl
  · rw [ite_eq_right h0, hc]; rfl
end

/-! ## A byte array that is read -/

/-- The object `g` is live and has the bytes `bs`. It is an object of the heap or detached from it. -/
structure SrcB (m : MemoryState) (g : CEnt) (bs : List Nat) : Prop where
  obj : ObjAt m g.i g.a g.s
  uniq : ObjUniq m g.i g.a
  els : ∀ k (hk : k < bs.length), BytesVal m (g.a + 24 + k) 1 bs[k]
  len : 24 + bs.length ≤ g.s

theorem SrcB.inObj {m m' : MemoryState} {g e : CEnt} {bs : List Nat} (h : SrcB m g bs) (hi : InObj e m m')
    (hd : g.a + g.s ≤ e.a ∨ e.a + e.s ≤ g.a) : SrcB m' g bs := by
  have hl := h.len
  have hlt := objAt_lt h.obj
  exact ⟨hi.objAt h.obj, fun j o hj => h.uniq j o (by rw [← hi.objects]; exact hj), fun k hk => (h.els k hk).congr
    fun j hj => hi.bytes _ (by omega) (by omega), hl⟩

theorem SrcB.of [NumM] {m : MemoryState} {g : CEnt} {n : Nat} {bs : List Nat} (h : CByt m g n) (ho : ByteObjAt m g.a bs) :
    SrcB m g bs := by
  obtain ⟨cap, h1, -, h3, -⟩ := ho.capa
  have := h.inside cap h3
  exact ⟨h.obj, h.uniq, fun k hk => ho.el hk, by omega⟩

/-! ## A new byte array -/

/-! ## The blocks -/

abbrev ybs : List MBlock := BytFn.exclFn.blocks

def yRoom : MBlock := ArrFn.blk "room" [] [] (.condBr "fits" "fit" [] "grow" [])
def yFit : MBlock := ArrFn.blk "fit" [] [] (.condBr "un" "same" [] "copy" [])
def ySame : MBlock := ArrFn.blk "same" [] [] (.ret ("x0", .ptr))
def yCopy : MBlock := ArrFn.blk "copy" [] [] (.br "new" [("c", .i 64)])
def yGrow : MBlock :=
  ArrFn.blk "grow" [] [.const "two" (.i 64) 2, .binop "c2" "mul" (.i 64) "x1" "two"] (.br "new" [("c2", .i 64)])
def yNew : MBlock := ArrFn.blk "new" [("cn", .i 64)] (BytFn.newOps "n" "cn" ++ [.gep "sp" "x0" (24 : Nat),
  .gep "dp" "b" (24 : Nat), .memcpy "dp" "sp" "n"]) (.condBr "un" "move" [] "drop" [])
def yMove : MBlock := ArrFn.blk "move" [] [.call "r1" .ptr "pg_free" [("x0", .ptr)]] (.ret ("b", .ptr))
def yDrop : MBlock := ArrFn.blk "drop" [] [.call "r2" .ptr "pg_dec" [("x0", .ptr)]] (.ret ("b", .ptr))

theorem yb_big : blockOf ybs "big" = some ArrFn.big := rfl
theorem yb_room : blockOf ybs "room" = some yRoom := rfl
theorem yb_fit : blockOf ybs "fit" = some yFit := rfl
theorem yb_same : blockOf ybs "same" = some ySame := rfl
theorem yb_copy : blockOf ybs "copy" = some yCopy := rfl
theorem yb_grow : blockOf ybs "grow" = some yGrow := rfl
theorem yb_new : blockOf ybs "new" = some yNew := rfl
theorem yb_move : blockOf ybs "move" = some yMove := rfl
theorem yb_drop : blockOf ybs "drop" = some yDrop := rfl

variable [NumM] [LiveB] {K U G : List CEnt} {X D Tk : List Nat} {m₀ m M : MemoryState} {g e : CEnt} {T : MTy → TypeAttr}
  {E : CallOracle}

/-- The registers that `newOps` writes. -/
def newRegsB : List String := ["k24", "sz", "b", "hd", "b8", "b16"]

/-- **`newOps` makes a cell** with the header of a byte array of the length `nv` and the capacity `cap`. -/
theorem newB_run {wo : Arena.W} (hal : ∀ a m, E (sym "pg_alloc") a m = pgAlloc a (Arena.padO wo m)) {n c : String}
    {regs : Regs} {nv cap : Nat} (hn : regs n = some (w64 nv)) (hc : regs c = some (w64 cap)) (hnn : n ∉ newRegsB)
    (hcn : c ∉ newRegsB) (hnv : nv < 2 ^ 64) (hcap : 24 + cap < 2 ^ 64)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hh : Reu.CHeapX K X U m G Tk) (hcl : CClosed G Tk)
    {os : List MOp} {P : Regs × MemoryState → Prop}
    (hP : ∀ (r : Regs) (m' : MemoryState) (e : CEnt) (D' : List Nat) (m₀' : MemoryState),
      (∀ x, x ∉ newRegsB → r x = regs x) → r "b" = some (wptr e.a) → e.ws = [] →
      Cell K X (e :: U) D' m₀' m' G Tk e → HdrB m' e nv cap → Keep G (Tk ++ G.map CEnt.a) m₀ G m₀' →
      (∀ g ∈ U, g.a ≠ e.a ∧ ∀ bs, SrcB m g bs → SrcB m' g bs) → OkOrFail (execOps T E os (r, m')) P) :
    OkOrFail (execOps T E (BytFn.newOps n c ++ os) (regs, m)) P := by
  simp only [newRegsB, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnn hcn
  unfold BytFn.newOps
  simp only [List.cons_append, List.nil_append]
  refine ops_step (r₁ := regs.set "k24" (w64 24)) rfl (ops_step (op_add (x := cap) (y := 24)
    (by simp [regs_set_apply, hcn, hc]) (by simp)) (ops_call (vs := [w64 (cap + 24)]) (by simp) ?_))
  rw [Nat.add_comm cap 24]
  rw [hal, show [w64 (24 + cap)].toArray = #[.int 64 (.val (BitVec.ofNat 64 (24 + cap)))] from rfl, pgAlloc_eq]
  obtain ⟨D₁, hv₁⟩ := viewPadO (w := wo) hv
  cases ha : (Arena.padO wo m).alloc (UInt64.ofNat (24 + cap)) none with
  | ub op => exact absurd ha (alloc_ne_ub _ _ _ op)
  | fail op => exact OkOrFail.fail'
  | ok res =>
    obtain ⟨m1, P'⟩ := res
    obtain ⟨D₂, m₂, hcell, hK⟩ := cell_new hv₁ (heapInvPadO hinv) (Reu.cHeapPadO hh) hcl hcap (by omega) (ws := [])
      (by simp) ha
    obtain ⟨n1, n2, n3, e1, e2, e3, hH, hio, m₃, hcell', hK'⟩ := hcell.headerB hnv (show cap < 2 ^ 64 by omega) rfl
    have hPlt : P'.address.toNat < 2 ^ 64 := P'.address.toNat_lt
    have hP' : ptrAt P'.address.toNat = P' := ptrAt_toNat P'
    refine OkOrFail.ok ⟨_, rfl, ?_⟩
    rw [show RuntimeValue.addr (.val P') = wptr P'.address.toNat by unfold wptr; rw [hP']]
    refine ops_step (r₁ := _) rfl (ops_step (op_store (rv := w64 bytHdr1) (q := P'.address.toNat) (by simp; rfl)
      (by simp [regs_set_apply]) e1) (ops_step (op_gep (k := 8) (b := P'.address.toNat) (by simp [regs_set_apply]) hPlt)
      (ops_step (op_store (rv := w64 nv) (by simp [regs_set_apply, hnn, hn]) (by simp) e2)
      (ops_step (op_gep (k := 16) (b := P'.address.toNat) (by simp [regs_set_apply]) hPlt)
      (ops_step (op_store (rv := w64 cap) (by simp [regs_set_apply, hcn, hc]) (by simp) e3) ?_)))))
    refine hP _ n3 _ D₂ m₃ ?_ ?_ rfl hcell' hH
      (((Reu.keepPad hinv).trans hK fun _ h => h).trans hK' fun _ h => h) fun g hg => ?_
    · intro x hx
      simp only [newRegsB, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp [regs_set_apply, hx]
    · simp [regs_set_apply]
    · have hU := hcell'.heap.udisj
      have hm := (alloc_ok ha).1
      have hne : g.a ≠ P'.address.toNat := fun he => (List.nodup_cons.mp hU.nodup).1 (he ▸ List.mem_map.mpr ⟨g, hg, rfl⟩)
      refine ⟨hne, fun bs hs => ?_⟩
      have hs1 : SrcB m1 g bs := by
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

/-- **The copy** of the bytes `xs` of the object `g` into the cell. -/
theorem Cell.copyB (h : Cell K X U D m₀ m G Tk e) {n cap k : Nat} (hH : HdrB m e n cap) (hg : g ∈ U) (hne : g.a ≠ e.a)
    {bs : List Nat} (hs : SrcB m g bs) {xs : List Nat} (hx : ∀ i (hi : i < xs.length), ∃ hj : k + i < bs.length, xs[i] = bs[k + i])
    (hk : k + xs.length ≤ bs.length) (hc : xs.length ≤ cap) :
    ∃ m', m.memcpy (ptrAt (e.a + 24)) (ptrAt (g.a + 24 + k)) xs.length = .ok m' ∧ HdrB m' e n cap ∧ SrcB m' g bs ∧
      (∀ i (hi : i < xs.length), BytesVal m' (e.a + 24 + i) 1 xs[i]) ∧
      ∃ m₀', Cell K X U D m₀' m' G Tk e ∧ Keep G (Tk ++ G.map CEnt.a) m₀ G m₀' := by
  have hlt := h.lt
  have hglt := objAt_lt hs.obj
  have hl := hs.len
  have hlen := hH.len
  have hdis := (h.heap.udisj.disj g hg e h.mem hne).2
  have hlive : ∀ {n : MemoryState}, ObjAt n g.i g.a g.s → LiveHolds n (g.a + 24 + k) xs.length :=
    fun ⟨o, hoi, hl, _, hb, hs, _⟩ => ⟨o, Array.mem_of_getElem? hoi, hl, by omega, by omega, by omega⟩
  obtain ⟨hb1, hb2⟩ := h.live2 (b := e.a + 24) (k := xs.length) (by omega) (by omega)
  have hsrc : ∀ i (hi : i < xs.length), BytesVal m (g.a + 24 + k + i) 1 xs[i] := fun i hi => by
    obtain ⟨hj, he⟩ := hx i hi
    rw [he, Nat.add_assoc (g.a + 24)]; exact hs.els (k + i) hj
  obtain ⟨m', m₀', hcp, h1, -, hB⟩ := both_cpy h.view h.inv (xs := xs) (hlive hs.obj)
    (hlive (Live.Bor.objAt_view h.view hs.obj)) hb1 hb2 (by omega) (by have := h.ne0; omega) (by omega) hsrc fun i hi =>
      (hsrc i hi).congr fun j hj => h.view.bytes _ (by omega) fun c hc => by
        have := h.heap.udisj.rcAvoid hg (b := g.a + 24 + k + i + j) (k := 1) (by omega) (by omega) c hc; omega
  obtain ⟨hc', hK⟩ := h.both hB (by omega) (by omega)
  have mv : ∀ {b k v : Nat}, e.a ≤ b → b + k ≤ e.a + 24 → BytesVal m b k v → BytesVal m' b k v := fun h1 h2 hb =>
    hb.of_sameOutside hB.so (by omega) (by omega)
  refine ⟨m', hcp, ⟨mv (by omega) (by omega) hH.count, mv (by omega) (by omega) hH.other, mv (by omega) (by omega) hH.tag,
    mv (by omega) (by omega) hH.size, mv (by omega) (by omega) hH.capa, hH.len⟩, hs.inObj (e := e)
    ⟨hB.so.objects, hB.so.globals, fun b hb hd => hB.so.bytes b hb (by omega)⟩ hdis, h1, m₀', hc', hK⟩

/-! ## The contract -/

/-- **The result of `pg_bytes_excl`** at the address `p`; `lim` bounds the references. -/
def ExclRB (K G : List CEnt) (Tx : List Nat) (M : MemoryState) (k : Nat) (bs : List Nat) (lim p : Nat) (m : MemoryState) :
    Prop :=
  p < 2 ^ 64 ∧ k ≤ arrMax ∧ ∃ (U' : List CEnt) (D' : List Nat) (m₀' : MemoryState) (G' : List CEnt) (cap : Nat),
    StA K U' D' m₀' m G' (p :: Tx) ∧ Keep G Tx M G' m₀' ∧ ByteObjAt m₀' p bs ∧ BytesVal m p 4 1 ∧
    WordAt m (p + 16) cap ∧ k ≤ cap ∧ total G' (p :: Tx) ≤ lim

/-- **`pg_bytes_excl(a, k)`** consumes the byte array `a` and returns a byte array `p` with the same bytes, the count 1 and
    room for at least `k` bytes. It fails for `k > arrMax`. -/
def ExclB (call : CallOracle) : Prop :=
  ∀ (K U G : List CEnt) (Tx : List Nat) (a k : Nat) (bs : List Nat) (m m₀ : MemoryState) (D : List Nat),
    StA K U D m₀ m G (a :: Tx) → ByteObjAt m₀ a bs → a < 2 ^ 64 → k < 2 ^ 64 →
    OkOrFail (call (sym "pg_bytes_excl") #[wptr a, w64 k] m) fun r =>
      ∃ p, r.2 = #[wptr p] ∧ ExclRB K G Tx m₀ k bs (total G (a :: Tx) + 1) p r.1

theorem ExclRB.popFrame {Tx : List Nat} {k lim p : Nat} {bs : List Nat} (h : ExclRB K G Tx M k bs lim p m) (d : Nat) :
    ExclRB K G Tx M k bs lim p (m.popFrame d) := by
  obtain ⟨h1, h2, U', D', m₀', G', cap, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, U', D', _, G', cap, h3.popFrame d, h4.ext h3.view (fun e he => ⟨_, h3.heap.obj e he⟩)
    (extends_popFrame _ _), h5.mono (extends_popFrame _ _), h6, h7.mono (extends_popFrame _ _), h8⟩

/-- The object at a held reference with a byte object. -/
theorem StA.bytAt (h : StA K U D m₀ m G Tk) {bs : List Nat} {a : Nat} (ho : ByteObjAt m₀ a bs)
    (hp : a % 2 = 1 ∨ a ∈ Tk ++ G.flatMap CEnt.ws) :
    ∃ g ∈ G, g.a = a ∧ ByteObjAt m g.a bs ∧ CByt m g (refs G Tk g.a) := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ((h.closed a (hp.resolve_left (by have := ho.1; omega))).resolve_left
    (by have := ho.1; omega))
  obtain ⟨hB, ho'⟩ := cByt_view h.view h.heap.udisj (h.heap.sub g hg) (h.heap.obj g hg) ho
  exact ⟨g, hg, rfl, ho', hB⟩

/-- The count and the capacity of the new byte array at the end. -/
theorem StA.new_factsB {Tx : List Nat} {bs : List Nat} {cap : Nat} (h : StA K U D m₀ m G (e.a :: Tx)) (he : e ∈ G)
    (h1 : refs G (e.a :: Tx) e.a = 1) (ha : ByteObjAt m₀ e.a bs) (hc : WordAt m₀ (e.a + 16) cap) :
    BytesVal m e.a 4 1 ∧ WordAt m (e.a + 16) cap := by
  have heU := h.heap.sub e he
  have ho := h.heap.obj e he
  have hA := (cByt_view h.view h.heap.udisj heU ho ha).1
  have hs := hA.size
  exact ⟨h1 ▸ hA.count, view_scalar h.view h.heap.udisj heU ho hc (by omega) (by omega)⟩

/-! ## From `new` to the end -/

/-- The state after the block `new`: the new byte array `e` is an object of the heap. -/
structure FinB (K : List CEnt) (X : List Nat) (G : List CEnt) (Tk : List Nat) (M : MemoryState) (g : CEnt) (bs : List Nat)
    (cap : Nat) (m : MemoryState) (e : CEnt) (U : List CEnt) (D : List Nat) (m₀ : MemoryState) : Prop where
  view : CountViewD (U.map CEnt.a) D m₀ m
  inv : HeapInv m₀
  heap : Reu.CHeapX K X U m (e :: G) (e.a :: Tk)
  closed : CClosed (e :: G) (e.a :: Tk)
  byt : CByt m e 1
  byt₀ : ByteObjAt m₀ e.a bs
  capa₀ : WordAt m₀ (e.a + 16) cap
  tot : total (e :: G) (e.a :: Tk) = total G Tk + 1
  keep : Keep G (Tk ++ G.map CEnt.a) M G m₀
  gU : g ∈ U
  ne : g.a ≠ e.a
  src : SrcB m g bs

/-- **The block `new`**: a new byte array with the bytes of `g`. -/
theorem newB_block [HasArr] {wo : Arena.W} (hal : ∀ a m, E (sym "pg_alloc") a m = pgAlloc a (Arena.padO wo m)) (hgU : g ∈ U)
    {bs : List Nat} {cap : Nat} (hcap : bs.length ≤ cap) (hc64 : cap ≤ 2 ^ 32) (hs : SrcB m g bs)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hh : Reu.CHeapX K X U m G Tk) (hcl : CClosed G Tk)
    {regs : Regs} (h0 : regs "x0" = some (wptr g.a)) (hn : regs "n" = some (w64 bs.length))
    (hcn : regs "cn" = some (w64 cap)) {P : Regs × MemoryState → Prop}
    (hfin : ∀ (r : Regs) m' e U' D' m₁, (∀ x, x ∉ "sp" :: "dp" :: newRegsB → r x = regs x) → r "b" = some (wptr e.a) →
      FinB K X G Tk m₀ g bs cap m' e U' D' m₁ → P (r, m')) :
    OkOrFail (execOps T E yNew.ops.toList (regs, m)) P := by
  refine newB_run hal hn hcn (by decide) (by decide) (by omega) (by omega) hv hinv hh hcl ?_
  intro r m1 e D₁ m₁ hf hb hws hc hH hK hsrc
  obtain ⟨hga, hs1⟩ := hsrc g hgU
  have hs1 := hs1 bs hs
  have hglt := objAt_lt hs1.obj
  have helt := hc.lt
  obtain ⟨m2, hcp, hH2, hs2, hel, m₂, hc2, hK2⟩ := hc.copyB (k := 0) hH (List.mem_cons_of_mem _ hgU) hga hs1 (xs := bs)
    (fun i hi => ⟨by omega, by simp⟩) (by omega) hcap
  have e1 := (hf "x0" (by decide)).trans h0
  have e2 := (hf "n" (by decide)).trans hn
  refine ops_step (op_gep e1 (by omega)) (ops_step (op_gep (b := e.a) (by simp [regs_set_apply, hb]) (by omega))
    (ops_step (op_memcpy (q := e.a + 24) (p := g.a + 24) (len := bs.length) (by simp) (by simp [regs_set_apply])
      (by simp [regs_set_apply, e2]) (by omega) hcp) (ops_nil ?_)))
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hc2.enterB hws hH2 hcap hc64 hel
  refine hfin _ m2 e (e :: U) D₁ m₂ (fun x hx => ?_) (by simp [regs_set_apply, hb])
    ⟨hc2.view, hc2.inv, a1, a2, a3, a4, a5, a6, hK.trans hK2 fun _ h => h, List.mem_cons_of_mem _ hgU, hga, hs2⟩
  simp only [List.mem_cons, not_or] at hx
  rw [← hf x hx.2.2]
  simp [regs_set_apply, hx.1, hx.2.1]

/-- **From the block `new` to the end**, for a shared byte array and for one of count 1. -/
theorem newB_end [HasArr] {wo : Arena.W} (hal : ∀ a m, E (sym "pg_alloc") a m = pgAlloc a (Arena.padO wo m))
    (hF : FreeOK E) (hD : DecOK E) {Tx : List Nat} (hS : StA K U D m₀ m G (g.a :: Tx)) (hg : g ∈ G)
    (hB : CByt m g (refs G (g.a :: Tx) g.a)) {bs : List Nat} (ho : ByteObjAt m g.a bs) {cap k : Nat}
    (hcap : bs.length ≤ cap) (hc64 : cap ≤ 2 ^ 32) (hk : k ≤ arrMax) (hkc : k ≤ cap) {regs : Regs}
    (h0 : regs "x0" = some (wptr g.a)) (hn : regs "n" = some (w64 bs.length))
    (hun : regs "un" = some (.int 1 (.val (if refs G (g.a :: Tx) g.a = 1 then 1#1 else 0#1))))
    (hcn : regs "cn" = some (w64 cap)) (f : Nat) :
    OkOrFail (runFrom T E ybs f yNew.ops.toList yNew.term regs m)
      fun r => ∃ p, r.1 = wptr p ∧ ExclRB K G Tx m₀ k bs (total G (g.a :: Tx) + 1) p r.2 := by
  have hgU := hS.heap.sub g hg
  have hs := SrcB.of hB ho
  have hni : arrI g = none := arrI_none (by rw [hB.ws]; simp)
  by_cases h1 : refs G (g.a :: Tx) g.a = 1
  · -- the old byte array leaves the heap and goes to `pg_free`
    obtain ⟨s, t, hst⟩ := List.append_of_mem hg
    have hcl : CClosed (s ++ t) Tx := by
      have := closed_detach (hst ▸ hS.closed) (hst ▸ h1)
      rwa [hB.ws] at this
    obtain ⟨hch, -, -, hne⟩ := (hst ▸ hS.heap : Reu.CHeapX K [] U m (s ++ g :: t) (g.a :: Tx)).detach
      (by rw [← hst]; exact h1) hni
    rw [hB.ws, List.nil_append] at hch
    have hsub : ∀ e ∈ s ++ t, e ∈ G := fun e he => by
      rw [hst]; exact (List.Sublist.append_left (List.sublist_cons_self g t) s).subset he
    have hK : Keep G Tx m₀ (s ++ t) m₀ := (Keep.refl G Tx m₀).sub (Tk := Tx)
      (fun a ha => ha) hsub hS.heap.nodup (fun e he => (hS.heap.obj e he).even) hcl
    refine rf_cond yb_move yb_drop rfl rfl (newB_block hal hgU hcap hc64 hs hS.view hS.inv hch hcl h0 hn hcn ?_) f
    intro r m' e U' D' m₁ hf hb h
    refine ⟨refs G (g.a :: Tx) g.a = 1, inferInstance, (hf _ (by decide)).trans hun, fun _ => ?_, fun hh => absurd h1 hh⟩
    have hglt := objAt_lt h.src.obj
    have hgs := h.heap.udisj.size g h.gU
    have hfr : E (sym "pg_free") #[wptr g.a] m' =
        .ok ({ m' with objects := m'.objects.modify g.i fun o => { o with live := false } }, #[wptr g.a]) := by
      unfold wptr PureVeir.Proof.ptrAt
      rw [hF.free (by omega) fun hal => h.heap.udisj.al hal g h.gU hni]
      exact pgFree_at h.src.obj (by omega) h.src.uniq
    refine rf_ret (ops_call (vs := [wptr g.a]) (by simp [(hf "x0" (by decide)).trans h0]) ?_)
    rw [show [wptr g.a].toArray = #[wptr g.a] from rfl, hfr]
    refine OkOrFail.ok ⟨_, rfl, OkOrFail.ok ⟨wptr e.a, by simp [regs_set_apply, hb], e.a, rfl, ?_⟩⟩
    obtain ⟨D₂, hv⟩ := (DFrame.kill_at g).view h.view (by simpa using h.gU)
    have hS₁ : StA K U' D₂ m₁ { m' with objects := m'.objects.modify g.i fun o => { o with live := false } }
        (e :: (s ++ t)) (e.a :: Tx) := ⟨hv, h.inv, h.heap.kill h.gU fun e' he' => by
          rcases List.mem_cons.mp he' with rfl | he'
          · exact Ne.symm h.ne
          · exact hne e' he', h.closed⟩
    have helt := h.byt.lt
    have href : refs (e :: (s ++ t)) (e.a :: Tx) e.a = 1 :=
      BytesVal.unique_le4 (by omega) (cByt_view h.view h.heap.udisj (h.heap.sub e List.mem_cons_self)
        (h.heap.obj e List.mem_cons_self) h.byt₀).1.count h.byt.count
    obtain ⟨h2, h3⟩ := hS₁.new_factsB List.mem_cons_self href h.byt₀ h.capa₀
    refine ⟨by omega, hk, U', D₂, m₁, e :: (s ++ t), cap, hS₁, (hK.trans h.keep fun a ha =>
      List.mem_append_left _ ha).mono fun _ he => List.mem_cons_of_mem _ he, h.byt₀, h2, h3, hkc, ?_⟩
    rw [h.tot, hst]
    simp only [total, List.length_cons, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  · -- the old byte array loses one reference
    refine rf_cond yb_move yb_drop rfl rfl (newB_block hal hgU hcap hc64 hs hS.view hS.inv hS.heap hS.closed h0 hn hcn ?_) f
    intro r m' e U' D' m₁ hf hb h
    refine ⟨refs G (g.a :: Tx) g.a = 1, inferInstance, (hf _ (by decide)).trans hun, fun hh => absurd hh h1, fun _ => ?_⟩
    have hS₁ : StA K U' D' m₁ m' (e :: G) (e.a :: g.a :: Tx) := ⟨h.view, h.inv, h.heap, h.closed⟩
    have hS' := hS₁.perm (List.Perm.swap g.a e.a Tx)
    have hglt := objAt_lt h.src.obj
    refine rf_ret (ops_call (vs := [wptr g.a]) (by simp [(hf "x0" (by decide)).trans h0]) ((hS'.dec hD (by omega)).mono ?_))
    rintro x ⟨hx, D₂, G', hsub, hS₂⟩
    refine ⟨_, hx, OkOrFail.ok ⟨wptr e.a, by simp [regs_set_apply, hb], e.a, rfl, ?_⟩⟩
    have helt := h.byt.lt
    have hev := h.byt.even
    have heG : e ∈ G' := by
      rcases hS₂.closed e.a (by simp) with h1 | h1
      · omega
      · obtain ⟨e', he', hea⟩ := List.mem_map.mp h1
        have := hS₂.heap.udisj.eq_of_a (hS₂.heap.sub e' he') (hS₁.heap.sub e List.mem_cons_self) hea
        exact this ▸ he'
    have href : refs G' (e.a :: Tx) e.a = 1 := by
      have h1 : refs (e :: G) (e.a :: g.a :: Tx) e.a = 1 :=
        BytesVal.unique_le4 (by omega) (cByt_view h.view h.heap.udisj (h.heap.sub e List.mem_cons_self)
          (h.heap.obj e List.mem_cons_self) h.byt₀).1.count h.byt.count
      have h2 := refs_sublist hsub (e.a :: Tx) e.a
      have h3 := refs_cons_self G' Tx e.a
      rw [refs_cons_self, refs_cons_ne (Ne.symm h.ne)] at h1
      rw [refs_cons_self (e :: G)] at h2
      omega
    obtain ⟨h2, h3⟩ := hS₂.new_factsB heG href h.byt₀ h.capa₀
    refine ⟨by omega, hk, U', D₂, m₁, G', cap, hS₂, hS'.keepDec hS₂ hsub
      ((h.keep.mono fun _ he => List.mem_cons_of_mem _ he).mono_T fun a ha => List.mem_append_left _ (List.mem_cons_of_mem _ ha))
      (fun a ha => List.mem_cons_of_mem _ ha), h.byt₀, h2, h3, hkc, ?_⟩
    have h4 := total_sublist hsub (e.a :: Tx)
    have h5 := h.tot
    simp only [total, List.length_cons] at h4 h5 ⊢
    omega

/-- **The emitted `pg_bytes_excl` meets its contract.** -/
theorem exclB_emitted [HasArr] (hT : RcLink.TOK T) {wo : Arena.W}
    (hal : ∀ a m, E (sym "pg_alloc") a m = pgAlloc a (Arena.padO wo m)) (hF : FreeOK E) (hD : DecOK E)
    (F : Nat) {call : CallOracle}
    (hc : ∀ a m, call (sym "pg_bytes_excl") a m = runFuncCFG T E F BytFn.exclFn a m) : ExclB call := by
  intro K U G Tx a k bs m m₀ D h ho halt hk
  rw [hc]
  have hS := h.depth (m.depth + 1)
  obtain ⟨g, hg, rfl, ho', hB⟩ := hS.bytAt ho (.inr (by simp))
  have hlt := hB.lt
  have hsz := hB.size
  obtain ⟨c, hcap, hcmax, hcw, -⟩ := ho'.capa
  obtain ⟨regs, hrun, hR⟩ := entry_run (E := E) hT (k := k)
    (regs := Regs.set (Regs.set (fun _ => none) "x1" (w64 k)) "x0" (wptr g.a)) (by omega)
    hB.ne0 hk (hB.obj.scalarAt (by omega) (by omega) hB.count) ho'.2.2.2.1 hcw (by simp [regs_set_apply])
    (by simp [regs_set_apply])
  show OkOrFail (runFrom T E ybs F xEntry (.condBr "ok" "room" [] "big" [])
    (Regs.set (Regs.set (fun _ => none) "x1" (w64 k)) "x0" (wptr g.a)) { m with depth := m.depth + 1 } >>= _) _
  refine OkOrFail.bind (Q := fun r => ∃ p, r.1 = wptr p ∧ ExclRB K G Tx m₀ k bs (total G (g.a :: Tx) + 1) p r.2) ?_ ?_
  · refine rf_cond yb_room yb_big rfl rfl (ops_done hrun ⟨k ≤ arrMax, inferInstance, hR.ok, fun hk1 => ?_, fun _ => ?_⟩) F
    · refine rf_cond yb_fit yb_grow rfl rfl (ops_done (execOps_nil _ _ _)
        ⟨k ≤ c, inferInstance, hR.fits, fun hk2 => ?_, fun hk2 => ?_⟩)
      · refine rf_cond yb_same yb_copy rfl rfl (ops_done (execOps_nil _ _ _)
          ⟨refs G (g.a :: Tx) g.a = 1, inferInstance, hR.un, fun h1 => ?_, fun _ => ?_⟩)
        · refine rf_ret (ops_done (execOps_nil _ _ _) ⟨_, hR.x0, g.a, rfl, halt, hk1, U, D, m₀, G, c, hS,
            Keep.refl G Tx m₀, ho, h1 ▸ hB.count, hcw, hk2, Nat.le_add_right _ _⟩)
        · exact rf_br yb_new (ops_done (execOps_nil _ _ _) ⟨[w64 c], regs.set "cn" (w64 c), by simp [hR.cc], rfl,
            newB_end hal hF hD hS hg hB ho' hcap hcmax hk1 hk2 (by simp [regs_set_apply, hR.x0])
              (by simp [regs_set_apply, hR.nn]) (by simp only [regs_set_apply, hR.un]; rfl) (by simp)⟩)
      · have hkm : k ≤ 2 ^ 31 := hk1
        refine rf_br yb_new (ops_done (regs' := (regs.set "two" (w64 2)).set "c2" (w64 (k * 2)))
          (m' := { m with depth := m.depth + 1 }) ?_ ⟨[w64 (k * 2)],
          ((regs.set "two" (w64 2)).set "c2" (w64 (k * 2))).set "cn" (w64 (k * 2)), by simp, rfl,
          newB_end (cap := k * 2) hal hF hD hS hg hB ho' (by omega) (by omega) hk1 (by omega)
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
    exact OkOrFail.ok ⟨p, rfl, hX.popFrame m.depth⟩

end PureVeir.Proof.RcMain.Free.Arr
