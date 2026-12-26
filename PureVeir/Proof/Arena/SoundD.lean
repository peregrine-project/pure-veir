module

public import PureVeir.Proof.Arena.SoundC
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Data.LLVM.Byte.Basic

/-!
# Soundness of the check: stores

`Sim.wr`: a write inside one live cell keeps `Sim` if the words, the header and the facts are again right.
`store_sound`: the rule of `stStore`.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

variable [NumB] {X : Ctx} {s s' : ASt} {T : MTy → TypeAttr} {cM : W → CallOracle} {cA : CallOracle}

/-- The context after the memories change. -/
def Ctx.wr (X : Ctx) (M' : W → MemoryState) (m' : MemoryState) (pd' : Option Cell) : Ctx :=
  { X with M := M', m := m', pd := pd' }

/-- A write of `k` bytes at the offset `o` of the cell `c`. -/
structure Wr (M M' : W → MemoryState) (m m' : MemoryState) (c : Cell) (o k : Nat) : Prop where
  sM : ∀ w, SameOutside (M w) (M' w) (c.base w + o) k
  sA : SameOutside m m' (c.y + o) k
  lM : ∀ w, (M' w).heapLimit = (M w).heapLimit
  dM : ∀ w, (M' w).depth = (M w).depth
  dA : m'.depth = m.depth

theorem Stored.wr {M M' : W → MemoryState} {m m' : MemoryState} {c : Cell} {o k : Nat} {v : W → RuntimeValue}
    {u : RuntimeValue} (h : Stored M M' m m' c o k v u) : Wr M M' m m' c o k := ⟨h.sM, h.sA, h.lM, h.dM, h.dA⟩

variable {M' : W → MemoryState} {m' : MemoryState} {pd' : Option Cell} {c : Cell} {o k : Nat}

theorem Wr.other (h : Sim X s) (hc : c ∈ X.L) (hk : o + k ≤ c.n) (hw : Wr X.M M' X.m m' c o k) {c' : Cell}
    (hc' : c' ∈ X.L) (hne : c' ≠ c) {i : Nat} (hi : i < c'.n) : SameB X.M M' X.m m' c' i := by
  have hA' := h.mr.acc hc'
  refine ⟨fun w => (hw.sM w).bytes _ ?_ ?_, hw.sA.bytes _ ?_ ?_⟩
  · have := (hA'.posb w).2; omega
  · have := base_disj h.mr.st.geo (h.mr.st.sub c' hc') (h.mr.st.sub c hc) hne w; omega
  · have := hA'.posy.2; omega
  · have := h.mr.ar.disj hc' hc hne; omega

theorem Wr.self (h : Sim X s) (hc : c ∈ X.L) (hw : Wr X.M M' X.m m' c o k)
    {i : Nat} (hi : i < c.n) (hd : i < o ∨ o + k ≤ i) : SameB X.M M' X.m m' c i := by
  have hA := h.mr.acc hc
  refine ⟨fun w => (hw.sM w).bytes _ ?_ (by omega), hw.sA.bytes _ ?_ (by omega)⟩
  · have := (hA.posb w).2; omega
  · have := hA.posy.2; omega

/-- The byte `i` of any live cell, outside the range. -/
theorem Wr.same (h : Sim X s) (hc : c ∈ X.L) (hk : o + k ≤ c.n) (hw : Wr X.M M' X.m m' c o k) {c' : Cell}
    (hc' : c' ∈ X.L) {i : Nat} (hi : i < c'.n) (hd : c' ≠ c ∨ i < o ∨ o + k ≤ i) :
    SameB X.M M' X.m m' c' i := by
  by_cases he : c' = c
  · subst he; exact hw.self h hc hi (hd.resolve_left fun h => h rfl)
  · exact hw.other h hc hk hc' he hi

theorem Wr.ptrG (hw : Wr X.M M' X.m m' c o k) (s : ByteArray) : m'.pointerToGlobal s = X.m.pointerToGlobal s :=
  pointerToGlobal_congr hw.sA.globals (fun s i _ => by rw [hw.sA.objects]) s

theorem Wr.sg (hw : Wr X.M M' X.m m' c o k) : SameG X.m m' :=
  ⟨hw.ptrG, fun p => globalAt?_congr' hw.sA.globals (fun s i _ => by rw [hw.sA.objects]) p⟩

theorem Wr.step (hw : Wr X.M M' X.m m' c o k) (pd' : Option Cell) : Step X (X.wr M' m' pd') :=
  ⟨rfl, rfl, rfl, fun _ h => h, hw.sg, hw.dA, rfl⟩

theorem Tag245.keep (h : Sim X s) (hc : c ∈ X.L) (hk : o + k ≤ c.n) (hw : Wr X.M M' X.m m' c o k) {c' : Cell}
    (hc' : c' ∈ X.L) (hf : c'.fr = none) (hd : c' ≠ c ∨ 8 ≤ o ∨ o + k ≤ 7) :
    Tag245 M' c' ↔ Tag245 X.M c' := by
  have h8 := (h.mr.small c' hc' hf).1
  have := hw.same h hc hk hc' (i := 7) (by omega) (hd.imp id fun h => by omega)
  constructor <;> intro h i <;> have := this.1 i <;> have := h i <;> simp_all

/-- `clo` is kept. -/
theorem Ctx.Clo.keep (h : Sim X s) (hc : c ∈ X.L) (hk : o + k ≤ c.n) (hw : Wr X.M M' X.m m' c o k) {r : String}
    (hd : c.fr ≠ none ∨ 24 ≤ o ∨ o + k ≤ 8) (hr : X.Clo r) : (X.wr M' m' pd').Clo r := by
  intro c' hc' hf hB
  refine ⟨(hr c' hc' hf hB).1, (hr c' hc' hf hB).2.same (fun i h1 h2 h3 => hw.same h hc hk hc' h2 ?_) hw.ptrG⟩
  rcases hd with hd | hd
  · left; rintro rfl; exact hd hf
  · right; omega

/-- `ctr` is kept. -/
theorem Ctx.Ctr.keep (h : Sim X s) (hc : c ∈ X.L) (hk : o + k ≤ c.n) (hw : Wr X.M M' X.m m' c o k) {r : String}
    (hd : c.fr ≠ none ∨ 8 ≤ o ∨ o + k ≤ 7) (hr : X.Ctr r) : (X.wr M' m' pd').Ctr r := by
  intro c' hc' hf hB
  refine ⟨(hr c' hc' hf hB).1, fun ht => (hr c' hc' hf hB).2 ((Tag245.keep h hc hk hw hc' hf ?_).1 ht)⟩
  exact hd.imp (fun hd => by rintro rfl; exact hd hf) id

/-- **A write inside a live cell.** -/
theorem Sim.wr (h : Sim X s) (hc : c ∈ X.L) (hk : o + k ≤ c.n) (hw : Wr X.M M' X.m m' c o k)
    (hwd : ∀ j, 8 * j + 8 ≤ c.n → o < 8 * j + 8 → 8 * j < o + k → CleanW M' m' c j ∨ PtrW M' m' X.H c j)
    (h0 : c.fr = none → o < 8 → 0 < k → CleanW M' m' c 0)
    (hh : c.fr = none → pd' ≠ some c → HdrOK (fun s => X.Comp s = true) M' m' c)
    (hpd : ∀ c', c' ≠ c → pd' ≠ some c' → X.pd ≠ some c')
    (he : (∀ e ∈ s'.env, e ∈ s.env) ∧ ((c.fr ≠ none ∨ 8 ≤ o ∨ o + k ≤ 7) ∨
      ∀ e ∈ s'.env, (∀ w r, e.2 ≠ .tag w r) ∧ ∀ r, e.2 ≠ .istag r))
    (hf : ∀ f ∈ s'.facts, if f.2 then (X.wr M' m' pd').Clo f.1 else (X.wr M' m' pd').Ctr f.1)
    (hp : PdC (X.wr M' m' pd') s'.pend) (ha : s'.armed = s.armed)
    (hnw : c.fr = none → c.num = true → ∀ j, 8 * j + 8 ≤ c.n → o < 8 * j + 8 → 8 * j < o + k → CleanW M' m' c j)
    (hq : s'.hp = s.hp := by rfl) : Sim (X.wr M' m' pd') s' := by
  have hta : (c.fr ≠ none ∨ 8 ≤ o ∨ o + k ≤ 7) → ∀ r, X.TagAt r → (X.wr M' m' pd').TagAt r := by
    intro hd r hr c' hc' hf hB
    refine (Tag245.keep h hc hk hw hc' hf ?_).2 (hr c' hc' hf hB)
    exact hd.imp (fun hd => by rintro rfl; exact hd hf) id
  refine ⟨h.mr.write hc hk hw.sM hw.lM hw.dM hw.sA hw.dA hwd h0 hh hpd fun h1 h2 j h3 h4 h5 => .inl (hnw h1 h2 j h3 h4 h5), hw.sg.gp h.gp, ?_, hf, hp, ?_,
    fun r hr => h.hp r (hq ▸ hr)⟩
  · intro e he'
    obtain ⟨v, u, h1, h2⟩ := h.env e (he.1 e he')
    refine ⟨v, u, h1, ?_⟩
    obtain ⟨r, a⟩ := e
    have ht : (∀ w r, a ≠ .tag w r) ∧ (∀ r, a ≠ .istag r) ∨ (c.fr ≠ none ∨ 8 ≤ o ∨ o + k ≤ 7) :=
      he.2.symm.imp (fun h => h _ he') id
    cases a with
    | fn =>
      refine ⟨h2.1, fun q hq => ?_⟩
      obtain ⟨g, h3, h4⟩ := h2.2 q hq
      exact ⟨g, h3, by rw [← h4]; exact hw.ptrG g⟩
    | tag w r =>
      refine ⟨h2.1, fun b hb h245 => ?_⟩
      exact hta (ht.resolve_left fun h => h.1 w r rfl) _ (h2.2 b hb h245)
    | istag r =>
      refine ⟨h2.1, fun hb => ?_⟩
      exact hta (ht.resolve_left fun h => h.2 r rfl) _ (h2.2 hb)
    | _ => exact h2
  · intro harm
    rw [ha] at harm
    obtain ⟨w, h1, h2⟩ := h.armed harm
    have hnb : ∀ w, (M' w).nextBase = (X.M w).nextBase := by
      intro w; rw [nextBase_eq, nextBase_eq, (hw.sM w).objects]
    exact ⟨w, by show (M' w).nextBase ≠ (M' none).nextBase; rw [hnb, hnb]; exact h1, h2⟩

/-- The pending cell is kept by a write behind the header. -/
theorem PdC.keep (h : Sim X s) (hc : c ∈ X.L) (hk : o + k ≤ c.n) (hw : Wr X.M M' X.m m' c o k)
    (ho : 8 ≤ o) {p : Option (String × PK)} (hp : PdC X p) : PdC (X.wr M' m' X.pd) p := by
  cases p with
  | none => exact hp
  | some p =>
    obtain ⟨r, k0⟩ := p
    obtain ⟨c', h1, h2, h3, h4, h5, h6⟩ := hp
    refine ⟨c', h1, h2, h3, h4, h5, ?_⟩
    cases k0 with
    | raw n => exact h6
    | inpl sz =>
      obtain ⟨h7, h8, h9, h10⟩ := h6
      have hs := (h.mr.small c' h1 h3).1
      refine ⟨h7, h8, fun i hi w => ?_, fun ht => h10 ((Tag245.keep h hc hk hw h1 h3 (.inr (.inl ho))).1 ht)⟩
      show (M' w).byte _ = _
      rw [(hw.same h hc hk h1 (i := 4 + i) (by omega) (.inr (by omega))).1 w]
      exact h9 i hi w

/-- The cell of `b` is the one that is being initialised, or there is none. -/
theorem Sim.pendAt (h : Sim X s) {b : String} (hp : s.pendAt b = true) (hc : c ∈ X.L) (hB : X.IsB b c) :
    X.pd = none ∨ X.pd = some c := by
  have h1 := h.pend
  unfold ASt.pendAt at hp
  cases hs : s.pend with
  | none => rw [hs] at h1; exact .inl h1
  | some p =>
    obtain ⟨b', k0⟩ := p
    rw [hs] at h1 hp
    obtain rfl : b' = b := by simpa using hp
    obtain ⟨c', h2, h3, -, h4, -⟩ := h1
    right
    rw [h3, Ctx.IsB.uniq h.mr (h.mr.st.sub _ h2) (h.mr.st.sub _ hc) h4 hB]

theorem Sim.pdOf (h : Sim X s) {b : String} {k0 : PK} (hp : s.pend = some (b, k0)) (hc : c ∈ X.L) (hB : X.IsB b c) :
    X.pd = some c ∧ PdC X (some (b, k0)) := by
  have h1 := h.pend
  rw [hp] at h1
  refine ⟨?_, h1⟩
  obtain ⟨c', h2, h3, -, h4, -⟩ := h1
  rw [h3, Ctx.IsB.uniq h.mr (h.mr.st.sub _ h2) (h.mr.st.sub _ hc) h4 hB]

/-! ## The outcome of a store -/

theorem store_ub {m : MemoryState} {p : Pointer} {v : RuntimeValue} (hv : Storable v) :
    (∃ e, m.llvmStore p v = .ub e) ∨ m.checkAccess p (UInt64.ofNat (storeBytes v)) = .ok () := by
  rcases check_cases m p (UInt64.ofNat (storeBytes v)) with h | h
  · exact .inr h
  left
  refine ⟨none, ?_⟩
  by_cases hn : p = .null
  · simp [MemoryState.llvmStore, hn]
  have key : ∀ (a b : ByteArray) (h' : b.size = a.size), a.size = storeBytes v → m.store p a b h' = .ub none := by
    intro a b h' hs
    unfold MemoryState.store
    rw [show a.size.toUInt64 = UInt64.ofNat (storeBytes v) from by rw [hs], h]; rfl
  cases v with
  | int w x =>
    have hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := hv
    cases x with
    | val x =>
      rw [MemoryState.llvmStore_int_val hn hw]
      apply key
      rw [bitsBytes_size]
      rcases hw with rfl | rfl | rfl | rfl <;> rfl
    | poison =>
      simp only [MemoryState.llvmStore, hn, ite_false, MemoryState.storeInt, MemoryState.empoison]
      apply key
      simp [storeBytes]
  | addr q =>
    simp only [MemoryState.llvmStore, hn, ite_false, MemoryState.storeByte64]
    apply key
    rw [uint64_toByteArrayLE_size]; rfl
  | _ => exact hv.elim

/-- The outcome of a store through a checked address. -/
theorem store_cases (h : Sim X s) {q p b : String} {t : MTy} {lo hi : Nat} {al : Bool}
    (hb : s.base p = some (b, lo, hi, al)) (hlt : hi < 2 ^ 64)
    {kb : AV} (hk : s.get b = some kb) (hkb : kb = .hv ∨ kb = .sp) {v : W → RuntimeValue} {u : RuntimeValue}
    (hv : X.RV q v u) {k : Nat} (hS : ∀ i, Storable (v i) ∧ storeBytes (v i) = k)
    (hSu : Storable u ∧ storeBytes u = k) (hk0 : 0 < k) (hk1 : k < 2 ^ 64)
    (key : ∀ o c M' m', lo ≤ o → o ≤ hi → (al = true → o % 8 = 0) → c ∈ X.L → o + k ≤ c.n → X.IsB b c →
      X.ρ b = some (.addr (.val (ptrAt c.y))) → (kb = .hv → c.fr = none) → (kb = .sp → c.fr ≠ none) →
      Stored X.M M' X.m m' c o k v u → ∃ pd', Sim (X.wr M' m' pd') s') :
    OpS X s' (fun i => execOp T (cM i) (.store q t p) (X.R i, X.M i))
      (execOp T cA (.store q t p) (X.ρ, X.m)) := by
  obtain ⟨v1, u1, h1, h2⟩ := h.base hb hk hkb
  rcases h2 with ⟨x, y, h3, h4, -⟩ | ⟨o, c, h3, h4, h5, h6, h7, h7', h8, h8', h9, h10⟩
  · cases x with
    | poison => exact .ub ⟨none, none, by simp only [execOp, hv.1, h1.1, h3]⟩
    | val q' =>
      refine Classical.byContradiction fun hno => h.noHit (q := q') hk0 hk1 fun i => ?_
      rcases store_ub (m := X.M i) (p := q') (hS i).1 with ⟨e, h5⟩ | h5
      · exact absurd (OpS.ub ⟨i, e, by simp only [execOp, hv.1, h1.1, h3, h5]; rfl⟩) hno
      · rwa [(hS i).2] at h5
  · by_cases hall : ∀ i, (X.M i).checkAccess (ptrAt (c.base i + o)) (UInt64.ofNat k) = .ok ()
    · obtain ⟨hc, hn⟩ := h.hit h6 (o := o) (by omega) hk0 hk1 hall
      obtain ⟨M', m', h11, h12, h13⟩ := store_all (h.mr.acc hc) hn hk1 hS hSu
      have h13 := h13 hk0
      obtain ⟨pd', h14⟩ := key o c M' m' h3 h4 h5 hc hn h7 h7' h8 h8' h13
      refine .inr (.inr (.inr ⟨fun i => (X.R i, M' i), (X.ρ, m'), fun i => ?_, ?_, _, h13.wr.step pd', h14,
        fun _ => rfl, rfl⟩))
      · simp only [execOp, hv.1, h1.1, h9, h11]; rfl
      · simp only [execOp, hv.2, h1.2, h10, h12]; rfl
    · obtain ⟨i, hi⟩ := Classical.not_forall.1 hall
      rcases store_ub (m := X.M i) (p := ptrAt (c.base i + o)) (hS i).1 with ⟨e, h11⟩ | h11
      · exact .ub ⟨i, e, by simp only [execOp, hv.1, h1.1, h9, h11]; rfl⟩
      · rw [(hS i).2] at h11; exact absurd h11 hi

/-! ## Words and headers after a store -/

/-- The word that an address gives. -/
theorem Stored.hv (h : Sim X s) {j : Nat} {v : W → RuntimeValue} {u : RuntimeValue}
    (hs : Stored X.M M' X.m m' c (8 * j) 8 v u) (hv : HV X.H v u) :
    CleanW M' m' c j ∨ PtrW M' m' X.H c j := by
  rcases hv with hv | ⟨t, ht, hf, h1, h2⟩
  · exact .inl fun i hi => hs.clean hv.clean hi
  · right
    refine ⟨t, ht, hf, fun w i hi => ?_, fun i hi => ?_⟩
    · rw [hs.bM i hi w, h1 w]
      have := Cell.base_lt h.mr.st.geo ht w
      simp only [sb, ptrAt_address (show t.base w < 2 ^ 64 by omega)]
    · rw [hs.bA i hi, h2]
      simp only [sb]
      congr 1
      rw [← byte_mod t.y hi]
      simp only [ptrAt, UInt64.toNat_ofNat']

/-- A word in which some bytes are replaced. -/
theorem Stored.word (h : Sim X s) (hc : c ∈ X.L) {v : W → RuntimeValue} {u : RuntimeValue}
    (hs : Stored X.M M' X.m m' c o k v u) (hv : VClean v u) {j : Nat} (hj : 8 * j + 8 ≤ c.n)
    (ho : CleanW X.M X.m c j) : CleanW M' m' c j := by
  intro i hi
  by_cases hr : o ≤ 8 * j + i ∧ 8 * j + i < o + k
  · have := hs.clean hv (i := 8 * j + i - o) (by omega)
    rwa [show o + (8 * j + i - o) = 8 * j + i by omega] at this
  · exact (ho i hi).same (hs.wr.self h hc (by omega) (by omega))

/-- The size field is kept by a write that does not touch it. -/
theorem sizeIs_keep (h : Sim X s) (hc : c ∈ X.L) (h8 : 8 ≤ c.n) (hw : Wr X.M M' X.m m' c o k)
    (hd : 6 ≤ o ∨ o + k ≤ 4) {z : Nat} (hs : SizeIs X.M c z) : SizeIs M' c z := fun i hi w => by
  rw [(hw.self h hc (i := 4 + i) (by omega) (by omega)).1 w]; exact hs i hi w

/-- The bytes of a header word. -/
theorem Stored.head {b : BitVec 64} {v : W → RuntimeValue} {u : RuntimeValue}
    (hs : Stored X.M M' X.m m' c 0 8 v u) (hv : ∀ i, v i = .int 64 (.val b)) :
    SizeIs M' c (hSize b.toNat) ∧ ∀ i, (M' i).byte (UInt64.ofNat (c.base i + 7)) =
      ⟨UInt8.ofNat (hTag b.toNat), 0⟩ := by
  have hb := b.isLt
  constructor
  · intro i hi w
    have := hs.bM (4 + i) (by omega) w
    rw [Nat.zero_add, hv w] at this
    rw [this]
    simp only [sb, hSize]
    congr 1
    apply UInt8.toNat_inj.1
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> omega
  · intro w
    have := hs.bM 7 (by omega) w
    rw [Nat.zero_add, hv w] at this
    rw [this]
    simp only [sb, hTag]
    congr 1
    apply UInt8.toNat_inj.1
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
    omega

theorem hTag_lt (h : Nat) : hTag h < 256 := Nat.mod_lt _ (by decide)

theorem tag245_iff {M : W → MemoryState} {t : Nat} (ht : t < 256)
    (h : ∀ i, (M i).byte (UInt64.ofNat (c.base i + 7)) = ⟨UInt8.ofNat t, 0⟩) : Tag245 M c ↔ t = 245 := by
  constructor
  · intro h1
    have h2 := (h none).symm.trans (h1 none)
    have h3 := congrArg (fun b => b.value.toNat) h2
    simp only [UInt8.toNat_ofNat'] at h3
    have : (245 : UInt8).toNat = 245 := rfl
    omega
  · rintro rfl i; exact h i

/-- **A header is stored.** -/
theorem head_sim (h : Sim X s) {b : String} (hc : c ∈ X.L) (hf : c.fr = none) (hB : X.IsB b c)
    {hh : BitVec 64} {v : W → RuntimeValue} {u : RuntimeValue} (hst : Stored X.M M' X.m m' c 0 8 v u)
    (hv : ∀ i, v i = .int 64 (.val hh)) (hu : u = .int 64 (.val hh))
    (hclo : hTag hh.toNat = 245 → X.Clo b) (hnm : X.ap = true → c.num = false) {p' : Option (String × PK)}
    (hpd : X.pd = none ∨ X.pd = some c)
    (hd : pd' = some c ∨ pd' = none ∧ 0 < hSize hh.toNat ∧ hSize hh.toNat ≤ c.n)
    (hp : SizeIs M' c (hSize hh.toNat) → (hTag hh.toNat ≠ 245 → ¬ Tag245 M' c) → PdC (X.wr M' m' pd') p') :
    Sim (X.wr M' m' pd') (headSt s b (hTag hh.toNat) p') := by
  obtain ⟨h1, h2⟩ := hst.head hv
  have h3 := tag245_iff (hTag_lt _) h2
  have hsm := h.mr.small c hc hf
  have hcl : VClean v u := ⟨_, hv, .inl hu.symm⟩
  have hw0 : CleanW M' m' c 0 := fun i hi => hst.clean hcl hi
  have hC : hTag hh.toNat = 245 → (X.wr M' m' pd').Clo b := fun ht =>
    (hclo ht).keep h hc (by omega) hst.wr (.inr (.inr (by omega)))
  refine h.wr hc (by omega) hst.wr ?_ (fun _ _ _ => hw0) ?_ ?_ ⟨?_, .inr ?_⟩ ?_ (hp h1 fun h4 h5 => h4 (h3.1 h5)) rfl
    fun _ _ j _ _ hj => by obtain rfl : j = 0 := by omega
                           exact hw0
  · intro j _ _ hj
    obtain rfl : j = 0 := by omega
    exact .inl hw0
  · intro _ hne
    obtain ⟨-, h4, h5⟩ := hd.resolve_left hne
    exact ⟨fun _ => ⟨_, h4, h5, Nat.mod_lt _ (by decide), h1⟩, fun ht => (hC (h3.1 ht) c hc hf hB).2⟩
  · intro c' hne _ he
    rcases hpd with hpd | hpd
    · rw [hpd] at he; cases he
    · rw [hpd] at he; exact hne (Option.some.inj he).symm
  · intro e he; exact (List.mem_filter.1 he).1
  · intro e he
    have := (List.mem_filter.1 he).2
    constructor
    · intro w r h4; rw [h4] at this; cases this
    · intro r h4; rw [h4] at this; cases this
  · intro f hf'
    obtain rfl := List.mem_singleton.1 hf'
    show if (hTag hh.toNat == 245) = true then _ else _
    split
    · rename_i h4; exact hC (beq_iff_eq.1 h4)
    · rename_i h4
      intro c' hc' _ hB'
      obtain rfl := Ctx.IsB.uniq h.mr (h.mr.st.sub _ hc') (h.mr.st.sub _ hc) hB' hB
      exact ⟨hnm, fun ht => h4 (beq_iff_eq.2 (h3.1 ht))⟩

theorem hv_storable {H : List Cell} {v : W → RuntimeValue} {u : RuntimeValue} (h : HV H v u) :
    (∀ i, Storable (v i) ∧ storeBytes (v i) = 8) ∧ Storable u ∧ storeBytes u = 8 := by
  obtain ⟨p, q, h1, rfl⟩ := h.ad
  exact ⟨fun i => by rw [h1]; exact ⟨trivial, rfl⟩, trivial, rfl⟩

theorem ci_storable {w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) {v : W → RuntimeValue} {u : RuntimeValue}
    (h : CI w v u) : (∀ i, Storable (v i) ∧ storeBytes (v i) = w / 8) ∧ Storable u ∧ storeBytes u = w / 8 := by
  obtain ⟨p, q, h1, rfl, -⟩ := h
  have hb : ∀ x : LLVM.Int w, storeBytes (.int w x) = w / 8 := fun x => by
    rcases hw with rfl | rfl | rfl | rfl <;> rfl
  exact ⟨fun i => by rw [h1]; exact ⟨hw, hb _⟩, hw, hb _⟩

/-- **A store behind the header of a cell with the words of a closure.** -/
theorem clo_sim (h : Sim X s) {b : String} (hc : c ∈ X.L) (hf : c.fr = none) (hB : X.IsB b c) (hk : o + k ≤ c.n)
    (hp : s.pendAt b = true) (ho : 8 ≤ o) (hw : Wr X.M M' X.m m' c o k)
    (hwd : ∀ j, 8 * j + 8 ≤ c.n → o < 8 * j + 8 → 8 * j < o + k → CleanW M' m' c j ∨ PtrW M' m' X.H c j)
    (hcl : (X.ap = true → c.num = false) ∧ CloW (fun s => X.Comp s = true) M' m' c)
    (hnw : c.fr = none → c.num = true → ∀ j, 8 * j + 8 ≤ c.n → o < 8 * j + 8 → 8 * j < o + k → CleanW M' m' c j) :
    Sim (X.wr M' m' X.pd) { s with facts := [(b, true)] } := by
  have h8 := (h.mr.small c hc hf).1
  refine h.wr hc hk hw hwd (fun _ h1 _ => absurd h1 (by omega)) ?_ (fun c' _ h => h)
    ⟨fun e he => he, .inl (.inr (.inl ho))⟩ ?_ (h.pend.keep h hc hk hw ho) rfl hnw
  · intro _ hne
    refine ⟨fun hN => ?_, fun _ => hcl.2⟩
    obtain ⟨z, h1, h2, h3, h4⟩ := (h.mr.hd c hc hf hne).size hN
    exact ⟨z, h1, h2, h3, sizeIs_keep h hc h8 hw (by omega) h4⟩
  · intro f hf'
    obtain rfl := List.mem_singleton.1 hf'
    intro c' hc' _ hB'
    obtain rfl := Ctx.IsB.uniq h.mr (h.mr.st.sub _ hc') (h.mr.st.sub _ hc) hB' hB
    exact hcl

/-- **A store of an address.** -/
theorem storeP_sound (h : Sim X s) {q p b : String} {t : MTy} {lo hi : Nat} {al : Bool}
    (hb : s.base p = some (b, lo, hi, al)) {kb x : AV} (hk : s.get b = some kb) (hx : s.get q = some x)
    (hxa : x.isAd = true) (hal : al = true) (hlt : hi < 2 ^ 64) (hN : NOpt (X.ap || kb == .sp))
    (hs : (if kb = .sp then (if s.pend = none then some s else none)
      else if kb = .hv then
        if lo < 8 || !s.pendAt b then none
        else if s.facts.contains (b, false) then
          some { s with facts := [(b, false)]
                        pend := match s.pend with
                          | some (_, .inpl sz) => if lo = hi && sz ≤ lo + 8 then none else s.pend
                          | _ => s.pend }
        else if s.facts.contains (b, true) && (24 ≤ lo || (lo = 8 && hi = 8 && x = .fn)) then
          some { s with facts := [(b, true)] }
        else none
      else none) = some s') :
    OpS X s' (fun i => execOp T (cM i) (.store q t p) (X.R i, X.M i))
      (execOp T cA (.store q t p) (X.ρ, X.m)) := by
  obtain ⟨v, u, h1, h2⟩ := h.get hx
  have hH := h2.isAd hxa
  obtain ⟨hS, hSu⟩ := hv_storable hH
  have wd : ∀ {c : Cell} {o : Nat} {M' m'}, o % 8 = 0 → Stored X.M M' X.m m' c o 8 v u →
      ∀ j, 8 * j + 8 ≤ c.n → o < 8 * j + 8 → 8 * j < o + 8 → CleanW M' m' c j ∨ PtrW M' m' X.H c j := by
    intro c o M' m' ho hst j _ h3 h4
    obtain rfl : o = 8 * j := by omega
    exact Stored.hv h hst hH
  split at hs
  · rename_i hkb
    split at hs
    case isFalse => cases hs
    rename_i hp
    cases hs
    have hpd : X.pd = none := by have := h.pend; rw [hp] at this; exact this
    refine store_cases h hb hlt hk (.inr hkb) h1 hS hSu (by decide) (by decide)
      fun o c M' m' _ _ ho hc hn hB _ _ hf hst => ⟨none, ?_⟩
    have hf := hf hkb
    refine h.wr hc hn hst.wr (wd (ho hal) hst) (fun h => absurd h hf) (fun h => absurd h hf)
      (fun c' _ _ h => by rw [hpd] at h; cases h) ⟨fun e he => he, .inl (.inl hf)⟩ ?_ ?_ rfl (fun h => absurd h hf)
    · intro f hf'
      have := h.facts f hf'
      split <;> rename_i hf2 <;> simp only [hf2, ite_true, ite_false, Bool.false_eq_true] at this
      · exact this.keep h hc hn hst.wr (.inl hf)
      · exact this.keep h hc hn hst.wr (.inl hf)
    · rw [hp]; rfl
  · split at hs
    case isFalse => cases hs
    rename_i hkb
    split at hs
    · cases hs
    rename_i hlo
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, Bool.not_eq_false, Nat.not_lt] at hlo
    obtain ⟨hlo, hpa⟩ := hlo
    -- the cell is no number cell
    have hnum : ∀ {c : Cell}, c ∈ X.L → (X.ap = true → c.num = false) → c.num = false := fun hc h1 => by
      rcases hN with hN | hN
      · exact h.mr.st.geo.old hN _ (h.mr.st.sub _ hc)
      · rw [hkb] at hN; exact h1 (by simpa using hN)
    split at hs
    · rename_i hfa
      cases hs
      have hct : X.Ctr b := h.facts _ (List.contains_iff_mem.1 hfa)
      refine store_cases h hb hlt hk (.inl hkb) h1 hS hSu (by decide) (by decide)
        fun o c M' m' ho1 ho2 ho hc hn hB hB' hf _ hst => ?_
      have hf := hf hkb
      have h8 := (h.mr.small c hc hf).1
      have ho8 : 8 ≤ o := by omega
      have hpd := h.pendAt hpa hc hB
      have hnm := hnum hc (hct c hc hf hB).1
      have hnt : ¬ Tag245 M' c := fun ht =>
        (hct c hc hf hB).2 ((Tag245.keep h hc hn hst.wr hc hf (.inr (.inl ho8))).1 ht)
      have hfacts : ∀ pd', ∀ f ∈ [(b, false)], if f.2 = true then (X.wr M' m' pd').Clo f.1
          else (X.wr M' m' pd').Ctr f.1 := by
        intro pd' f hf'
        obtain rfl := List.mem_singleton.1 hf'
        exact hct.keep h hc hn hst.wr (.inr (.inl ho8))
      by_cases hdone : ∃ b' sz, s.pend = some (b', .inpl sz) ∧ lo = hi ∧ sz ≤ lo + 8
      · obtain ⟨b', sz, hp, rfl, hsz⟩ := hdone
        obtain rfl : b' = b := by
          unfold ASt.pendAt at hpa; rw [hp] at hpa; simpa using hpa
        obtain ⟨-, h3⟩ := h.pdOf hp hc hB
        obtain ⟨c', h4, h5, h6, h7, -, h9, h10, h11, -⟩ := h3
        obtain rfl := Ctx.IsB.uniq h.mr (h.mr.st.sub _ h4) (h.mr.st.sub _ hc) h7 hB
        refine ⟨none, h.wr hc hn hst.wr (wd (ho hal) hst) (fun _ h => absurd h (by omega)) (fun _ _ => ?_)
          (fun c' hne _ he => ?_) ⟨fun e he => he, .inl (.inr (.inl ho8))⟩ (hfacts none) ?_ rfl
          fun _ h => by rw [hnm] at h; cases h⟩
        · exact ⟨fun _ => ⟨sz, h9, by omega, h10, sizeIs_keep h hc h8 hst.wr (by omega) h11⟩, fun ht => absurd ht hnt⟩
        · rcases hpd with hpd | hpd
          · rw [hpd] at he; cases he
          · rw [hpd] at he; exact hne (Option.some.inj he).symm
        · simp only [hp, decide_true, Bool.true_and, decide_eq_true_eq, hsz, if_true]; rfl
      · suffices hsame : ∀ p, p = s.pend → ∃ pd', Sim (X.wr M' m' pd')
            { s with facts := [(b, false)], pend := p } by
          apply hsame
          split
          · rename_i b' sz hp
            rw [if_neg]
            intro h3
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
            exact hdone ⟨b', sz, hp, h3⟩
          · rfl
        rintro _ rfl
        refine ⟨X.pd, h.wr hc hn hst.wr (wd (ho hal) hst) (fun _ h => absurd h (by omega)) (fun _ hne => ?_)
          (fun c' _ h => h) ⟨fun e he => he, .inl (.inr (.inl ho8))⟩ (hfacts _)
          (h.pend.keep h hc hn hst.wr ho8) rfl fun _ h => by rw [hnm] at h; cases h⟩
        refine ⟨fun hN => ?_, fun ht => absurd ht hnt⟩
        obtain ⟨z, h3, h4, h5, h6⟩ := (h.mr.hd c hc hf hne).size hN
        exact ⟨z, h3, h4, h5, sizeIs_keep h hc h8 hst.wr (by omega) h6⟩
    · split at hs
      case isFalse => cases hs
      rename_i hfa
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hfa
      obtain ⟨hfa, hor⟩ := hfa
      cases hs
      have hct : X.Clo b := h.facts _ (List.contains_iff_mem.1 hfa)
      refine store_cases h hb hlt hk (.inl hkb) h1 hS hSu (by decide) (by decide)
        fun o c M' m' ho1 ho2 ho hc hn hB hB' hf _ hst => ⟨X.pd, ?_⟩
      have hf := hf hkb
      have ho8 : 8 ≤ o := by omega
      refine clo_sim h hc hf hB hn hpa ho8 hst.wr (wd (ho hal) hst) ⟨(hct c hc hf hB).1, ?_⟩
        fun _ h => by rw [hnum hc (hct c hc hf hB).1] at h; cases h
      have hC := (hct c hc hf hB).2
      rcases hor with h24 | ⟨⟨rfl, rfl⟩, rfl⟩
      · exact hC.same (fun i _ h3 _ => hst.wr.self h hc h3 (by omega)) hst.wr.ptrG
      · obtain rfl : o = 8 := by omega
        obtain ⟨⟨a1, a2, e1, e2, h3⟩, h4⟩ := h2
        refine ⟨fun _ i hi => hst.clean (CA.clean ⟨a1, a2, e1, e2, h3⟩) hi, fun h24 => ?_, fun _ _ => ?_⟩
        · exact (hC.w2 h24).same fun i hi => hst.wr.self h hc (by omega) (by omega)
        · cases a1 with
          | poison =>
            refine .inl ⟨0, by decide, fun w => ?_⟩
            rw [hst.bM 0 (by decide) w, e1 w]
            simp only [sb]; decide
          | val a1 =>
            obtain ⟨g, h5, h6⟩ := h4 a1 e1
            exact .inr ⟨g, a1, h5, by rw [hst.wr.ptrG, h6], fun i hi w => by rw [hst.bM i hi w, e1 w]; rfl⟩

theorem or_div_mod (a b k j : Nat) : (a ||| b) / 2 ^ k % 2 ^ j = (a / 2 ^ k % 2 ^ j) ||| (b / 2 ^ k % 2 ^ j) := by
  rw [Nat.or_div_two_pow, Nat.or_mod_two_pow]

/-- The header word `h ||| (n << 32)`. -/
theorem hdr_or {h : Nat} (hh : h < 2 ^ 64) (h0 : hSize h = 0) {b : BitVec 64} (hb : b.toNat < 65536) :
    ∃ x : BitVec 64, LLVM.Int.or (.val (BitVec.ofNat 64 h)) (LLVM.Int.shl (.val b) (.val 32)) = .val x ∧
      hSize x.toNat = b.toNat ∧ hTag x.toNat = hTag h := by
  have hs : LLVM.Int.shl (.val b) (.val 32) = .val (b <<< 32) := by
    unfold LLVM.Int.shl; rfl
  refine ⟨BitVec.ofNat 64 h ||| (b <<< 32), by rw [hs]; rfl, ?_⟩
  have e : (BitVec.ofNat 64 h ||| (b <<< 32)).toNat = h ||| (b.toNat * 2 ^ 32) := by
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
  rw [e]
  unfold hSize hTag at *
  rw [or_div_mod, or_div_mod, h0]
  constructor
  · rw [Nat.zero_or]; omega
  · rw [show b.toNat * 2 ^ 32 / 2 ^ 56 % 2 ^ 8 = 0 by omega, Nat.or_zero]

/-- **Stores are sound.** -/
theorem store_sound (h : Sim X s) {q p : String} {t : MTy} {sig : Sig}
    (hs : stOp sig X.Comp s (.store q t p) = some s') (hN : NOpt (opN X.ap s (.store q t p))) :
    OpS X s' (fun i => execOp T (cM i) (.store q t p) (X.R i, X.M i))
      (execOp T cA (.store q t p) (X.ρ, X.m)) := by
  simp only [stOp, stStore, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨⟨b, lo, hi, al⟩, hb, kb, hk, x, hx, hs⟩ := hs
  simp only at hs
  split at hs
  · rename_i hxa
    split at hs
    · cases hs
    rename_i hal
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, Bool.not_eq_false,
      Classical.not_not] at hal
    refine storeP_sound h hb hk hx hxa hal.1 hal.2 (hN.imp id fun h => ?_) hs
    cases hap : X.ap with
    | true => rfl
    | false => simpa [opN, storeN, hap, ASt.regAd, hx, hxa, hb, hk] using h
  split at hs
  case isFalse => cases hs
  rename_i hkl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hkl
  obtain ⟨hkb, rfl⟩ := hkl
  obtain ⟨v, u, h1, h2⟩ := h.get hx
  split at hs
  · -- a constant header
    rename_i h0 h0' al' _
    split at hs
    case isFalse => cases hs
    rename_i he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨x1, y1, e1, e2, h3⟩ := h2
    rcases h3 with ⟨-, h3⟩ | ⟨rfl, hh, rfl, h4, h5, -⟩
    · exact absurd h3 (Nat.lt_irrefl _)
    obtain rfl : h0 = hh.toNat := by omega
    have hci : CI 64 v u := ⟨_, _, e1, e2, .inr rfl⟩
    obtain ⟨hS, hSu⟩ := ci_storable (.inr (.inr (.inr rfl))) hci
    split at hs
    · -- a new cell
      rename_i b' n hp
      split at hs
      case h_2 => cases hs
      rename_i l lh la hn
      split at hs
      case isFalse => cases hs
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
      obtain ⟨⟨rfl, hle⟩, hcl⟩ := hcond
      cases hs
      refine store_cases h hb (by decide) hk (.inl hkb) h1 hS hSu (by decide) (by decide)
        fun o c M' m' _ ho1 _ hc hnn hB hB' hf _ hst => ?_
      obtain rfl : o = 0 := by omega
      have hf := hf hkb
      obtain ⟨hpd, hP⟩ := h.pdOf hp hc hB
      obtain ⟨c', h6, h7, -, h8, -, bn, h9, h10, hnm⟩ := hP
      obtain rfl := Ctx.IsB.uniq h.mr (h.mr.st.sub _ h6) (h.mr.st.sub _ hc) h8 hB
      have hln : l ≤ c'.n := by
        obtain ⟨v1, u1, h11, h12⟩ := h.get hn
        obtain ⟨rfl, rfl⟩ := h9.uniq h11
        rcases num_val h12 (fun _ => rfl) rfl with ⟨h13, -⟩ | ⟨-, b2, h13, h14, -⟩
        · cases h13
        · cases h13; omega
      have hclo : hTag hh.toNat = 245 → X.Clo b' := fun ht =>
        h.facts _ (List.contains_iff_mem.1 (hcl.resolve_left fun h => h ht))
      by_cases hz : hSize hh.toNat = 0
      · rw [if_pos hz]
        refine ⟨some c', head_sim h hc hf hB hst e1 e2 hclo (fun _ => hnm) (.inr hpd) (.inl rfl) fun _ _ => ?_⟩
        rw [hp]
        exact ⟨c', hc, rfl, hf, hB, hB', bn, h9, h10, hnm⟩
      · rw [if_neg hz]
        exact ⟨none, head_sim h hc hf hB hst e1 e2 hclo (fun _ => hnm) (.inr hpd)
          (.inr ⟨rfl, Nat.pos_of_ne_zero hz, by omega⟩) fun _ _ => rfl⟩
    · -- a header in place
      rename_i hp
      split at hs
      case isFalse => cases hs
      rename_i hcond
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
      obtain ⟨hz, htn⟩ := hcond
      cases hs
      have hpd : X.pd = none := by have := h.pend; rw [hp] at this; exact this
      refine store_cases h hb (by decide) hk (.inl hkb) h1 hS hSu (by decide) (by decide)
        fun o c M' m' _ ho1 _ hc hnn hB hB' hf _ hst => ?_
      obtain rfl : o = 0 := by omega
      have hf := hf hkb
      have hnm : X.ap = true → c.num = false := fun hap => by
        rcases hN with hN | hN
        · exact h.mr.st.geo.old hN _ (h.mr.st.sub _ hc)
        · simp [opN, storeN, hap, hx, hp] at hN
      by_cases h8 : hSize hh.toNat ≤ 8
      · rw [if_pos h8]
        exact ⟨none, head_sim h hc hf hB hst e1 e2 (fun h => absurd h htn) hnm (.inl hpd)
          (.inr ⟨rfl, hz, by omega⟩) fun _ _ => rfl⟩
      · rw [if_neg h8]
        exact ⟨some c, head_sim h hc hf hB hst e1 e2 (fun h => absurd h htn) hnm (.inl hpd) (.inl rfl)
          fun h6 h7 => ⟨c, hc, rfl, hf, hB, hB', hz, Nat.mod_lt _ (by decide), h6, h7 htn⟩⟩
    · cases hs
  · -- a header with the size in a register
    rename_i h0 n _
    split at hs
    case h_2 => cases hs
    rename_i b' n' hp
    split at hs
    case isFalse => cases hs
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hz⟩, hlt⟩, hcl⟩ := hcond
    cases hs
    obtain ⟨hci, x1, y1, h3, e1, e2⟩ := h2
    obtain ⟨hS, hSu⟩ := ci_storable (.inr (.inr (.inr rfl))) hci
    refine store_cases h hb (by decide) hk (.inl hkb) h1 hS hSu (by decide) (by decide)
      fun o c M' m' _ ho1 _ hc hnn hB hB' hf _ hst => ?_
    obtain rfl : o = 0 := by omega
    have hf := hf hkb
    have hsm := h.mr.small c hc hf
    obtain ⟨hpd, hP⟩ := h.pdOf hp hc hB
    obtain ⟨c', h6, h7, -, h8, -, bn, h9, h10, hnm⟩ := hP
    obtain rfl := Ctx.IsB.uniq h.mr (h.mr.st.sub _ h6) (h.mr.st.sub _ hc) h8 hB
    have hsm2 := hsm.2 hnm
    obtain ⟨h11, h12⟩ := h3.uniq h9
    have h11 := congrFun h11 none
    simp only [RuntimeValue.int.injEq, heq_eq_eq, true_and] at h11 h12
    subst h11 h12
    obtain ⟨hh, h13, h14, h15⟩ := hdr_or hlt hz (b := bn) (by omega)
    rw [h13] at e1 e2
    rw [← h15]
    refine ⟨none, head_sim h hc hf hB hst e1 e2 (fun ht => ?_) (fun _ => hnm) (.inr hpd)
      (.inr ⟨rfl, by omega, by omega⟩) fun _ _ => rfl⟩
    exact h.facts _ (List.contains_iff_mem.1 (hcl.resolve_left fun h => h (h15 ▸ ht)))
  · -- a field of the header, or an arity
    rename_i w _
    have hci : CI w v u := h2
    split at hs
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hor, hp⟩ := hcond
      cases hs
      have hpd : X.pd = none := by have := h.pend; rw [hp] at this; exact this
      have hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := by omega
      obtain ⟨hS, hSu⟩ := ci_storable hw hci
      refine store_cases h hb (by omega) hk (.inl hkb) h1 hS hSu (by omega) (by omega)
        fun o c M' m' ho0 ho1 _ hc hnn hB hB' hf _ hst => ⟨none, ?_⟩
      have hf := hf hkb
      have hr : o + w / 8 ≤ 7 ∧ (6 ≤ o ∨ o + w / 8 ≤ 4) := by omega
      have hsm := h.mr.small c hc hf
      have hw0 : CleanW M' m' c 0 := hst.word h hc hci.clean (by omega) (h.mr.w0 c hc hf)
      refine h.wr hc hnn hst.wr (fun j _ _ hj => ?_) (fun _ _ _ => hw0) (fun _ _ => ?_)
        (fun c' _ _ h => by rw [hpd] at h; cases h) ⟨fun e he => he, .inl (.inr (.inr hr.1))⟩ ?_ ?_ rfl
        fun _ _ j _ _ hj => by obtain rfl : j = 0 := by omega
                               exact hw0
      · obtain rfl : j = 0 := by omega
        exact .inl hw0
      · have hH := h.mr.hd c hc hf (by rw [hpd]; intro h; cases h)
        refine ⟨fun hN => ?_, fun ht => ?_⟩
        · obtain ⟨z, h3, h4, h5, h6⟩ := hH.size hN
          exact ⟨z, h3, h4, h5, sizeIs_keep h hc hsm.1 hst.wr hr.2 h6⟩
        exact (hH.clo ((Tag245.keep h hc hnn hst.wr hc hf (.inr (.inr hr.1))).1 ht)).same
          (fun i h7 h8 _ => hst.wr.self h hc h8 (by omega)) hst.wr.ptrG
      · intro f hf'
        have := h.facts f hf'
        split <;> rename_i hf2 <;> simp only [hf2, ite_true, ite_false, Bool.false_eq_true] at this
        · exact this.keep h hc hnn hst.wr (.inr (.inr (by omega)))
        · exact this.keep h hc hnn hst.wr (.inr (.inr hr.1))
      · rw [hp]; rfl
    · split at hs
      case isFalse => cases hs
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨rfl, hor⟩, hpa⟩, hfa⟩ := hcond
      cases hs
      have hct : X.Clo b := h.facts _ (List.contains_iff_mem.1 hfa)
      obtain ⟨hS, hSu⟩ := ci_storable (.inr (.inl rfl)) hci
      refine store_cases h hb (by omega) hk (.inl hkb) h1 hS hSu (by decide) (by decide)
        fun o c M' m' ho0 ho1 _ hc hnn hB hB' hf _ hst => ⟨X.pd, ?_⟩
      have hf := hf hkb
      obtain ⟨hC0, hC⟩ := hct c hc hf hB
      have hal :=h.mr.st.geo.al c (h.mr.st.sub c hc)
      have hw2 : CleanW M' m' c 2 := hst.word h hc hci.clean (by omega) (hC.w2 (by omega))
      refine clo_sim h hc hf hB hnn hpa (by omega) hst.wr (fun j _ _ _ => ?_)
        ⟨hC0, fun h16 => ?_, fun _ => hw2, fun hN h16 => ?_⟩
        fun _ _ j _ _ _ => by obtain rfl : j = 2 := by omega
                              exact hw2
      · obtain rfl : j = 2 := by omega
        exact .inl hw2
      · exact (hC.w1 h16).same fun i hi => hst.wr.self h hc (by omega) (by omega)
      · rcases hC.fn hN h16 with ⟨i, hi, h3⟩ | ⟨g, q', h3, h4, h5⟩
        · exact .inl ⟨i, hi, fun w => by rw [(hst.wr.self h hc (i := 8 + i) (by omega) (by omega)).1 w]; exact h3 w⟩
        · exact .inr ⟨g, q', h3, by rw [hst.wr.ptrG, h4], fun i hi w => by
            rw [(hst.wr.self h hc (i := 8 + i) (by omega) (by omega)).1 w]; exact h5 i hi w⟩
  · cases hs

end PureVeir.Proof.Arena
