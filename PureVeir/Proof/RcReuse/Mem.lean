module

public import PureVeir.Proof.RcReuse.Dec
public import PureVeir.Proof.RcReuse.Keep
public import PureVeir.Proof.RCBorrowCall
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The memory part of the invariant and the specifications of callees

The text of `RcLive/Mem.lean` and of `CallSpecCB` (`RcBorrow/Inv.lean`), over the heap with tokens, with
two changes: the property `P` of the view may speak of the live objects and of the tokens, and the
post-conditions promise `Keep` in place of `Extends`. Every specification is for all tokens `K` of the
callers and gives them back.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- **The bound of the count of references**: the references of a state and the budget of increments are
    less than `W`. It is a parameter: a run of cost `c` is taken with `W = c + 1`, and an object that gets
    too many references makes `pg_inc` fail (`incCall_spec`). -/
class CntBound where
  /-- The bound. -/
  W : Nat

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} [LiveB] [CntBound]

/-- **The memory part of the invariant**: a view `m₀` of `m`, the tokens `K` and the live objects `G`, on
    which `P` holds; the counted heap with the references `Tk`; closedness; a budget `B` of
    increments; and the addresses `Bw` are referenced. -/
def CMem (U : List CEnt) (P : List CEnt → List CEnt → MemoryState → Prop) (Tk Bw : List Nat) (B : Nat)
    (m : MemoryState) : Prop :=
  ∃ m₀ D G K, CountViewD (U.map CEnt.a) D m₀ m ∧ HeapInv m₀ ∧ P K G m₀ ∧ CHeap K U m G Tk ∧ CClosed G Tk ∧
    total G Tk + B < CntBound.W ∧ ∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws

theorem CMem.imp {U : List CEnt} {P P' : List CEnt → List CEnt → MemoryState → Prop} {Tk Bw : List Nat}
    {B : Nat} {m : MemoryState} (h : CMem U P Tk Bw B m) (hP : ∀ K G m₀, P K G m₀ → P' K G m₀) :
    CMem U P' Tk Bw B m := by
  obtain ⟨m₀, D, G, K, h1, h2, h3, h4⟩ := h
  exact ⟨m₀, D, G, K, h1, h2, hP K G m₀ h3, h4⟩

theorem CMem.setBw {U : List CEnt} {P : List CEnt → List CEnt → MemoryState → Prop} {Tk Bw : List Nat}
    {B : Nat} {m : MemoryState} (h : CMem U P Tk Bw B m) (Bw' : List Nat)
    (hBw : ∀ p ∈ Bw', p ∈ Tk ∨ p ∈ Bw) : CMem U P Tk Bw' B m := by
  obtain ⟨m₀, D, G, K, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨m₀, D, G, K, h1, h2, h3, h4, h5, h6, fun p hp => ?_⟩
  rcases hBw p hp with hp | hp
  · exact .inr (List.mem_append_left _ hp)
  · exact h7 p hp

/-- **One `pg_inc` under the memory invariant** on a referenced address: the model fails, or there is one
    more reference. -/
theorem CMem.inc {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (hmx : MaxFails call) (fi : Nat) (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {U : List CEnt} {P : List CEnt → List CEnt → MemoryState → Prop} {Tk Bw : List Nat} {B : Nat}
    {m : MemoryState} {p : Nat}
    (h : CMem U P Tk Bw (B + 1) m) (hp : p ∈ Tk ∨ p ∈ Bw) (hlt : p < 2 ^ 64) :
    OkOrFail (call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat p⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ CMem U P (p :: Tk) Bw B r.1) := by
  obtain ⟨m₀, D, G, K, hv, hinv, hP, hch, hcl, hb, hBw⟩ := h
  have hpr : p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws := by
    rcases hp with hp | hp
    · exact .inr (List.mem_append_left _ hp)
    · exact hBw p hp
  refine (incCall_spec hT hmx fi hinc hch hcl hpr hlt).mono ?_
  rintro r ⟨hr, hch', hfr⟩
  obtain ⟨D', hv'⟩ := hv.ofDFrame hfr fun e he => List.mem_map.mpr ⟨e, hch.sub e he, rfl⟩
  refine ⟨hr, m₀, D', G, K, hv', hinv, hP, hch', fun q hq => ?_, ?_, fun q hq => ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · rcases hpr with h1 | h1
        · exact .inl h1
        · exact hcl q h1
      · exact hcl q (List.mem_append_left _ hq)
    · exact hcl q (List.mem_append_right _ hq)
  · simp only [total, List.length_cons] at hb ⊢; omega
  · rcases hBw q hq with h1 | h1
    · exact .inl h1
    · rcases List.mem_append.mp h1 with h1 | h1
      · exact .inr (List.mem_append_left _ (List.mem_cons_of_mem _ h1))
      · exact .inr (List.mem_append_right _ h1)

/-- The live objects `G'` that a `pg_dec` leaves of `G`, with the references `Tk`. -/
structure SubOK (Tk : List Nat) (G G' : List CEnt) : Prop where
  sub : ∀ e ∈ G', e ∈ G
  nodup : (G.map CEnt.a).Nodup
  even : ∀ e ∈ G, e.a % 2 = 0
  closed : CClosed G' Tk

omit [CntBound] in
theorem Keep.subOK {G₀ G G' : List CEnt} {T₀ Tk : List Nat} {M m₀ : MemoryState} (h : Keep G₀ T₀ M G m₀)
    (hT : ∀ a ∈ T₀, a ∈ Tk) (hs : SubOK Tk G G') : Keep G₀ T₀ M G' m₀ :=
  h.sub hT hs.sub hs.nodup hs.even hs.closed

/-- **One `pg_dec` under the memory invariant**: the head reference is released (freeing at
    zero); the borrowed addresses are dropped. `P` has to pass to the objects that are left. -/
theorem CMem.dec {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {U : List CEnt} {P : List CEnt → List CEnt → MemoryState → Prop} {Tk Bw : List Nat} {B : Nat}
    {m : MemoryState} {p : Nat}
    (hPs : ∀ K G G' m₀, SubOK Tk G G' → P K G m₀ → P K G' m₀)
    (h : CMem U P (p :: Tk) Bw B m) (hlt : p < 2 ^ 64) :
    OkOrFail (call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat p⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ CMem U P Tk [] (B + 1) r.1) := by
  obtain ⟨m₀, D, G, K, hv, hinv, hP, hch, hcl, hb, -⟩ := h
  refine (decCall_spec hT8 hT hT16 hTp fi hdec hfree hch hlt).mono ?_
  rintro r ⟨hr, G', hsub, hch', hfr⟩
  obtain ⟨D', hv'⟩ := hv.ofDFrame hfr fun e he => List.mem_map.mpr ⟨e, hch.sub e he, rfl⟩
  have hcl' := CClosed.after hcl hsub hch' hch.sub
  refine ⟨hr, m₀, D', G', K, hv', hinv, hPs K G G' m₀ ⟨fun e he => hsub.subset he, hch.nodup,
    fun e he => (hch.obj e he).even, hcl'⟩ hP, hch', hcl', ?_, fun q hq => by cases hq⟩
  have := sum_length_sublist hsub
  simp only [total, List.length_cons] at hb ⊢; omega

theorem CMem.budget {U : List CEnt} {P : List CEnt → List CEnt → MemoryState → Prop} {Tk Bw : List Nat}
    {B B' : Nat} {m : MemoryState} (h : CMem U P Tk Bw B m) (hB : B' ≤ B) : CMem U P Tk Bw B' m := by
  obtain ⟨m₀, D, G, K, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨m₀, D, G, K, h1, h2, h3, h4, h5, by omega, h7⟩

theorem CMem.perm {U : List CEnt} {P : List CEnt → List CEnt → MemoryState → Prop} {Tk Tk' Bw : List Nat}
    {B : Nat} {m : MemoryState} (h : CMem U P Tk Bw B m) (hp : Tk.Perm Tk') : CMem U P Tk' Bw B m := by
  obtain ⟨m₀, D, G, K, hv, hinv, hP, hch, hcl, hb, hBw⟩ := h
  have hmem : ∀ p, p ∈ Tk' ++ G.flatMap CEnt.ws → p ∈ Tk ++ G.flatMap CEnt.ws := fun p hq => by
    rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_append_left _ (hp.mem_iff.mpr hq)
    · exact List.mem_append_right _ hq
  refine ⟨m₀, D, G, K, hv, hinv, hP, hch.perm hp, fun p hq => hcl p (hmem p hq), ?_, fun p hq => ?_⟩
  · simp only [total] at hb ⊢; rw [← hp.length_eq]; exact hb
  · rcases hBw p hq with h1 | h1
    · exact .inl h1
    · rcases List.mem_append.mp h1 with h1 | h1
      · exact .inr (List.mem_append_left _ (hp.mem_iff.mp h1))
      · exact .inr (List.mem_append_right _ h1)

/-- The post-condition of code with λpure result `w`: the returned address `p` is related to `w` and holds
    one reference; the other references are the callers' `Tx`; the tokens are the callers' `K₀`; what
    `T₀` held at the entry (live objects `G₀`, view `M`) is kept; the budget `Bk` is left. -/
def CntPost (R : RtCtx) (K₀ G₀ : List CEnt) (T₀ : List Nat) (M : MemoryState) (U : List CEnt) (Tx : List Nat)
    (Bk : Nat) (w : IVal) : RuntimeValue → MemoryState → Prop :=
  fun rv m => ∃ p, rv = .addr (.val ⟨UInt64.ofNat p⟩) ∧ p < 2 ^ 64 ∧
    CMem U (fun K G m₀ => Rv R m₀ .obj w rv ∧ Keep G₀ T₀ M G m₀ ∧ K = K₀) (p :: Tx) [] Bk m

theorem CntPost.budget {R : RtCtx} {K₀ G₀ : List CEnt} {T₀ : List Nat} {M : MemoryState} {U : List CEnt}
    {Tx : List Nat} {B B' : Nat} {w : IVal} {rv : RuntimeValue} {m : MemoryState}
    (h : CntPost R K₀ G₀ T₀ M U Tx B w rv m) (hB : B' ≤ B) : CntPost R K₀ G₀ T₀ M U Tx B' w rv m := by
  obtain ⟨p, h1, h2, h3⟩ := h
  exact ⟨p, h1, h2, h3.budget hB⟩

/-- The post-condition with the universe of counted objects existential. -/
def CntPostE (R : RtCtx) (K₀ G₀ : List CEnt) (T₀ : List Nat) (M : MemoryState) (Tx : List Nat) (Bk : Nat)
    (w : IVal) : RuntimeValue → MemoryState → Prop :=
  fun rv m => ∃ U, CntPost R K₀ G₀ T₀ M U Tx Bk w rv m

/-! ## The specifications of callees -/

/-- The result `r` of a call with λpure result `w`, from the state with the view `m₀`, the live objects `G`,
    the tokens `K` and the callers' references `Tx`; the budget `k` is left. -/
def RetOK (R : RtCtx) (K G : List CEnt) (Tx : List Nat) (m₀ : MemoryState) (k : Nat) (w : IVal)
    (r : MemoryState × Array RuntimeValue) : Prop :=
  ∃ p, r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
    ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
      CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ Keep G Tx m₀ G' m₀' ∧ RObj R m₀' w p ∧
      CHeap K U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < CntBound.W

/-- **The specification of a callee with all parameters owned** (the leak-freedom `CallSpecC`). -/
structure CallSpecC (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (n : Nat)
    (Bf : List IVal → Nat) (Pre : List IVal → Prop) : Prop where
  spec : ∀ (K U G : List CEnt) (as Tx : List Nat) (vs : List IVal) (k : Nat) (m m₀ : MemoryState)
      (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ → vs.length = as.length →
    as.length = n →
    (∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j]) →
    (∀ a ∈ as, a < 2 ^ 64) → CHeap K U m G (as ++ Tx) → CClosed G (as ++ Tx) →
    total G (as ++ Tx) + (Bf vs + k) < CntBound.W → Pre vs →
    OkOrFail (call (sym (mangle (nameStr f)))
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ IVal.FirstClass w ∧ RetOK R K G Tx m₀ k w r

/-- **The specification of the callee `f` with the parameter flags `fl`** (`true`: owned): each borrowed
    argument is held by the caller. -/
structure CallSpecCB (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (fl : List Bool)
    (Bf : List IVal → Nat) (Pre : List IVal → Prop) : Prop where
  spec : ∀ (K U G : List CEnt) (as Tx : List Nat) (vs : List IVal) (k : Nat) (m m₀ : MemoryState)
      (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ → vs.length = as.length →
    as.length = fl.length →
    (∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j]) →
    (∀ a ∈ as, a < 2 ^ 64) → (∀ a ∈ selF fl as, Held G Tx a) →
    CHeap K U m G (selT fl as ++ Tx) → CClosed G (selT fl as ++ Tx) →
    total G (selT fl as ++ Tx) + (Bf vs + k) < CntBound.W → Pre vs →
    OkOrFail (call (sym (mangle (nameStr f)))
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ IVal.FirstClass w ∧ RetOK R K G Tx m₀ k w r

/-- With all parameters owned it is `CallSpecC` (used for closures). -/
theorem CallSpecCB.toC {R : RtCtx} {Pg : IProg} {f : Name} {n : Nat} {Bf : List IVal → Nat}
    {Pre : List IVal → Prop} (h : CallSpecCB R Pg call f (List.replicate n true) Bf Pre) :
    CallSpecC R Pg call f n Bf Pre := by
  refine ⟨fun K U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hch hcl hbud hpre => ?_⟩
  have hsel : selT (List.replicate n true) as = as := selT_replicate' hn
  refine h.spec K U G as Tx vs k m m₀ D hv hinv hgl hvl (by simpa using hn) hrel has
    (by rw [selF_replicate]; intro a ha; cases ha) (by rw [hsel]; exact hch) (by rw [hsel]; exact hcl)
    (by rw [hsel]; exact hbud) hpre

/-- **The specification of `pg_apply_1` under the counted heap.** -/
structure ApplySpecC (R : RtCtx) (Pg : IProg) (call : CallOracle) (Bf : IVal → IVal → Nat)
    (Pre : IVal → IVal → Prop) : Prop where
  spec : ∀ (K U G : List CEnt) (c x : Nat) (Tx : List Nat) (vc vx : IVal) (k : Nat)
      (m m₀ : MemoryState) (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ →
    RObj R m₀ vc c → RObj R m₀ vx x → c < 2 ^ 64 → x < 2 ^ 64 →
    CHeap K U m G (c :: x :: Tx) → CClosed G (c :: x :: Tx) →
    total G (c :: x :: Tx) + (Bf vc vx + k) < CntBound.W → Pre vc vx →
    OkOrFail (call (sym "pg_apply_1")
        #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat x⟩)] m)
      fun r => ∃ w, (∃ n, applyVal Pg n vc [vx] = .ok w) ∧ IVal.FirstClass w ∧ RetOK R K G Tx m₀ k w r

theorem RetOK.budget {R : RtCtx} {K G : List CEnt} {Tx : List Nat} {m₀ : MemoryState} {k k' : Nat} {w : IVal}
    {r : MemoryState × Array RuntimeValue} (h : RetOK R K G Tx m₀ k w r) (hk : k' ≤ k) :
    RetOK R K G Tx m₀ k' w r := by
  obtain ⟨p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'⟩ := h
  exact ⟨p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', by omega⟩

/-- **The specification of the code of the closures of `f` at its companion symbol**, on an argument
    array of one word. -/
structure CloSpec1C (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (Bf : IVal → Nat)
    (Pre : IVal → Prop) : Prop where
  spec : ∀ (K U G : List CEnt) (Ap : Pointer) (x : Nat) (Tx : List Nat) (vx : IVal) (k : Nat)
      (m m₀ : MemoryState) (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ →
    LiveHolds m Ap.address.toNat 8 →
    (∀ j < 8, m.byte (UInt64.ofNat (Ap.address.toNat + j)) = ⟨UInt8.ofNat (x / 2 ^ (8 * j)), 0⟩) →
    RObj R m₀ vx x → x < 2 ^ 64 → CHeap K U m G (x :: Tx) → CClosed G (x :: Tx) →
    total G (x :: Tx) + (Bf vx + k) < CntBound.W → Pre vx →
    OkOrFail (call (R.cloSym f) #[.addr (.val Ap)] m)
      fun r => ∃ w, (∃ n, callDecl Pg n f [vx] = .ok w) ∧ IVal.FirstClass w ∧ RetOK R K G Tx m₀ k w r

/-- **The specification of the code of the closures of `f` at its companion symbol, on an argument array
    of `n` words.** -/
structure CloSpecNC (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (n : Nat)
    (Bf : List IVal → Nat) (Pre : List IVal → Prop) : Prop where
  spec : ∀ (K U G : List CEnt) (Ap : Pointer) (as Tx : List Nat) (vs : List IVal) (k : Nat)
      (m m₀ : MemoryState) (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ → vs.length = as.length →
    as.length = n → LiveHolds m Ap.address.toNat (8 * n) →
    (∀ i (hi : i < as.length), ∀ j < 8, m.byte (UInt64.ofNat (Ap.address.toNat + 8 * i + j)) =
      ⟨UInt8.ofNat (as[i] / 2 ^ (8 * j)), 0⟩) →
    (∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j]) →
    (∀ a ∈ as, a < 2 ^ 64) → CHeap K U m G (as ++ Tx) → CClosed G (as ++ Tx) →
    total G (as ++ Tx) + (Bf vs + k) < CntBound.W → Pre vs →
    OkOrFail (call (R.cloSym f) #[.addr (.val Ap)] m)
      fun r => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ IVal.FirstClass w ∧ RetOK R K G Tx m₀ k w r

end PureVeir.Proof.RcMain.Live.Reu
