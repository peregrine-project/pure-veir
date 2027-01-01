module

public import PureVeir.Proof.ArrMain.Write
public import PureVeir.Proof.ArrMain.DecLoop
public import PureVeir.Compiler.ArrMain
public import PureVeir.Proof.PrimSpec
public import PureVeir.Proof.RcFrontR.Run
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all PureVeir.Semantics.Builtins

/-!
# The contract of the array functions on the main heap

* `MemFnOK R call e`: **the contract of an entry `e` of `memCalls`**. The meaning is the λpure builtin `primRes e.name`, so
  nothing is claimed for arguments on which it has no value. The heap before and after is `StA` (constructor objects,
  closures, numbers of any size, arrays, tokens). The flags of the entry say which arguments are consumed;
* `ExclOK`: the contract of `pg_arr_excl` (those of `pg_inc` and `pg_dec` are in `DecLoop.lean`);
* **`set_of_excl`, `push_of_excl`**: the updates follow from these contracts and the lemmas of `Write.lean`, for shared
  arrays too. This is the state after each step of the emitted code; the run of the code is an open lemma (`Skeleton.lean`);
* `primRes_sval`: the results of the entries stay in the fragment of values.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Arr

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free.Reu (rankAny Held Keep SVal SVals SVals_iff CntR CntBound total_sublist)

attribute [local instance] rankAny

variable [NumM] [LiveB]

/-! ## The contracts -/

/-- The runtime value of an argument or result of type `t` with the word `a`. -/
def argOf : RTy → Nat → RuntimeValue
  | .obj, a => .addr (.val ⟨UInt64.ofNat a⟩)
  | .u w, a => .int w (.val (BitVec.ofNat w a))

/-- The reference that a result of type `t` gives to the caller. -/
def ownOf : RTy → Nat → List Nat
  | .obj, p => [p]
  | .u _, _ => []

/-- The length of an array value; 0 for the others. -/
def arrLen (v : IVal) : Nat := ((arrOfI? v).map List.length).getD 0

/-- An upper bound of the references that a call makes: one, and one for each element of an array that it copies or makes. -/
def memCost (vs : List IVal) (w : IVal) : Nat := 1 + ((w :: vs).map arrLen).sum

/-- **The result `r` of a call with the λpure result `w` of type `t`**: the caller gets the reference to it, the references
    `Tx` and what they hold are kept, and the budget `k` is left. -/
def MemRet [CntBound] (R : RtCtx) (K G : List CEnt) (Tx : List Nat) (m₀ : MemoryState) (k : Nat) (t : RTy) (w : IVal)
    (r : MemoryState × Array RuntimeValue) : Prop :=
  ∃ p, r.2 = #[argOf t p] ∧ p < 2 ^ 64 ∧ ∃ (U' : List CEnt) (D' : List Nat) (m₀' : MemoryState) (G' : List CEnt),
    StA K U' D' m₀' r.1 G' (ownOf t p ++ Tx) ∧ Keep G Tx m₀ G' m₀' ∧ Rv R.arrs m₀' t w (argOf t p) ∧
    total G' (ownOf t p ++ Tx) + k < CntBound.W

/-- **The contract of an entry of the table**: on arguments that are related to `vs`, for which the λpure builtin has the
    value `w`, the call fails or returns `w`. The arguments with the flag `true` are consumed; the other objects are held by
    the references `Tx` of the caller. -/
structure MemFnOK [CntBound] (R : RtCtx) (call : CallOracle) (e : MemCall) : Prop where
  spec : ∀ (K U G : List CEnt) (as Tx : List Nat) (vs : List IVal) (w : IVal) (k : Nat) (m m₀ : MemoryState)
      (D : List Nat),
    StA K U D m₀ m G (selT e.fl as ++ Tx) → vs.length = as.length → as.length = e.ps.length →
    (∀ j (h1 : j < vs.length) (h2 : j < as.length) (h3 : j < e.ps.length),
      Rv R.arrs m₀ e.ps[j] vs[j] (argOf e.ps[j] as[j])) →
    (∀ v ∈ vs, SVal v) → (∀ a ∈ as, a < 2 ^ 64) →
    (∀ j (h2 : j < as.length) (h3 : j < e.ps.length) (h4 : j < e.fl.length),
      e.ps[j] = .obj → e.fl[j] = false → Held G Tx as[j]) →
    primRes e.name vs = some w → total G (selT e.fl as ++ Tx) + (memCost vs w + k) < CntBound.W →
    OkOrFail (call (sym (mangle (nameStr e.name))) ((e.ps.zip as).map fun x => argOf x.1 x.2).toArray m)
      (MemRet R K G Tx m₀ k e.rt w)

/-- The names of the functions differ. The kernel does not run `mangle`, so this is evaluated (`PureVeirTest/ArrMain/Runs.lean`),
    as the checks of the emitter are. -/
def namesOK : Bool := decide (memFns.map (·.name)).Nodup

/-- **`pg_arr_excl(a, k)`** consumes the array `a` and returns an array `p` of the same value, with the count 1 and room for
    at least `k` elements. It fails for `k > arrMax`. -/
def ExclOK (R : RtCtx) (call : CallOracle) : Prop :=
  ∀ (K U G : List CEnt) (Tx : List Nat) (a k : Nat) (va : IVal) (xs : List IVal) (m m₀ : MemoryState) (D : List Nat),
    StA K U D m₀ m G (a :: Tx) → arrOfI? va = some xs → RObj R.arrs m₀ va a → SVal va → a < 2 ^ 64 → k < 2 ^ 64 →
    OkOrFail (call (sym "pg_arr_excl") #[wptr a, w64 k] m) fun r =>
      ∃ p, r.2 = #[wptr p] ∧ p < 2 ^ 64 ∧ k ≤ arrMax ∧
        ∃ (U' : List CEnt) (D' : List Nat) (m₀' : MemoryState) (G' : List CEnt) (cap : Nat),
          StA K U' D' m₀' r.1 G' (p :: Tx) ∧ Keep G Tx m₀ G' m₀' ∧ RObj R.arrs m₀' va p ∧ BytesVal r.1 p 4 1 ∧
          WordAt r.1 (p + 16) cap ∧ k ≤ cap ∧ total G' (p :: Tx) ≤ total G (a :: Tx) + xs.length

/-! ## The updates from the contracts -/

section
variable {R : RtCtx} {K U G : List CEnt} {D Tx T : List Nat} {m₀ m : MemoryState} {call : CallOracle}

theorem StA.perm {T' : List Nat} (h : StA K U D m₀ m G T) (hp : T.Perm T') : StA K U D m₀ m G T' :=
  ⟨h.view, h.inv, h.heap.perm hp, closed_perm h.closed hp⟩

/-- A value at a held reference across `Keep`. -/
theorem StA.keepV [CntR R] {G' : List CEnt} {m₀' : MemoryState} {T' : List Nat} (h : StA K U D m₀ m G T)
    (hT : ∀ a ∈ T', a ∈ T) (H : Keep G T' m₀ G' m₀') {v : IVal} {q : Nat} (hv : SVal v) (hq : q ∈ T')
    (hr : RObj R.arrs m₀ v q) : RObj R.arrs m₀' v q :=
  robj_keepA h.view h.heap.toCHeapX h.closed (fun a ha => h.closed a (List.mem_append_left _ (hT a ha))) H hv
    (.root q hq) hr

/-- What was held is kept when `pg_dec` has released another reference. -/
theorem StA.keepDec {G₀ G' : List CEnt} {T₀ D' : List Nat} {M m' : MemoryState} {p : Nat} (h : StA K U D m₀ m G (p :: T))
    (h' : StA K U D' m₀ m' G' T) (hs : G'.Sublist G) (hK : Keep G₀ T₀ M G m₀) (hT : ∀ a ∈ T₀, a ∈ T) :
    Keep G₀ T₀ M G' m₀ :=
  hK.sub hT (fun _ he => hs.subset he) h.heap.nodup (fun e he => (h.heap.obj e he).even) h'.closed

/-- **`Array.set` in bounds, from the contracts**: `pg_arr_excl`, the store of the new element, `pg_dec` on the old one.
    The array can be shared, and the new element can be the array itself. -/
theorem set_of_excl [HasArr] [CntR R] (hE : ExclOK R call) (hD : DecOK call) {va vv : IVal} {xs : List IVal} {a v k : Nat}
    (h : StA K U D m₀ m G (a :: v :: Tx)) (hx : arrOfI? va = some xs) (ha : RObj R.arrs m₀ va a)
    (hv : RObj R.arrs m₀ vv v) (hsa : SVal va) (hsv : SVal vv) (halt : a < 2 ^ 64) (hvlt : v < 2 ^ 64)
    (hk : k < xs.length) :
    OkOrFail (call (sym "pg_arr_excl") #[wptr a, w64 0] m) fun r => ∃ p, r.2 = #[wptr p] ∧
      ∃ m' old, PtrAt r.1 (p + arrDataOff k) old ∧ r.1.llvmStore (ptrAt (p + arrDataOff k)) (wptr v) = .ok m' ∧
        OkOrFail (call (sym "pg_dec") #[wptr old] m') fun r' => r'.2 = #[wptr old] ∧
          ∃ (U' : List CEnt) (D' : List Nat) (m₀' : MemoryState) (G' : List CEnt),
            StA K U' D' m₀' r'.1 G' (p :: Tx) ∧ Keep G Tx m₀ G' m₀' ∧
            RObj R.arrs m₀' (Impure.arrI (xs.set k vv)) p ∧
            total G' (p :: Tx) ≤ total G (a :: v :: Tx) + xs.length := by
  refine (hE K U G (v :: Tx) a 0 va xs m m₀ D h hx ha hsa halt (by omega)).mono ?_
  rintro r ⟨p, hr, hp, -, U₁, D₁, m₁, G₁, cap, h₁, hK₁, ha₁, hc, -, -, ht₁⟩
  have hv₁ := h.keepV (R := R) (fun q hq => List.mem_cons_of_mem _ hq) hK₁ hsv List.mem_cons_self hv
  obtain ⟨m', hs, m₂, U₂, G₂, old, hold, h₂, hK₂, ha₂, -, ht₂, -⟩ := write_robj h₁ hx ha₁ hv₁ hsa hsv hvlt hk hc
  refine ⟨p, hr, m', old, hold, hs, ?_⟩
  have h₂' := h₂.perm (List.Perm.swap old p Tx)
  refine (h₂'.dec hD (by simpa using hold.1)).mono ?_
  rintro r' ⟨hr', D', G', hsub, h₃⟩
  refine ⟨hr', U₂, D', m₂, G', h₃, h₂'.keepDec h₃ hsub ((hK₁.mono_T fun q hq => List.mem_cons_of_mem _ hq).trans hK₂
    fun q hq => hq) (fun q hq => List.mem_cons_of_mem _ hq), ha₂, ?_⟩
  have := total_sublist hsub (p :: Tx)
  simp only [total, List.length_cons] at this ht₁ ht₂ ⊢
  omega

/-- **`Array.push` from the contract of `pg_arr_excl`**: it makes room, then the element and the size are stored. The
    result has at most `arrMax` elements. -/
theorem push_of_excl [HasArr] [CntR R] (hE : ExclOK R call) {va vv : IVal} {xs : List IVal} {a v : Nat}
    (h : StA K U D m₀ m G (a :: v :: Tx)) (hx : arrOfI? va = some xs) (ha : RObj R.arrs m₀ va a)
    (hv : RObj R.arrs m₀ vv v) (hsa : SVal va) (hsv : SVal vv) (halt : a < 2 ^ 64) (hvlt : v < 2 ^ 64)
    (hn : xs.length + 1 < 2 ^ 64) :
    OkOrFail (call (sym "pg_arr_excl") #[wptr a, w64 (xs.length + 1)] m) fun r => ∃ p, r.2 = #[wptr p] ∧
      (xs ++ [vv]).length ≤ arrMax ∧
      ∃ m1 m', r.1.llvmStore (ptrAt (p + arrDataOff xs.length)) (wptr v) = .ok m1 ∧
        m1.llvmStore (ptrAt (p + 8)) (w64 (xs.length + 1)) = .ok m' ∧
        ∃ (U' : List CEnt) (D' : List Nat) (m₀' : MemoryState) (G' : List CEnt),
          StA K U' D' m₀' m' G' (p :: Tx) ∧ Keep G Tx m₀ G' m₀' ∧ RObj R.arrs m₀' (Impure.arrI (xs ++ [vv])) p ∧
          total G' (p :: Tx) ≤ total G (a :: v :: Tx) + xs.length := by
  refine (hE K U G (v :: Tx) a (xs.length + 1) va xs m m₀ D h hx ha hsa halt hn).mono ?_
  rintro r ⟨p, hr, hp, hmax, U₁, D₁, m₁, G₁, cap, h₁, hK₁, ha₁, hc, hcw, hcap, ht₁⟩
  have hv₁ := h.keepV (R := R) (fun q hq => List.mem_cons_of_mem _ hq) hK₁ hsv List.mem_cons_self hv
  obtain ⟨m1, m', hs1, hs2, m₂, U₂, G₂, h₂, hK₂, ha₂, ht₂⟩ := push_robj h₁ hx ha₁ hv₁ hsa hsv hvlt hcw (by omega) hc
  exact ⟨p, hr, by simpa using hmax, m1, m', hs1, hs2, U₂, D₁, m₂, G₂, h₂,
    (hK₁.mono_T fun q hq => List.mem_cons_of_mem _ hq).trans hK₂ fun q hq => hq, ha₂, by omega⟩
end

/-! ## The values -/

omit [NumM] [LiveB] in
theorem sVal_listI {xs : List IVal} (h : SVals xs) : SVal (listI xs) := by
  induction xs with
  | nil => simp [listI, SVal, SVals, nilInfo]
  | cons x xs ih =>
    simp only [SVals] at h
    simp [listI, SVal, SVals, consInfo, h.1, ih h.2]

omit [NumM] [LiveB] in
/-- An array of values of the fragment is a value of the fragment. -/
theorem sVal_arrI {xs : List IVal} (h : SVals xs) : SVal (Impure.arrI xs) := by
  simp [Impure.arrI, SVal, SVals, arrInfo, sVal_listI h]

omit [NumM] [LiveB] in
/-- A byte array is a value of the fragment. -/
theorem sVal_bytesI (bs : List Nat) : SVal (Impure.bytesI bs) := by
  have h : ∀ bs : List Nat, SVals (bs.map IVal.num) := fun bs => by
    induction bs with
    | nil => simp [SVals]
    | cons b bs ih => simp [SVals, SVal, ih]
  simp [Impure.bytesI, SVal, bytesInfo, h bs]

end PureVeir.Proof.RcMain.Free.Arr
