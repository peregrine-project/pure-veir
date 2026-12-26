module

public import PureVeir.Proof.RCApplyCnt
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic
import all Veir.ForLean
import all Veir.Data.LLVM.Byte.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Data.Pointer.Basic
import all Veir.IR.Attribute
import all Std.Data.ByteSlice
import all Init.Data.ByteArray.Extra
import all Init.Data.Repr

/-!
# The companion of a declaration with `n` object parameters

`compileClo` emits, for a declaration `f` with `n ≥ 1` object parameters and an object result,
the function `f._clo(x0)`: word `k` of the argument array is loaded into `v{2k+1}` (through
`a{2k} := gep x0 (8k)` for `k ≥ 1`), `f` is called on the loaded words, its result returned.
`cloLitN s n` is this function (`cloLitN s 1 = cloLit1 s`, `cloLitN s 2 = cloLit2 s`).

* `cloLoads_run`: the loads, by induction over the words.
* `cloLitN_run`: the run of the companion is the call of `f` on the words.
* `cloSpecNC_of_callSpecC`, `cloSpecNC_knot`: `CloSpecNC … n` for every `n` from `CallSpecC` of
  `f` with `n` parameters.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## The literal -/

/-- The register of word `k` of the argument array. -/
def cloV (k : Nat) : String := nm "v" (2 * k + 1)

/-- The register of the address of word `k` (`k ≥ 1`). -/
def cloA (k : Nat) : String := nm "a" (2 * k)

/-- The operations that load word `k`. -/
def cloLoad : Nat → List MOp
  | 0 => [MOp.load (cloV 0) MTy.ptr "x0"]
  | k + 1 => [MOp.gep (cloA (k + 1)) "x0" ((8 * (k + 1) : Nat) : Int),
      MOp.load (cloV (k + 1)) MTy.ptr (cloA (k + 1))]

/-- The loads of the words `0, …, k - 1`. -/
def cloLoads : Nat → List MOp
  | 0 => []
  | k + 1 => cloLoads k ++ cloLoad k

/-- The arguments of the call: the loaded words `0, …, k - 1`. -/
def cloArgs : Nat → List MArg
  | 0 => []
  | k + 1 => cloArgs k ++ [(cloV k, MTy.ptr)]

/-- The block of the companion for `n` object parameters. -/
def cloBlockN (s : String) (n : Nat) : MBlock :=
  { label := "entry",
    args := [("x0", MTy.ptr)],
    ops := (cloLoads n ++ [MOp.call (nm "v" (2 * n)) MTy.ptr s (cloArgs n)]).toArray,
    term := MTerm.ret (nm "v" (2 * n), MTy.ptr) }

/-- **The function `compileClo` emits for a declaration with `n` object parameters and an object
    result**, of mangled name `s`. -/
def cloLitN (s : String) (n : Nat) : MFunc :=
  { name := s ++ "._clo", params := [MTy.ptr], ret := MTy.ptr, blocks := [cloBlockN s n] }

theorem nm_v1 : nm "v" (2 * 0 + 1) = "v1" := by
  apply String.toList_inj.mp; simp [Nat.repr, Nat.toDigits, Nat.toDigitsCore]
theorem nm_v2 : nm "v" (2 * 1) = "v2" := by
  apply String.toList_inj.mp; simp [Nat.repr, Nat.toDigits, Nat.toDigitsCore]
theorem nm_v3 : nm "v" (2 * (0 + 1) + 1) = "v3" := by
  apply String.toList_inj.mp; simp [Nat.repr, Nat.toDigits, Nat.toDigitsCore]
theorem nm_v4 : nm "v" (2 * 2) = "v4" := by
  apply String.toList_inj.mp; simp [Nat.repr, Nat.toDigits, Nat.toDigitsCore]
theorem nm_a2 : nm "a" (2 * (0 + 1)) = "a2" := by
  apply String.toList_inj.mp; simp [Nat.repr, Nat.toDigits, Nat.toDigitsCore]
theorem nm_x0 : nm "x" 0 = "x0" := by
  apply String.toList_inj.mp; simp [Nat.repr, Nat.toDigits, Nat.toDigitsCore]

theorem cloLitN_one (s : String) : cloLitN s 1 = cloLit1 s := by
  simp only [cloLitN, cloLit1, cloBlockN, cloBlock1, cloLoads, cloLoad, cloArgs, cloV, nm_v1, nm_v2]
  rfl

theorem cloLitN_two (s : String) : cloLitN s 2 = cloLit2 s := by
  simp only [cloLitN, cloLit2, cloBlockN, cloBlock2, cloLoads, cloLoad, cloArgs, cloV, cloA, nm_v1,
    nm_v3, nm_v4, nm_a2]
  rfl

/-! ## Register names -/

theorem nm_head (p : String) (c : Char) (hp : p.toList.head? = some c) (n : Nat) :
    (nm p n).toList.head? = some c := by
  simp only [nm, String.toList_append]
  cases h : p.toList with
  | nil => rw [h] at hp; cases hp
  | cons a l => rw [h] at hp; simpa using hp

theorem nm_ne_pfx {p q : String} {c d : Char} (hp : p.toList.head? = some c)
    (hq : q.toList.head? = some d) (hcd : c ≠ d) (i j : Nat) : nm p i ≠ nm q j := by
  intro h
  have := congrArg (fun s : String => s.toList.head?) h
  simp only [nm_head p c hp, nm_head q d hq, Option.some.injEq] at this
  exact hcd this

theorem cloV_ne_x0 (k : Nat) : cloV k ≠ "x0" := by
  rw [← nm_x0]; exact nm_ne_pfx (c := 'v') (d := 'x') rfl rfl (by decide) _ 0

theorem cloA_ne_x0 (k : Nat) : cloA k ≠ "x0" := by
  rw [← nm_x0]; exact nm_ne_pfx (c := 'a') (d := 'x') rfl rfl (by decide) _ 0

theorem cloA_ne_cloV (k j : Nat) : cloA k ≠ cloV j :=
  nm_ne_pfx (c := 'a') (d := 'v') rfl rfl (by decide) _ _

theorem cloV_ne (k j : Nat) (h : k ≠ j) : cloV k ≠ cloV j :=
  nm_ne digitFree_v digitFree_v (by omega)

/-! ## The run -/

/-- The bytes of word `k` of the argument array, as a load reads them. -/
theorem cloWord_live {m : MemoryState} {Ap : Pointer} {as : List Nat}
    (hl : LiveHolds m Ap.address.toNat (8 * as.length))
    (hb : ∀ i (hi : i < as.length), ∀ j < 8, m.byte (UInt64.ofNat (Ap.address.toNat + 8 * i + j)) =
      ⟨UInt8.ofNat (as[i] / 2 ^ (8 * j)), 0⟩) (k : Nat) (hk : k < as.length) :
    LiveBytesAt m (Ap.address.toNat + 8 * k) (leBytes 8 as[k]) := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [leBytes_length]; exact hl.sub (by omega) (by omega)
  · rw [leBytes_getElem]
    rw [leBytes_length] at hi
    exact hb k hk i hi

set_option maxHeartbeats 1000000 in
/-- **The loads of the companion**, by induction over the words: after `cloLoads k` the register
    `cloV j` holds word `j` (`j < k`); the memory is unchanged. -/
theorem cloLoads_run {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (m : MemoryState) {Ap : Pointer} {as : List Nat} (has : ∀ a ∈ as, a < 2 ^ 64)
    (hl : LiveHolds m Ap.address.toNat (8 * as.length))
    (hb : ∀ i (hi : i < as.length), ∀ j < 8, m.byte (UInt64.ofNat (Ap.address.toNat + 8 * i + j)) =
      ⟨UInt8.ofNat (as[i] / 2 ^ (8 * j)), 0⟩)
    (ha : Ap.address.toNat ≠ 0) :
    ∀ k (hk : k ≤ as.length) (regs : Regs), regs "x0" = some (.addr (.val Ap)) →
      ∃ regs', execOps T call (cloLoads k) (regs, m) = .ok (regs', m) ∧
        regs' "x0" = some (.addr (.val Ap)) ∧
        ∀ j (hj : j < k), regs' (cloV j) = some (.addr (.val ⟨UInt64.ofNat (as[j]'(by omega))⟩)) := by
  intro k
  induction k with
  | zero => intro _ regs hx; exact ⟨regs, rfl, hx, fun j hj => absurd hj (by omega)⟩
  | succ k ih =>
    intro hk regs hx
    obtain ⟨regs1, h1, hx1, hv1⟩ := ih (by omega) regs hx
    have hw := cloWord_live hl hb k (by omega)
    have hak : Ap.address.toNat + 8 * k ≠ 0 := by omega
    have hld := llvmLoad_ptr_of_live (has _ (List.getElem_mem (by omega))) hw hak hTp
    simp only [cloLoads]
    rw [execOps_append, h1, Interp.bind_ok]
    cases k with
    | zero =>
      have hAp : ptrAt (Ap.address.toNat + 8 * 0) = Ap := by simp [ptrAt]
      rw [hAp] at hld
      refine ⟨regs1.set (cloV 0) (.addr (.val ⟨UInt64.ofNat as[0]⟩)), ?_, ?_, ?_⟩
      · simp only [cloLoad, execOps_cons, execOp, hx1, hld]
        rfl
      · rw [Regs.set_other _ _ (cloV_ne_x0 0).symm]; exact hx1
      · intro j hj
        have : j = 0 := by omega
        subst this
        exact Regs.set_same _ _ _
    | succ k =>
      have hg : gepSem (.val Ap) (((8 * (k + 1) : Nat) : Int)) =
          .val (ptrAt (Ap.address.toNat + 8 * (k + 1))) := gepSem_nat Ap _
      refine ⟨(regs1.set (cloA (k + 1)) (.addr (.val (ptrAt (Ap.address.toNat + 8 * (k + 1)))))).set
        (cloV (k + 1)) (.addr (.val ⟨UInt64.ofNat as[k + 1]⟩)), ?_, ?_, ?_⟩
      · simp only [cloLoad, execOps_cons, execOp, hx1, hg, Interp.bind_ok,
          Regs.set_same, hld]
        rfl
      · rw [Regs.set_other _ _ (cloV_ne_x0 _).symm, Regs.set_other _ _ (cloA_ne_x0 _).symm]
        exact hx1
      · intro j hj
        by_cases hjk : j = k + 1
        · subst hjk; exact Regs.set_same _ _ _
        · rw [Regs.set_other _ _ (cloV_ne j (k + 1) hjk), Regs.set_other _ _ (cloA_ne_cloV _ _).symm]
          exact hv1 j (by omega)

/-- The arguments of the call read from the registers: the words. -/
theorem cloArgs_mapM {as : List Nat} {regs : Regs} :
    ∀ k (hk : k ≤ as.length),
      (∀ j (hj : j < k), regs (cloV j) = some (.addr (.val ⟨UInt64.ofNat (as[j]'(by omega))⟩))) →
      (cloArgs k).mapM (fun a => regs a.1) =
        some ((as.take k).map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩))
  | 0, _, _ => by simp [cloArgs]
  | k + 1, hk, hv => by
    have ih := cloArgs_mapM k (by omega) fun j hj => hv j (by omega)
    simp only [cloArgs, List.mapM_append, ih, List.mapM_cons, List.mapM_nil, hv k (by omega)]
    rw [List.take_add_one, List.getElem?_eq_getElem (show k < as.length by omega)]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
    rfl

set_option maxHeartbeats 2000000 in
/-- **The run of the companion for `n` words**: the words loaded from the array, the declaration
    called on them, its result returned. -/
theorem cloLitN_run {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (s : String)
    (f : Nat) (m : MemoryState) {Ap : Pointer} {as : List Nat} (has : ∀ a ∈ as, a < 2 ^ 64)
    (hl : LiveHolds m Ap.address.toNat (8 * as.length))
    (hb : ∀ i (hi : i < as.length), ∀ j < 8, m.byte (UInt64.ofNat (Ap.address.toNat + 8 * i + j)) =
      ⟨UInt8.ofNat (as[i] / 2 ^ (8 * j)), 0⟩)
    (ha : Ap.address.toNat ≠ 0) :
    runFuncCFG T call (f + 1) (cloLitN s as.length) #[.addr (.val Ap)] m =
      (call (sym s) (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray
          { m with depth := m.depth + 1 } >>= fun r =>
        match r.2.toList with
        | [rv] => .ok (r.1.popFrame m.depth, #[rv])
        | _ => .fail none) := by
  obtain ⟨regs', hrun, -, hv⟩ := cloLoads_run (call := call) hTp ({ m with depth := m.depth + 1 })
    has hl hb ha as.length (Nat.le_refl _) (Regs.set (fun _ => none) "x0" (.addr (.val Ap)))
    (Regs.set_same _ _ _)
  have hargs := cloArgs_mapM as.length (Nat.le_refl _) hv
  rw [List.take_length] at hargs
  simp only [runFuncCFG, cloLitN, cloBlockN, bindArgs, Option.map_some]
  simp only [runFrom, execOps_append, hrun, Interp.bind_ok, execOps_cons, execOp, hargs]
  cases hc : call (sym s) (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray
      { m with depth := m.depth + 1 } with
  | fail op => rfl
  | ub op => rfl
  | ok r =>
    obtain ⟨m', rs⟩ := r
    simp only [Interp.bind_ok]
    cases h : rs.toList with
    | nil => rfl
    | cons rv t =>
      cases t with
      | nil => simp [execOps_nil, Regs.set_same]
      | cons _ _ => rfl

/-! ## The specification -/

/-- **`CloSpecNC` for `n` words from the companion and the declaration**: an oracle whose
    companion symbol of `f` runs `cloLitN` with the runtime of `call` satisfies `CloSpecNC … n`
    when `call` satisfies `CallSpecC` of `f` with `n` parameters. -/
theorem cloSpecNC_of_callSpecC {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    {R : RtCtx} {Pg : IProg} {f : Name} {n : Nat} {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    {call' : CallOracle} {Fw : Nat} (hn : 0 < n)
    (hw : ∀ a m, call' (R.cloSym f) a m = runFuncCFG T call Fw (cloLitN (mangle (nameStr f)) n) a m)
    (hcs : CallSpecC R Pg call f n Bf Pre) : CloSpecNC R Pg call' f n Bf Pre := by
  refine ⟨fun U G Ap as Tx vs k m m₀ D hv hinv hgl hlv hlen hlive hbytes hrel has hch hcl hbud hpre => ?_⟩
  rw [hw]
  subst hlen
  cases Fw with
  | zero => exact .inl ⟨none, by simp [runFuncCFG, cloLitN, cloBlockN, bindArgs, runFrom]⟩
  | succ fw =>
    have ha := hv.live_ne0 hinv hlive (by omega)
    rw [cloLitN_run hTp _ fw m has hlive hbytes ha]
    have hv1 := hv.depth (m.depth + 1)
    have hch1 : CHeap U ({ m with depth := m.depth + 1 } : MemoryState) G (as ++ Tx) :=
      hch.frame (DFrame.depth [] m _) (by simp) (by simp)
    rcases hcs.spec U G as Tx vs k _ m₀ D hv1 hinv hgl hlv rfl hrel has hch1 hcl hbud hpre with
      ⟨op, hop⟩ | ⟨⟨m4, rs⟩, hr, w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext', hrw,
        hch', hcl', hb'⟩
    · refine .inl ⟨op, ?_⟩
      rw [hop]; rfl
    · simp only at hr2 hv' hch'
      subst hr2
      rw [hr]
      exact OkOrFail.ok ⟨w, hcd, hfc, p, rfl, hplt, U', m₀'.popFrame m.depth, D', G', hv'.popFrame _,
        heapInv_popFrame hinv' _, hext'.trans (extends_popFrame _ _),
        RObj_mono_ext (extends_popFrame _ _) w p hrw,
        hch'.frame (DFrame.popFrame [] _ _) (by simp) (by simp), hcl', hb'⟩

/-- **`CloSpecNC` in a knot holding the companion**, for every number `n ≥ 1` of words: at every
    level, when the knot's functions hold `cloLitN … n` at `f`'s companion symbol and `CallSpecC`
    of `f` holds at every level. -/
theorem cloSpecNC_knot [OvfRt] {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {R : RtCtx} {Pg : IProg} {f : Name} {n : Nat}
    {Bf : List IVal → Nat} {Pre : List IVal → Prop} {s : ByteArray} {Fw : Nat} (hn : 0 < n)
    (hfw : fns.find? (fun q => q.1 == R.cloSym f) = some (s, Fw, cloLitN (mangle (nameStr f)) n))
    (hs1 : R.cloSym f ≠ sym "pg_inc") (hs2 : R.cloSym f ≠ sym "pg_dec")
    (hs3 : R.cloSym f ≠ sym "pg_free") (hs4 : R.cloSym f ≠ sym "pg_alloc")
    (hcs : ∀ k, CallSpecC R Pg (knotRC T fi fns k) f n Bf Pre) :
    ∀ k, CloSpecNC R Pg (knotRC T fi fns k) f n Bf Pre := by
  intro k
  cases k with
  | zero => exact ⟨fun _ _ _ _ _ _ _ m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      .inl ⟨none, knotRC_zero_fn hs1 hs2 hs3 hs4 _ m⟩⟩
  | succ k =>
    refine cloSpecNC_of_callSpecC hTp (Fw := Fw) hn (fun a m => ?_) (hcs k)
    show rcLim T fi [] _ (R.cloSym f) a m = _
    rw [rcLim_other hs1 hs2 hs3 hs4]
    simp only [hfw]

end PureVeir.Proof
