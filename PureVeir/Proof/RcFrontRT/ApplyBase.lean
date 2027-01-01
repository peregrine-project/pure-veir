module

public import PureVeir.Proof.RcFrontRT.Mem
public import PureVeir.Proof.RcFrontR.ApplyFull
public import PureVeir.Proof.RcNumR.FrameKept
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# `pg_apply_1` returns: the frame of the argument array, the counts, the code of a closure

`pg_apply_1` holds the arguments of the closure in a stack array while the code of the closure runs. The array is a live
object of the frame of `pg_apply_1`, so the callee starts in a memory with a live frame above the base of the caller.

* `ArenaT d m`: the frames above `d` are dead, but for the frame of the current depth. The callee is specified at the base
  `m.depth`; `ArenaT.ret` goes back to the base `d` after the return, by `KeepF`.
* `alloc_roomF`: a stack allocation is paid from the bytes of the budget.
* `incCall_frames`, `decCall_frames`: `pg_inc`, and `pg_dec` at a count of 2 or more, keep the array.
* `CloSpecT`, `ApplySpecT`: the specifications of the code of a closure and of `pg_apply_1`.
* `cloSpecT_of_callSpec`: the first from the specification of the declaration.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free
open PureVeir.Proof.RcNumR (KeepF FKept)

/-! ## The arena with one live frame -/

/-- No live object belongs to a frame above `d`, but for the frame of the current depth. -/
structure ArenaT (d : Nat) (m : MemoryState) : Prop where
  depth : d < m.depth
  dead : ∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o → ∀ k, o.frame = some k → d < k → k ≠ m.depth →
    o.live = false

section
variable {d e : Nat} {m m' : MemoryState} {F : List CEnt}

theorem ArenaT.here (h : ArenaT d m) : Arena m.depth m :=
  ⟨Nat.le_refl _, fun i o ho k hk hlt => h.dead i o ho k hk (Nat.lt_trans h.depth hlt) (by omega)⟩

theorem ArenaT.enter (h : Arena d m) : ArenaT d { m with depth := m.depth + 1 } :=
  ⟨Nat.lt_succ_of_le h.depth, fun i o ho k hk hlt _ => h.dead i o ho k hk hlt⟩

theorem ArenaT.congr (h : ArenaT d m) (hd : m'.depth = m.depth) (ho : m'.objects = m.objects) : ArenaT d m' :=
  ⟨hd ▸ h.depth, fun i o hi k hk hlt hne => h.dead i o (ho ▸ hi) k hk hlt (hd ▸ hne)⟩

theorem ArenaT.push (h : ArenaT d m) {o : MemoryObject} (hd : m'.depth = m.depth) (ho : m'.objects = m.objects.push o)
    (hf : o.frame = some m.depth) : ArenaT d m' := by
  refine ⟨hd ▸ h.depth, fun i o' hi k hk hlt hne => ?_⟩
  rw [ho] at hi
  rcases Loop.getElem?_push' hi with ⟨-, rfl⟩ | hi
  · rw [hf] at hk; cases hk; exact absurd hd.symm hne
  · exact h.dead i o' hi k hk hlt (hd ▸ hne)

theorem ArenaT.frame (h : ArenaT d m) (hF : PureVeir.Proof.DFrame F m m') (hd : m'.depth = m.depth) : ArenaT d m' := by
  refine ⟨hd ▸ h.depth, fun i o' ho' k hk hlt hne => ?_⟩
  have hi : i < m.objects.size := by rw [← hF.size]; exact (Array.getElem?_eq_some_iff.mp ho').1
  obtain ⟨o₂, h1, -, -, h2, h3⟩ := hF.kill i _ (Array.getElem?_eq_getElem hi)
  rw [ho'] at h1; cases h1
  have := h.dead i _ (Array.getElem?_eq_getElem hi) k (h2 ▸ hk) hlt (hd ▸ hne)
  cases hl : o'.live with
  | false => rfl
  | true => rw [h3 hl] at this; exact this

/-- **After the call and the return** no frame above `d` is live. -/
theorem ArenaT.ret (h : ArenaT d m) (hk : FKept m.depth m m') (hd : m.depth = e + 1) : Arena d (m'.popFrame e) := by
  refine ⟨by have := h.depth; simp only [MemoryState.popFrame]; omega, fun i o' ho' k hf hlt => ?_⟩
  simp only [MemoryState.popFrame, Array.getElem?_map, Option.map_eq_some_iff] at ho'
  obtain ⟨o, ho, rfl⟩ := ho'
  split
  · rfl
  · rename_i hne
    rw [ite_eq_right hne] at hf
    cases hl : o.live with
    | false => rfl
    | true =>
      by_cases hkd : k ≤ m.depth
      · obtain ⟨o₁, h1, h2, h3⟩ := hk.kl i o ho hl k hf hkd
        have := h.dead i o₁ h1 k h3 hlt (by rintro rfl; exact hne (hd ▸ hf))
        rw [h2] at this; cases this
      · have := hk.nla o (Array.mem_of_getElem? ho) k hf (by rw [hk.dep]; omega)
        rw [hl] at this; cases this
end

/-- **An allocation in a frame returns and takes `cell n` of the credit.** -/
theorem alloc_roomF {lim c : Nat} {m : MemoryState} {n : UInt64} (fr : Option Nat) (h : Room lim (cell n.toNat + c) m) :
    ∃ m' p, m.alloc n fr = .ok (m', p) ∧ Room lim c m' := by
  obtain ⟨m₁, p, h1, h2⟩ := alloc_room h
  have hm := (alloc_ok h1).1
  refine ⟨{ m with objects := m.objects.push { base := p.address, size := n.toNat, frame := fr } }, p, ?_, ?_⟩
  · unfold MemoryState.alloc at h1 ⊢
    dsimp only at h1 ⊢
    split at h1
    · cases h1
    · rename_i hc
      rw [ite_eq_right hc]
      simp only [pure, Interp.ok.injEq, Prod.mk.injEq] at h1 ⊢
      obtain ⟨-, rfl⟩ := h1
      exact ⟨rfl, rfl⟩
  · subst hm
    refine h2.shape rfl (by simp) fun i o o' h3 h4 => ?_
    rcases Loop.getElem?_push' h3 with ⟨h5, rfl⟩ | h3 <;> rcases Loop.getElem?_push' h4 with ⟨h6, rfl⟩ | h4
    · exact ⟨rfl, rfl⟩
    · have := (Array.getElem?_eq_some_iff.mp h4).1; omega
    · have := (Array.getElem?_eq_some_iff.mp h3).1; omega
    · rw [h3] at h4; cases h4; exact ⟨rfl, rfl⟩

end PureVeir.Proof.RcRet

namespace PureVeir.Proof.RcRet.Tok

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free
open PureVeir.Proof.RcNumR (KeepF FKept)

attribute [local instance] rankAny

variable {T : MTy → TypeAttr} {call : CallOracle} [NumM] [LiveB]

/-! ## The counts, and the array of the caller -/

/-- What a call of `pg_inc` or `pg_dec` that frees nothing does to the objects. -/
def popObjs (m m' : MemoryState) : Prop :=
  m'.objects = m.objects.map fun o => if o.frame = some (m.depth + 1) then { o with live := false } else o

/-- **`pg_inc` keeps the frame of the caller**: `incCall_spec`, the objects, and the bytes outside the count word. -/
theorem incCall_frames {X : List Nat} {K : List CEnt} {sg : IntegerType.Signedness}
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) (hinc : RunsAt T call "pg_inc" incFnLit) {U G : List CEnt}
    {m : MemoryState} {Tk : List Nat} {p : Nat} (h : CHeapX K X U m G Tk) (hcl : CClosed G Tk)
    (hp : p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws) (hb : total G Tk + 1 < 2 ^ 32) (hlt : p < 2 ^ 64) :
    ∃ m', call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat p⟩)] m = .ok (m', #[.addr (.val ⟨UInt64.ofNat p⟩)]) ∧
      CHeapX K X U m' G (p :: Tk) ∧ DFrame G m m' ∧ m'.depth = m.depth ∧ popObjs m m' ∧
      (∀ b, b < 2 ^ 64 → (p % 2 = 1 ∨ b < p ∨ p + 4 ≤ b) →
        m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)) := by
  obtain ⟨m', hrun, hch, hfr, hd⟩ := incCall_spec hT hinc h hcl hp hb hlt
  refine ⟨m', hrun, hch, hfr, hd, ?_⟩
  -- the same call of an oracle that runs `incFnLit` at a fixed fuel
  let c' : CallOracle := fun s a m => if s = sym "pg_inc" then PureVeir.Proof.runFuncCFG T call 4 incFnLit a m else call s a m
  have hc' : ∀ a m, c' (sym "pg_inc") a m = PureVeir.Proof.runFuncCFG T c' (0 + 4) incFnLit a m := fun a m => by
    have : PureVeir.Proof.runFuncCFG T c' 4 incFnLit = PureVeir.Proof.runFuncCFG T call 4 incFnLit :=
      Mpn.Cnt.run_congr (ns := ["pg_alloc"]) (fun n hn => by
        obtain rfl := List.mem_singleton.1 hn
        funext a m
        simp only [c', ite_eq_right (RcRet.Bor.sne (show "pg_alloc" ≠ "pg_inc" by decide))]) (by decide) 4
    rw [Nat.zero_add, this]
    simp only [c', ite_true]
  obtain ⟨m₂, h1, -, -, h2, -, h3⟩ := RcMain.Free.incCall_frames hT 0 hc' h.toCHeapX hcl hp hb hlt
  simp only [c', ite_true] at h1
  have := hinc [⟨UInt64.ofNat p⟩] m _ ⟨UInt64.ofNat p⟩ rfl (runFuncCFG_of 0 h1) rfl
  have he := hrun.symm.trans this
  cases he
  exact ⟨h2, h3⟩

omit [LiveB] in
/-- **`pg_dec` at a count of 2 or more** decrements the count and frees nothing. -/
theorem decCall_frames [NoArr] (ho : NumM.old = false) {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (hdec : RunsAt T call "pg_dec" decM)
    {m : MemoryState} {c k : Nat} (hc : c < 2 ^ 64) (he : c % 2 = 0) (hc0 : c ≠ 0) (hs : ScalarAt m c 4 (k + 2)) :
    ∃ m', call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat c⟩)] m = .ok (m', #[.addr (.val ⟨UInt64.ofNat c⟩)]) ∧
      popObjs m m' ∧ (∀ b, b < 2 ^ 64 → (b < c ∨ c + 4 ≤ b) →
        m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)) := by
  have hP : (⟨UInt64.ofNat c⟩ : Pointer).address.toNat = c := UInt64.toNat_ofNat_of_lt hc
  have hs' : ScalarAt ({ m with depth := m.depth + 1 } : MemoryState) (⟨UInt64.ofNat c⟩ : Pointer).address.toNat 4 (k + 2) := by
    rw [hP]; exact hs
  obtain ⟨kl, rk, rv, ra, S⟩ := decM_stepsH ho hT8 hT hT16 hTp call
  obtain ⟨m'', hrun, -, hso, -⟩ := S.decrH ⟨UInt64.ofNat c⟩ _ 0
    (Regs.set (Regs.set (fun _ => none) "x0" (.addr (.val ⟨UInt64.ofNat c⟩))) "o1" (.addr (.val ⟨UInt64.ofNat c⟩)))
    (by simp [Regs.set]) (by rw [hP]; exact he) (by rw [hP]; exact hc0) hs' (x0v := .addr (.val ⟨UInt64.ofNat c⟩))
    (by simp [Regs.set])
  rw [hP] at hso
  have h1 := S.entry 5 (.addr (.val ⟨UInt64.ofNat c⟩)) m
  rw [show (5 : Nat) = 0 + 5 from rfl, hrun, Interp.bind_ok] at h1
  refine ⟨_, hdec [⟨UInt64.ofNat c⟩] m _ ⟨UInt64.ofNat c⟩ (by rw [decM_noArr NoArr.no]; split <;> rfl) (runFuncCFG_of 0 h1) rfl, ?_,
    fun b hb hd => hso.bytes b hb hd⟩
  simp only [popObjs, MemoryState.popFrame, hso.objects]

/-! ## The specifications -/

/-- The memory has the symbols `S`. Code that builds a closure reads the address of its symbol. -/
def SymIn (S : List ByteArray) (m : MemoryState) : Prop := ∀ s ∈ S, (m.globals[s]?).isSome

theorem SymIn.congr {S : List ByteArray} {m m' : MemoryState} (h : SymIn S m) (e : m'.globals = m.globals) : SymIn S m' :=
  fun s hs => e ▸ h s hs

theorem SymIn.nil {m : MemoryState} : SymIn [] m := fun _ h => by cases h

/-- **The specification of the callee `f`**, as `CallSpecCB`, from a memory with the symbols `S`. -/
structure CallSpecS [LimB] (S : List ByteArray) (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (fl : List Bool)
    (Bf : List IVal → Bud) (Pre : List IVal → Prop) : Prop where
  spec : ∀ (K U G : List CEnt) (as Tx : List Nat) (vs : List IVal) (k : Bud) (m m₀ : MemoryState) (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ → SymIn S m₀ → vs.length = as.length →
    as.length = fl.length → (∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j]) →
    (∀ a ∈ as, a < 2 ^ 64) → (∀ a ∈ selF fl as, Held G Tx a) →
    CHeap K U m G (selT fl as ++ Tx) → CClosed G (selT fl as ++ Tx) → Fits G (selT fl as ++ Tx) (Bf vs + k) m → Pre vs →
    OkOrFail (call (sym (mangle (nameStr f))) (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ IVal.FirstClass w ∧ RetOK R K G Tx m₀ k w r

theorem CallSpecCB.toS [LimB] {S : List ByteArray} {R : RtCtx} {Pg : IProg} {f : Name} {fl : List Bool} {Bf : List IVal → Bud}
    {Pre : List IVal → Prop} (h : CallSpecCB R Pg call f fl Bf Pre) : CallSpecS S R Pg call f fl Bf Pre :=
  ⟨fun K U G as Tx vs k m m₀ D h1 h2 h3 _ => h.spec K U G as Tx vs k m m₀ D h1 h2 h3⟩

/-- **The specification of the code of the closures of `f`**, at its companion symbol, on an array of `n` words. -/
structure CloSpecT (L : LimB) (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (n : Nat) (Bf : List IVal → Bud)
    (Pre : List IVal → Prop) (S : List ByteArray := []) : Prop where
  spec : ∀ (K U G : List CEnt) (Ap : Pointer) (as Tx : List Nat) (vs : List IVal) (k : Bud) (m m₀ : MemoryState)
      (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ → SymIn S m₀ → vs.length = as.length → as.length = n →
    LiveHolds m Ap.address.toNat (8 * n) →
    (∀ i (hi : i < as.length), ∀ j < 8, m.byte (UInt64.ofNat (Ap.address.toNat + 8 * i + j)) =
      ⟨UInt8.ofNat (as[i] / 2 ^ (8 * j)), 0⟩) →
    (∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j]) →
    (∀ a ∈ as, a < 2 ^ 64) → CHeap K U m G (as ++ Tx) → CClosed G (as ++ Tx) →
    Fits G (as ++ Tx) (Bf vs + k) m → Pre vs →
    OkOrFail (call (R.cloSym f) #[.addr (.val Ap)] m)
      fun r => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ IVal.FirstClass w ∧ RetOK R K G Tx m₀ k w r

/-- **The specification of `pg_apply_1`**: the call returns. -/
structure ApplySpecT (L : LimB) (R : RtCtx) (Pg : IProg) (call : CallOracle) (Bf : IVal → IVal → Bud)
    (Pre : IVal → IVal → Prop) (S : List ByteArray := []) : Prop where
  spec : ∀ (K U G : List CEnt) (c x : Nat) (Tx : List Nat) (vc vx : IVal) (k : Bud) (m m₀ : MemoryState) (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ → SymIn S m₀ →
    RObj R m₀ vc c → RObj R m₀ vx x → c < 2 ^ 64 → x < 2 ^ 64 →
    CHeap K U m G (c :: x :: Tx) → CClosed G (c :: x :: Tx) → Fits G (c :: x :: Tx) (Bf vc vx + k) m → Pre vc vx →
    OkOrFail (call (sym "pg_apply_1") #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat x⟩)] m)
      fun r => ∃ w, (∃ n, applyVal Pg n vc [vx] = .ok w) ∧ IVal.FirstClass w ∧ RetOK R K G Tx m₀ k w r

/-- **The code of the closures from the declaration**: the oracle returns at the companion symbol of `f` what `cloLitN`
    returns. -/
theorem cloSpecT_of_callSpec (L : LimB) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) {R : RtCtx}
    {Pg : IProg} {f : Name} {n : Nat} {Bf : List IVal → Bud} {Pre : List IVal → Prop} {S : List ByteArray} (hn : 0 < n)
    (hw : ∀ (p q : Pointer) (m : MemoryState) (r : MemoryState × Array RuntimeValue),
      runFuncCFG T call 0 (cloLitN (mangle (nameStr f)) n) #[.addr (.val p)] m = .ok r → r.2 = #[.addr (.val q)] →
      call (R.cloSym f) #[.addr (.val p)] m = .ok r)
    (hcs : CallSpecS S R Pg call f (List.replicate n true) Bf Pre) : CloSpecT L R Pg call f n Bf Pre S := by
  refine ⟨fun K U G Ap as Tx vs k m m₀ D hv hinv hgl hsy hlv hlen hlive hbytes hrel has hch hcl hfit hpre => ?_⟩
  subst hlen
  have hsel : selT (List.replicate as.length true) as = as := selT_replicate' rfl
  have hD := (DFrame.depth [] m (m.depth + 1))
  obtain ⟨⟨m4, rs⟩, hr, w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext', hrw, hch', hcl', hb'⟩ :=
    hcs.spec K U G as Tx vs k _ m₀ D (hv.depth (m.depth + 1)) hinv hgl hsy hlv (by simp) hrel has
      (by rw [selF_replicate]; intro a ha; cases ha)
      (by rw [hsel]; exact hch.frame hD.base (by simp) (by simp)) (by rw [hsel]; exact hcl)
      (by rw [hsel]; exact hfit.frame hD (Nat.le_succ_of_le hfit.arena.depth)) hpre
  simp only at hr2 hv' hch' hb'
  subst hr2
  have hrun := cloLitN_run (call := call) hTp (mangle (nameStr f)) 0 m has hlive hbytes (hv.live_ne0 hinv hlive (by omega))
  rw [hr, Interp.bind_ok] at hrun
  have hP := DFrame.popFrame [] m4 m.depth
  exact ⟨_, hw Ap ⟨UInt64.ofNat p⟩ m _ (runFuncCFG_of 0 hrun) rfl, w, hcd, hfc, p, rfl, hplt, U', m₀'.popFrame m.depth, D', G',
    hv'.popFrame _, heapInv_popFrame hinv' _,
    hext'.ext hv' (fun e he => ⟨_, hch'.obj e he⟩) (extends_popFrame _ _), RObj_mono_ext (extends_popFrame _ _) w p hrw,
    hch'.frame hP.base (by simp) (by simp), hcl', hb'.frame hP hfit.arena.depth⟩

end PureVeir.Proof.RcRet.Tok
