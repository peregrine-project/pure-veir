module

public import PureVeir.Proof.Mpn.Bridge
public import PureVeir.Proof.SimProg

/-!
# An oracle that satisfies `KernelLink`

`linkOracle X B E` calls the code of the machine `X` with the stack pointer `E`: it puts the arguments
in the registers and VeIR's bytes at their addresses, runs the kernel, and stores the words of the
result array and `%rax`. It fails if the arguments are not words, if `E` leaves no room for the frame,
or if the machine has no run.

* `linkOracle_link`: it satisfies `KernelLink`, for every machine whose states can be built from
  registers and a memory (`Builds`). So the assumptions of `KernelLink` are consistent.
* `linkOracle_add_returns`, …: with room for the frame it returns on every memory that meets the
  precondition of the kernel. So `KernelLink` is not met by failure only.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.X86

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof

variable {σ : Type}

/-- States of `X` can be built from registers and a memory. -/
structure Builds (X : Machine σ) where
  state : (String → BitVec 64) → AMem → σ
  regs : ∀ r am, X.regs (state r am) = r
  mem : ∀ r am, X.mem (state r am) = am

/-- The registers at a call: the arguments, and the stack pointer `E`. -/
def entryRegs (E : BitVec 64) (ws : List (BitVec 64)) : String → BitVec 64 := fun R =>
  if R = "%rdi" then ws.getD 0 0 else if R = "%rsi" then ws.getD 1 0
  else if R = "%rdx" then ws.getD 2 0 else if R = "%rcx" then ws.getD 3 0
  else if R = "%r8" then ws.getD 4 0 else if R = "%rsp" then E else 0

/-- VeIR's bytes, each at its own address. -/
def memOf (m : MemoryState) : AMem := fun x => (m.byte (UInt64.ofBitVec x)).value.toBitVec

theorem represents_memOf (m : MemoryState) : Represents m (memOf m) := fun _ _ _ => rfl

def linkEntry {X : Machine σ} (B : Builds X) (E : BitVec 64) (m : MemoryState)
    (ws : List (BitVec 64)) : σ := B.state (entryRegs E ws) (memOf m)

/-- `r` is a result of the kernel with symbol `s`. -/
def LinkStep (X : Machine σ) (B : Builds X) (E : BitVec 64) (s : ByteArray) (a : Array RuntimeValue)
    (m : MemoryState) (r : MemoryState × Array RuntimeValue) : Prop :=
  ∃ n ∈ kernelNames, s = sym n ∧ ∃ ws s', argVals a = some ws ∧ Room E m ∧
    X.run n (linkEntry B E m ws) s' ∧
    storeRet m (ws.getD 0 0).toNat (outList (X.mem s') (ws.getD 0 0) (outWords n ws))
      (.int 64 (.val (X.regs s' "%rax"))) = .ok r

open Classical in
/-- The kernels as runs of the machine `X`. -/
noncomputable def linkOracle (X : Machine σ) (B : Builds X) (E : BitVec 64) : CallOracle :=
  fun s a m => if h : ∃ r, LinkStep X B E s a m r then .ok h.choose else .fail none

variable {X : Machine σ} (B : Builds X) (E : BitVec 64)

theorem linkOracle_step {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h : linkOracle X B E s a m = .ok r) :
    LinkStep X B E s a m r := by
  unfold linkOracle at h
  split at h
  · rename_i hx; cases h; exact hx.choose_spec
  · cases h

/-- **The assumptions of `KernelLink` are satisfiable**, by calls of the code itself. -/
noncomputable def linkOracle_link : KernelLink X (linkOracle X B E) where
  entry := linkEntry B E
  args m ws i r w hr hw := by
    rw [linkEntry, B.regs]
    have hd : ws.getD i 0 = w := by rw [List.getD_eq_getElem?_getD, hw]; rfl
    match i with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [argRegs, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hr
      subst hr; exact hd
    | i + 5 => simp [argRegs] at hr
  mem m ws _ := by rw [linkEntry, B.mem]; exact represents_memOf m
  call n hn a m r h := by
    obtain ⟨n', hn', e, ws, s', h1, h2, h3, h4⟩ := linkOracle_step B E h
    cases sym_inj e
    exact ⟨ws, s', h1, by rw [linkEntry, B.regs]; exact h2, h3, h4⟩
  noUB n _ a m e h := by
    unfold linkOracle at h
    split at h <;> cases h

/-! ## It returns -/

theorem linkOracle_returns {n : String} (hn : n ∈ kernelNames) {a : Array RuntimeValue}
    {ws : List (BitVec 64)} (hws : argVals a = some ws) {m : MemoryState} (hroom : Room E m)
    (hinv : HeapInv m) (hl : LiveHolds m (ws.getD 0 0).toNat (8 * outWords n ws))
    (hrun : ∃ s', X.run n (linkEntry B E m ws) s') :
    ∃ r, linkOracle X B E (sym n) a m = .ok r := by
  obtain ⟨s', hs⟩ := hrun
  obtain ⟨m', h1, -⟩ := storeRet_ok (.int 64 (.val (X.regs s' "%rax"))) hinv
    (outList_limbs (X.mem s') (ws.getD 0 0) (outWords n ws)) (by rw [outList_length]; exact hl)
  have h : ∃ r, LinkStep X B E (sym n) a m r := ⟨_, n, hn, rfl, ws, s', hws, hroom, hs, h1⟩
  exact ⟨h.choose, by unfold linkOracle; rw [dite_eq_left h]⟩

/-- The kernels `(rp, ap, bp, n)` that write `n` words. -/
theorem linkOracle_linear {name : String} (hn : name ∈ kernelNames)
    (ho : ∀ ws, outWords name ws = (ws.getD 3 0).toNat) {F : Nat} (hF : F ≤ 152)
    {P : σ → Nat → σ → Prop}
    (hb : ∀ (s : σ) (n : Nat), X.regs s "%rcx" = BitVec.ofNat 64 n →
      ArgLayout F (X.regs s "%rsp") (X.regs s "%rdi") (X.regs s "%rsi") (X.regs s "%rdx") n →
      ∃ s', X.run name s s' ∧ P s n s')
    {m : MemoryState} (hroom : Room E m) {rp ap bp n : Nat} {as bs : List Nat}
    (h : LinearPre m rp ap bp as bs n) :
    ∃ r, linkOracle X B E (sym name) (args3 rp ap bp n) m = .ok r := by
  obtain ⟨h1, h2, h3⟩ := h.lts
  refine linkOracle_returns B E hn (argVals_args3 n (show rp < 2 ^ 64 by omega)
    (show ap < 2 ^ 64 by omega) (show bp < 2 ^ 64 by omega)) hroom h.inv ?_ ?_
  · rw [ho]
    simp only [List.getD_cons_zero, List.getD_cons_succ, word_toNat (show rp < 2 ^ 64 by omega),
      word_toNat (show n < 2 ^ 64 by omega)]
    exact h.r
  · obtain ⟨s', hs, -⟩ := hb (linkEntry B E m [BitVec.ofNat 64 rp, BitVec.ofNat 64 ap,
      BitVec.ofNat 64 bp, BitVec.ofNat 64 n]) n (by rw [linkEntry, B.regs]; rfl)
      (by rw [linkEntry, B.regs]; exact h.layout hroom hF)
    exact ⟨s', hs⟩

variable (hB : KernelBytes X) {m : MemoryState} (hroom : Room E m)
include hB hroom

theorem linkOracle_add_returns {rp ap bp n : Nat} {as bs : List Nat}
    (h : LinearPre m rp ap bp as bs n) :
    ∃ r, linkOracle X B E (sym addName) (args3 rp ap bp n) m = .ok r :=
  linkOracle_linear B E (by decide) (fun _ => rfl) (by decide) hB.add hroom h

theorem linkOracle_sub_returns {rp ap bp n : Nat} {as bs : List Nat}
    (h : LinearPre m rp ap bp as bs n) :
    ∃ r, linkOracle X B E (sym subName) (args3 rp ap bp n) m = .ok r :=
  linkOracle_linear B E (by decide) (fun _ => rfl) (by decide) hB.sub hroom h

theorem linkOracle_and_returns {rp ap bp n : Nat} {as bs : List Nat}
    (h : LinearPre m rp ap bp as bs n) :
    ∃ r, linkOracle X B E (sym andName) (args3 rp ap bp n) m = .ok r :=
  linkOracle_linear B E (by decide) (fun _ => rfl) (by decide) hB.and hroom h

theorem linkOracle_ior_returns {rp ap bp n : Nat} {as bs : List Nat}
    (h : LinearPre m rp ap bp as bs n) :
    ∃ r, linkOracle X B E (sym iorName) (args3 rp ap bp n) m = .ok r :=
  linkOracle_linear B E (by decide) (fun _ => rfl) (by decide) hB.ior hroom h

theorem linkOracle_xor_returns {rp ap bp n : Nat} {as bs : List Nat}
    (h : LinearPre m rp ap bp as bs n) :
    ∃ r, linkOracle X B E (sym xorName) (args3 rp ap bp n) m = .ok r :=
  linkOracle_linear B E (by decide) (fun _ => rfl) (by decide) hB.xor hroom h

theorem linkOracle_mul_returns {rp up vp : Nat} {us vs : List Nat} (h : MulPre m rp up vp us vs) :
    ∃ r, linkOracle X B E (sym mulName) (mulArgs rp up vp us.length vs.length) m = .ok r := by
  have h1 := h.r.1.lt
  have hlive := h.r.1
  rw [List.length_replicate] at h1 hlive
  have h2 := h.u.1.lt
  have h3 := h.v.1.lt
  refine linkOracle_returns B E (by decide) (argVals_mul us.length vs.length
    (show rp < 2 ^ 64 by omega) (show up < 2 ^ 64 by omega) (show vp < 2 ^ 64 by omega)) hroom
    h.inv ?_ ?_
  · simp only [outWords, ite_true, List.getD_cons_zero, List.getD_cons_succ,
      word_toNat (show rp < 2 ^ 64 by omega), word_toNat (show us.length < 2 ^ 64 by omega),
      word_toNat (show vs.length < 2 ^ 64 by omega)]
    exact hlive
  · obtain ⟨s', hs, -⟩ := hB.mul (linkEntry B E m [BitVec.ofNat 64 rp, BitVec.ofNat 64 up,
      BitVec.ofNat 64 vp, BitVec.ofNat 64 us.length, BitVec.ofNat 64 vs.length]) us.length vs.length
      (by rw [linkEntry, B.regs]; rfl) (by rw [linkEntry, B.regs]; rfl)
      (by rw [linkEntry, B.regs]; exact h.layout hroom)
      (fun i hi => by
        rw [linkEntry, B.regs, B.mem]
        refine ((represents_memOf m).word h.r (by rw [List.length_replicate]; omega)).trans ?_
        rw [List.getElem_replicate]; rfl)
    exact ⟨s', hs⟩

theorem linkOracle_cmp_returns {rp ap bp n : Nat} {as bs : List Nat}
    (h : CmpPre m rp ap bp as bs n) :
    ∃ r, linkOracle X B E (sym cmpName) (args3 rp ap bp n) m = .ok r := by
  have h1 := h.r.1.lt
  have h2 := h.a.1.lt
  have h3 := h.b.1.lt
  rw [h.la] at h2
  refine linkOracle_returns B E (by decide) (argVals_args3 n (show rp < 2 ^ 64 by omega)
    (show ap < 2 ^ 64 by omega) (show bp < 2 ^ 64 by omega)) hroom h.inv ?_ ?_
  · simp only [List.getD_cons_zero, word_toNat (show rp < 2 ^ 64 by omega)]
    exact h.r.1
  · obtain ⟨s', hs, -⟩ := hB.cmp (linkEntry B E m [BitVec.ofNat 64 rp, BitVec.ofNat 64 ap,
      BitVec.ofNat 64 bp, BitVec.ofNat 64 n]) n (by rw [linkEntry, B.regs]; rfl)
      (by rw [linkEntry, B.regs, B.mem]; exact (represents_memOf m).word h.r (by simp))
      (by rw [linkEntry, B.regs]; exact h.sep hroom)
    exact ⟨s', hs⟩

theorem linkOracle_shift_returns {rp up : Nat} {us : List Nat} {sh lo : Nat}
    (h : ShiftPre m rp up us sh lo) :
    ∃ r, linkOracle X B E (sym shiftName) (shiftArgs rp up us.length sh) m = .ok r := by
  have h1 := h.r.lt
  have h2 := h.u.1.lt
  have h3 := h.sh64
  have hlo : lo < 2 ^ 64 := h.r0.2.1 lo (by simp)
  have es : (BitVec.ofNat 64 sh).toNat = sh := word_toNat (by omega)
  refine linkOracle_returns B E (by decide) (argVals_shift us.length sh (show rp < 2 ^ 64 by omega)
    (show up < 2 ^ 64 by omega)) hroom h.inv ?_ ?_
  · simp only [outWords, show (shiftName = mulName) = False from by decide, ite_false, ite_true,
      List.getD_cons_zero, List.getD_cons_succ, word_toNat (show rp < 2 ^ 64 by omega),
      word_toNat (show us.length < 2 ^ 64 by omega)]
    exact h.r
  · have e0 : (wordsOf (memOf m) (BitVec.ofNat 64 rp) 0).toNat = lo := by
      rw [(represents_memOf m).word h.r0 (by simp), word_toNat (by simpa using hlo)]; rfl
    obtain ⟨s', hs, -⟩ := hB.shift (linkEntry B E m [BitVec.ofNat 64 rp, BitVec.ofNat 64 up,
      BitVec.ofNat 64 us.length, BitVec.ofNat 64 sh]) us.length (by rw [linkEntry, B.regs]; rfl)
      (by rw [linkEntry, B.regs]
          show 0 < (BitVec.ofNat 64 sh).toNat ∧ (BitVec.ofNat 64 sh).toNat < 64
          rw [es]; exact ⟨h.sh0, h3⟩)
      (by rw [linkEntry, B.regs, B.mem]
          show (wordsOf (memOf m) (BitVec.ofNat 64 rp) 0).toNat < 2 ^ (BitVec.ofNat 64 sh).toNat
          rw [es, e0]; exact h.lo_lt)
      (by rw [linkEntry, B.regs]; exact h.sep hroom)
    exact ⟨s', hs⟩

end PureVeir.Proof.Mpn.X86
