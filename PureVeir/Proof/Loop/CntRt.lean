module

public import PureVeir.Proof.Loop.Sim
public import PureVeir.Proof.RcNumRt.Runtime
public import PureVeir.Proof.Mpn.Link
import all Veir.Interpreter.Memory

/-!
# The number runtime with counts keeps the relation of the memories

The arithmetic kernels are known by their contracts `KernelRuns` only: on good arguments they fail or write the
result. So two runs of one kernel from related memories need not be related. `idealK` is the kernel that computes
the result on good arguments and has undefined behaviour elsewhere. It meets the contracts, and every kernel that
meets them keeps the relation with it (`kernel_resp`): the run with calls uses `idealK`, the run with loops the
kernels of the module.

The value that the multiplication, the shift and the bit operations return is not specified. The runtime binds it to
the register `kv` and never reads it (`kvFns`), so the registers of the two runs agree but for `kv`.

`cntRuntime_resp`: every function of the runtime keeps the relation.
-/

@[expose] public section

namespace PureVeir.Proof.Loop

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof
open PureVeir.Proof.Mpn PureVeir.Proof.Mpn.Cnt

variable {T : MTy → TypeAttr} {φ : Nat → Nat} {m₁ m₂ : MemoryState}

/-! ## Facts of the second memory that hold in the first -/

theorem MR.get_inv (h : MR φ m₁ m₂) {i : Nat} {o' : MemoryObject} (hi : m₂.objects[i]? = some o') :
    ∃ o, m₁.objects[i]? = some o ∧ o'.base = o.base ∧ o'.size = o.size ∧ o'.live = o.live ∧
      (o.live = true → o'.frame = o.frame.map φ) := by
  obtain ⟨F, hb, h2⟩ := h.ex
  rw [hb.objects, rf_get] at hi
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hi
  exact ⟨o, ho, rfl, rfl, rfl, fun hl => h2 i o ho hl⟩

theorem MR.get (h : MR φ m₁ m₂) {i : Nat} {o : MemoryObject} (hi : m₁.objects[i]? = some o) :
    ∃ o', m₂.objects[i]? = some o' ∧ o'.base = o.base ∧ o'.size = o.size ∧ o'.live = o.live ∧
      (o.live = true → o'.frame = o.frame.map φ) := by
  obtain ⟨F, hb, h2⟩ := h.ex
  exact ⟨reO (F i) o, by rw [hb.objects, rf_get, hi]; rfl, rfl, rfl, rfl, fun hl => h2 i o hi hl⟩

theorem MR.liveHolds (h : MR φ m₁ m₂) {a n : Nat} (hl : LiveHolds m₂ a n) : LiveHolds m₁ a n := by
  obtain ⟨o', ho', h1, h2, h3, h4⟩ := hl
  obtain ⟨i, hi⟩ := Array.getElem?_of_mem ho'
  obtain ⟨o, ho, e1, e2, e3, -⟩ := h.get_inv hi
  exact ⟨o, Array.mem_of_getElem? ho, by rw [← e3]; exact h1, by rw [← e1]; exact h2,
    by rw [← e1, ← e2]; exact h3, by rw [← e1, ← e2]; exact h4⟩

theorem MR.wordsAt (h : MR φ m₁ m₂) {a : Nat} {ws : List Nat} (hw : Mpn.WordsAt m₂ a ws) :
    Mpn.WordsAt m₁ a ws :=
  ⟨h.liveHolds hw.1, hw.2.1, fun k hk j hj => by rw [← h.byte]; exact hw.2.2 k hk j hj⟩

theorem MR.heapInv (h : MR φ m₁ m₂) (hi : HeapInv m₂) : HeapInv m₁ := by
  refine ⟨fun s i hs => ?_, fun o ho => ?_⟩
  · obtain ⟨F, hb, -⟩ := h.ex
    have hg : m₂.globals = m₁.globals := hb.globals
    rw [← h.size]; exact hi.1 s i (by rw [hg]; exact hs)
  · obtain ⟨i, h1⟩ := Array.getElem?_of_mem ho
    obtain ⟨o', h2, e1, e2, -⟩ := h.get h1
    have := hi.2 o' (Array.mem_of_getElem? h2)
    rwa [e1, e2] at this

theorem MR.nla₂ (hφ : SMono φ) (h : MR φ m₁ m₂) : NLA m₂ := by
  intro o' ho' k hk hlt
  obtain ⟨i, hi⟩ := Array.getElem?_of_mem ho'
  obtain ⟨o, ho, -, -, e3, e4⟩ := h.get_inv hi
  rw [e3]
  cases hl : o.live with
  | false => rfl
  | true =>
    rw [e4 hl] at hk
    obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.1 hk
    rw [h.depth] at hlt
    have h1 : m₁.depth < k' := by
      rcases Nat.lt_trichotomy m₁.depth k' with h1 | h1 | h1
      · exact h1
      · subst h1; omega
      · have := hφ _ _ h1; omega
    rw [h.nla o (Array.mem_of_getElem? ho) k' hk' h1] at hl; cases hl

/-- The same words written at the same place. -/
theorem MR.writes {j a len : Nat} {ws : List Nat} {r₁ r₂ : MemoryState} (h : MR φ m₁ m₂)
    (w₁ : Writes m₁ r₁ a len) (w₂ : Writes m₂ r₂ a len) (x₁ : Mpn.WordsAt r₁ a ws) (x₂ : Mpn.WordsAt r₂ a ws)
    (hl : ws.length * 8 = len) : Res φ j m₁ r₁ r₂ := by
  refine ⟨?_, w₁.depth, .of_objects w₁.objects⟩
  have hby := h.byte
  obtain ⟨F, hb, h2⟩ := h.ex
  refine ⟨⟨F, ⟨fun b => ?_, ?_, ?_, ?_, ?_⟩, fun i o h3 h4 => h2 i o (w₁.objects ▸ h3) h4⟩,
    h.nla.of_objects w₁.objects w₁.depth⟩
  · show r₂.byte b = r₁.byte b
    have hb' : b = UInt64.ofNat b.toNat := by simp
    have hlt : b.toNat < 2 ^ 64 := b.toNat_lt
    rw [hb']
    by_cases hin : a ≤ b.toNat ∧ b.toNat < a + len
    · exact x₁.byte_eq x₂ ⟨hin.1, by omega⟩
    · rw [w₁.bytes _ hlt (by omega), w₂.bytes _ hlt (by omega)]; exact hby _
  · rw [w₂.objects, hb.objects]; simp only [rf, w₁.objects]
  · rw [w₂.globals, hb.globals]; exact w₁.globals.symm
  · rw [w₂.heapLimit, hb.heapLimit]; exact w₁.heapLimit.symm
  · rw [w₂.depth, hb.depth, w₁.depth]; rfl

/-! ## The kernels -/

/-- The relation without the values returned. -/
def RespK (g₁ g₂ : Ext) : Prop :=
  ∀ φ, SMono φ → ∀ a m₁ m₂, MR φ m₁ m₂ →
    Ref (fun r₁ r₂ => r₁.2.size = r₂.2.size ∧ Res φ m₁.depth m₁ r₁.1 r₂.1) (g₁ a m₁) (g₂ a m₂)

theorem Resp.weak {g₁ g₂ : Ext} (h : Resp g₁ g₂) : RespK g₁ g₂ := fun φ hφ a m₁ m₂ hm =>
  (h φ hφ a m₁ m₂ hm).mono fun _ _ hr => ⟨by rw [hr.1], hr.2⟩

open Classical in
/-- `f` where `P` holds, undefined behaviour elsewhere. -/
noncomputable def idealExt (P : Array RuntimeValue → MemoryState → Prop) (f : Ext) : Ext := fun a m =>
  if P a m then f a m else .ub none

theorem idealExt_pos {P : Array RuntimeValue → MemoryState → Prop} {f : Ext} {a : Array RuntimeValue}
    {m : MemoryState} (h : P a m) : idealExt P f a m = f a m := by unfold idealExt; rw [ite_eq_left h]

/-- Good arguments of the kernels on two arrays of one length. -/
def LinP (a : Array RuntimeValue) (m : MemoryState) : Prop :=
  ∃ rp ap bp as bs n, a = args3 rp ap bp n ∧ LinearPre m rp ap bp as bs n
/-- Good arguments of the multiplication. -/
def MulP (a : Array RuntimeValue) (m : MemoryState) : Prop :=
  ∃ rp up vp us vs, a = mulArgs rp up vp us.length vs.length ∧ MulPre m rp up vp us vs
/-- Good arguments of the shift. -/
def ShiftP (a : Array RuntimeValue) (m : MemoryState) : Prop :=
  ∃ rp up us sh lo, a = shiftArgs rp up us.length sh ∧ ShiftPre m rp up us sh lo

/-- The names of the kernels on two arrays of one length. -/
def linNames : List String := [addName, subName, andName, iorName, xorName]

/-- **The ideal kernels.** -/
noncomputable def idealK : CallOracle := fun s =>
  if s ∈ linNames.map sym then idealExt LinP (kernelOracle s)
  else if s = sym mulName then idealExt MulP (kernelOracle s)
  else if s = sym shiftName then idealExt ShiftP (kernelOracle s)
  else fun _ _ => .ub none

theorem idealK_lin {n : String} (h : n ∈ linNames) : idealK (sym n) = idealExt LinP (kernelOracle (sym n)) := by
  unfold idealK; rw [ite_eq_left (List.mem_map.2 ⟨n, h, rfl⟩)]

theorem not_lin {n : String} (h : n ∉ linNames) : sym n ∉ linNames.map sym := fun hm => by
  obtain ⟨k, hk, e⟩ := List.mem_map.1 hm
  exact h (sym_inj e ▸ hk)

theorem idealK_mul : idealK (sym mulName) = idealExt MulP (kernelOracle (sym mulName)) := by
  unfold idealK; rw [ite_eq_right (not_lin (by decide)), ite_eq_left rfl]

theorem idealK_shift : idealK (sym shiftName) = idealExt ShiftP (kernelOracle (sym shiftName)) := by
  unfold idealK; rw [ite_eq_right (not_lin (by decide)), ite_eq_right (sym_ne (by decide)), ite_eq_left rfl]

/-- **The ideal kernels meet the contracts.** -/
theorem idealK_runs : KernelRuns idealK := by
  have h := kernelOracle_models.runs
  have lin : ∀ {m rp ap bp as bs n f}, LinearPre m rp ap bp as bs n →
      idealExt LinP f (args3 rp ap bp n) m = f (args3 rp ap bp n) m := fun hp =>
    idealExt_pos ⟨_, _, _, _, _, _, rfl, hp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [idealK_lin (by decide)]; intro m rp ap bp as bs n hp; rw [lin hp]; exact h.add m rp ap bp as bs n hp
  · rw [idealK_lin (by decide)]; intro m rp ap bp as bs n hp; rw [lin hp]; exact h.sub m rp ap bp as bs n hp
  · rw [idealK_mul]; intro m rp up vp us vs hp
    rw [idealExt_pos ⟨_, _, _, _, _, rfl, hp⟩]; exact h.mul m rp up vp us vs hp
  · rw [idealK_lin (by decide)]; intro m rp ap bp as bs n hp; rw [lin hp]; exact h.and m rp ap bp as bs n hp
  · rw [idealK_lin (by decide)]; intro m rp ap bp as bs n hp; rw [lin hp]; exact h.ior m rp ap bp as bs n hp
  · rw [idealK_lin (by decide)]; intro m rp ap bp as bs n hp; rw [lin hp]; exact h.xor m rp ap bp as bs n hp
  · rw [idealK_shift]; intro m rp up us sh lo hp
    rw [idealExt_pos ⟨_, _, _, _, _, rfl, hp⟩]; exact h.shift m rp up us sh lo hp

theorem okOrFail_of_ok {α : Type} {x : Interp α} {r : α} {Q : α → Prop} (h : OkOrFail x Q) (hr : x = .ok r) :
    Q r := by
  subst hr
  rcases h with ⟨e, he⟩ | ⟨r', he, hq⟩
  · cases he
  · cases he; exact hq

theorem LinearPre.mr (h : MR φ m₁ m₂) {rp ap bp n : Nat} {as bs : List Nat}
    (hp : LinearPre m₂ rp ap bp as bs n) : LinearPre m₁ rp ap bp as bs n :=
  ⟨h.heapInv hp.inv, hp.la, hp.lb, h.wordsAt hp.a, h.wordsAt hp.b, h.liveHolds hp.r, hp.oa, hp.ob⟩

/-- The addition and the subtraction: the carry is returned. -/
theorem lin_resp {K : List Nat → List Nat → List Nat × Nat} {f₁ f₂ : Ext} (h1 : LinRun K f₁) (h2 : LinRun K f₂)
    (hok : ∀ m rp ap bp as bs n, LinearPre m rp ap bp as bs n → ∃ r, f₂ (args3 rp ap bp n) m = .ok r)
    (hK : ∀ as bs, (K as bs).1.length = as.length) : Resp f₁ (idealExt LinP f₂) := by
  intro φ _ a m₁ m₂ h
  by_cases hP : LinP a m₂
  · rw [idealExt_pos hP]
    obtain ⟨rp, ap, bp, as, bs, n, rfl, hp⟩ := hP
    obtain ⟨r₂, e₂⟩ := hok _ _ _ _ _ _ _ hp
    obtain ⟨b1, b2, b3⟩ := okOrFail_of_ok (h2 _ _ _ _ _ _ _ hp) e₂
    rcases h1 _ _ _ _ _ _ _ (LinearPre.mr h hp) with ⟨e, he⟩ | ⟨r₁, e₁, a1, a2, a3⟩
    · rw [he]; exact .fail
    · rw [e₁, e₂]
      exact .ok ⟨a1.trans b1.symm, h.writes a2 b2 a3 b3 (by rw [hK, hp.la]; omega)⟩
  · unfold idealExt; rw [ite_eq_right hP]; exact .ub

theorem bit_resp {op : Nat → Nat → Nat} {f₁ f₂ : Ext} (h1 : BitRun op f₁) (h2 : BitModel op f₂) :
    RespK f₁ (idealExt LinP f₂) := by
  intro φ _ a m₁ m₂ h
  by_cases hP : LinP a m₂
  · rw [idealExt_pos hP]
    obtain ⟨rp, ap, bp, as, bs, n, rfl, hp⟩ := hP
    obtain ⟨m', rv, e₂, b2, b3⟩ := h2 _ _ _ _ _ _ _ hp
    rcases h1 _ _ _ _ _ _ _ (LinearPre.mr h hp) with ⟨e, he⟩ | ⟨r₁, e₁, rv', a1, a2, a3⟩
    · rw [he]; exact .fail
    · rw [e₁, e₂]
      exact .ok ⟨by rw [a1]; rfl, h.writes a2 b2 a3 b3 (by simp [hp.la, hp.lb]; omega)⟩
  · unfold idealExt; rw [ite_eq_right hP]; exact .ub

theorem mul_resp {f₁ f₂ : Ext} (h1 : MulRun f₁) (h2 : MulModel f₂) : RespK f₁ (idealExt MulP f₂) := by
  intro φ _ a m₁ m₂ h
  by_cases hP : MulP a m₂
  · rw [idealExt_pos hP]
    obtain ⟨rp, up, vp, us, vs, rfl, hp⟩ := hP
    obtain ⟨m', ps, rv, e₂, -⟩ := h2 _ _ _ _ _ _ hp
    obtain ⟨rv₂, b1, b2, b3⟩ := okOrFail_of_ok (h2.run _ _ _ _ _ _ hp) e₂
    have hp₁ : MulPre m₁ rp up vp us vs :=
      ⟨h.heapInv hp.inv, h.wordsAt hp.u, h.wordsAt hp.v, h.wordsAt hp.r, hp.ou, hp.ov⟩
    rcases h1 _ _ _ _ _ _ hp₁ with ⟨e, he⟩ | ⟨r₁, e₁, rv', a1, a2, a3⟩
    · rw [he]; exact .fail
    · rw [e₁, e₂]
      exact .ok ⟨by rw [a1]; rfl, h.writes a2 b2 a3 b3 (by simp [kMul, toWords_length]; omega)⟩
  · unfold idealExt; rw [ite_eq_right hP]; exact .ub

theorem shift_resp {f₁ f₂ : Ext} (h1 : ShiftRun f₁) (h2 : ShiftModel f₂) : RespK f₁ (idealExt ShiftP f₂) := by
  intro φ _ a m₁ m₂ h
  by_cases hP : ShiftP a m₂
  · rw [idealExt_pos hP]
    obtain ⟨rp, up, us, sh, lo, rfl, hp⟩ := hP
    obtain ⟨m', rs, rv, e₂, -⟩ := h2 _ _ _ _ _ _ hp
    obtain ⟨rv₂, b1, b2, b3⟩ := okOrFail_of_ok (h2.run _ _ _ _ _ _ hp) e₂
    have hp₁ : ShiftPre m₁ rp up us sh lo :=
      ⟨h.heapInv hp.inv, h.wordsAt hp.u, h.liveHolds hp.r, h.wordsAt hp.r0, hp.sh0, hp.sh64, hp.lo_lt, hp.ou⟩
    rcases h1 _ _ _ _ _ _ hp₁ with ⟨e, he⟩ | ⟨r₁, e₁, rv', a1, a2, a3⟩
    · rw [he]; exact .fail
    · rw [e₁, e₂]
      exact .ok ⟨by rw [a1]; rfl, h.writes a2 b2 a3 b3 (by simp [kShl, toWords_length]; omega)⟩
  · unfold idealExt; rw [ite_eq_right hP]; exact .ub

/-- The kernels whose value is not specified. -/
def weakNames : List String := [mulName, andName, iorName, xorName, shiftName]

/-- The oracles keep the relation, at `weakNames` without the values returned. -/
def RespW (c₁ c₂ : CallOracle) : Prop :=
  ∀ s, RespK (c₁ s) (c₂ s) ∧ (s ∉ weakNames.map sym → Resp (c₁ s) (c₂ s))

theorem RespW.of {c₁ c₂ : CallOracle} {s : ByteArray} (h : Resp (c₁ s) (c₂ s)) :
    RespK (c₁ s) (c₂ s) ∧ (s ∉ weakNames.map sym → Resp (c₁ s) (c₂ s)) := ⟨h.weak, fun _ => h⟩

/-- **Kernels that meet the contracts keep the relation with the ideal ones.** -/
theorem kernel_resp {K : CallOracle} (hK : KernelRuns K) : RespW K idealK := by
  have hM := kernelOracle_models
  have weak : ∀ {n : String}, n ∈ weakNames → RespK (K (sym n)) (idealK (sym n)) →
      RespK (K (sym n)) (idealK (sym n)) ∧ (sym n ∉ weakNames.map sym → Resp (K (sym n)) (idealK (sym n))) :=
    fun hn h => ⟨h, fun hc => absurd (List.mem_map.2 ⟨_, hn, rfl⟩) hc⟩
  intro s
  by_cases h1 : s = sym addName
  · subst h1; refine RespW.of ?_; rw [idealK_lin (by decide)]
    exact lin_resp hK.add hM.add.lin (fun _ _ _ _ _ _ _ hp => ⟨_, (hM.add.run hp).choose_spec.1⟩)
      fun _ _ => toWords_length _ _
  by_cases h2 : s = sym subName
  · subst h2; refine RespW.of ?_; rw [idealK_lin (by decide)]
    exact lin_resp hK.sub hM.sub.lin (fun _ _ _ _ _ _ _ hp => ⟨_, (hM.sub.run hp).choose_spec.1⟩)
      fun _ _ => toWords_length _ _
  by_cases h3 : s = sym mulName
  · subst h3; refine weak (by decide) ?_; rw [idealK_mul]; exact mul_resp hK.mul hM.mul
  by_cases h4 : s = sym andName
  · subst h4; refine weak (by decide) ?_; rw [idealK_lin (by decide)]; exact bit_resp hK.and hM.and
  by_cases h5 : s = sym iorName
  · subst h5; refine weak (by decide) ?_; rw [idealK_lin (by decide)]; exact bit_resp hK.ior hM.ior
  by_cases h6 : s = sym xorName
  · subst h6; refine weak (by decide) ?_; rw [idealK_lin (by decide)]; exact bit_resp hK.xor hM.xor
  by_cases h7 : s = sym shiftName
  · subst h7; refine weak (by decide) ?_; rw [idealK_shift]; exact shift_resp hK.shift hM.shift
  · have e : idealK s = fun _ _ => .ub none := by
      unfold idealK
      rw [ite_eq_right (by simp [linNames, h1, h2, h4, h5, h6]), ite_eq_right h3, ite_eq_right h7]
    refine RespW.of ?_
    rw [e]; exact fun _ _ _ _ _ _ => .ub

/-! ## Functions that do not read `kv` -/

/-- A call that may bind an unspecified value binds `kv`; there is no indirect call. -/
def kvCall : MOp → Bool
  | .const .. => true
  | .binop .. => true
  | .icmp .. => true
  | .cast .. => true
  | .gep .. => true
  | .gepDyn .. => true
  | .load .. => true
  | .store .. => true
  | .call r _ f _ => r == "kv" || !weakNames.contains f
  | .callInd .. => false
  | .addressof .. => true
  | .alloca .. => true
  | .memcpy .. => true

/-- `kv` is not read. -/
def kvOp (o : MOp) : Bool := kvCall o && !(opReads o).contains "kv"

/-- `kv` is not read in the function. -/
def kvFn (f : MFunc) : Bool :=
  f.blocks.all fun b => b.ops.toList.all kvOp && !(termReads b.term).contains "kv"

variable {c₁ c₂ : CallOracle}

/-- The registers agree but for `kv`. -/
def Akv (r₁ r₂ : Regs) : Prop := ∀ s, s ≠ "kv" → r₁ s = r₂ s

/-- `c` that fails at `weakNames`. -/
def strong (c : CallOracle) : CallOracle := fun s =>
  if s ∈ weakNames.map sym then fun _ _ => .fail none else c s

theorem strong_resp (h : RespW c₁ c₂) : RespO (strong c₁) c₂ := by
  intro s
  unfold strong
  split
  · exact fun _ _ _ _ _ _ => .fail
  · rename_i hs; exact (h s).2 hs

theorem execOp_kv (hc : RespW c₁ c₂) (hφ : SMono φ) (h : MR φ m₁ m₂) {r₁ r₂ : Regs} (hr : Akv r₁ r₂) (o : MOp)
    (ho : kvOp o = true) {j : Nat} (hj : j < m₁.depth) :
    Ref (fun a b => Akv a.1 b.1 ∧ Res φ j m₁ a.2 b.2) (execOp T c₁ o (r₁, m₁)) (execOp T c₂ o (r₂, m₂)) := by
  simp only [kvOp, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at ho
  obtain ⟨ho, hrd⟩ := ho
  have key : execOp T c₁ o (r₁, m₁) = execOp T (strong c₁) o (r₁, m₁) →
      Ref (fun a b => Akv a.1 b.1 ∧ Res φ j m₁ a.2 b.2) (execOp T c₁ o (r₁, m₁)) (execOp T c₂ o (r₂, m₂)) := by
    intro e
    rw [e]
    exact (execOp_sim (strong_resp hc) hφ h (P := fun s => s ≠ "kv") hr o (fun s hs he => hrd (he ▸ hs))
      (Nat.le_of_lt hj) (fun _ => hj)).mono fun a b hab => ⟨fun s hs => hab.1 s (.inl hs), hab.2⟩
  cases o with
  | const _ ty _ => exact key (by cases ty <;> rfl)
  | binop _ _ ty _ _ => exact key (by cases ty <;> rfl)
  | icmp _ _ ty _ _ => exact key (by cases ty <;> rfl)
  | cast => exact key rfl
  | gep => exact key rfl
  | gepDyn => exact key rfl
  | load => exact key rfl
  | store => exact key rfl
  | callInd => cases ho
  | addressof => exact key rfl
  | alloca => exact key rfl
  | memcpy => exact key rfl
  | call r ty f args =>
    by_cases hw : f ∈ weakNames
    · obtain rfl : r = "kv" := by simpa [kvCall, hw] using ho
      have hrd' : ∀ a ∈ args, r₁ a.1 = r₂ a.1 := fun a ha =>
        hr _ fun he => hrd (by rw [← he]; exact List.mem_map.2 ⟨a, ha, rfl⟩)
      simp only [execOp, mapM_regs_congr args hrd']
      split
      · rename_i vs _
        refine Ref.bind ((hc (sym f)).1 φ hφ vs.toArray m₁ m₂ h) ?_
        rintro ⟨n₁, rs₁⟩ ⟨n₂, rs₂⟩ ⟨h1, h2⟩
        obtain ⟨rs₁⟩ := rs₁
        obtain ⟨rs₂⟩ := rs₂
        have h1 : rs₁.length = rs₂.length := h1
        match rs₁, rs₂, h1 with
        | [], _, _ => exact .fail
        | _ :: _ :: _, _, _ => exact .fail
        | [v₁], [v₂], _ =>
          refine .ok ⟨fun s hs => ?_, h2.mr, h2.dep, h2.kl.le (Nat.le_of_lt hj)⟩
          simp only [Regs.set, ite_eq_right hs]; exact hr s hs
      · exact .fail
    · refine key ?_
      have : strong c₁ (sym f) = c₁ (sym f) := by
        unfold strong
        rw [ite_eq_right fun hm => by
          obtain ⟨k, hk, e⟩ := List.mem_map.1 hm
          exact hw (sym_inj e ▸ hk)]
      simp only [execOp, this]

theorem execOps_kv (hc : RespW c₁ c₂) (hφ : SMono φ) {j : Nat} : ∀ (os : List MOp) {r₁ r₂ : Regs}
    {m₁ m₂ : MemoryState}, os.all kvOp = true → Akv r₁ r₂ → MR φ m₁ m₂ → j < m₁.depth →
    Ref (fun a b => Akv a.1 b.1 ∧ Res φ j m₁ a.2 b.2) (execOps T c₁ os (r₁, m₁)) (execOps T c₂ os (r₂, m₂))
  | [], _, _, _, _, _, hr, h, _ => .ok ⟨hr, h.res⟩
  | o :: os, r₁, r₂, m₁, m₂, ho, hr, h, hj => by
    rw [List.all_cons, Bool.and_eq_true] at ho
    rw [execOps_cons, execOps_cons]
    refine Ref.bind (execOp_kv hc hφ h hr o ho.1 hj) ?_
    rintro ⟨r₁', n₁⟩ ⟨r₂', n₂⟩ ⟨h1, h2⟩
    have hd : n₁.depth = m₁.depth := h2.dep
    exact (execOps_kv hc hφ os ho.2 h1 h2.mr (by rw [hd]; exact hj)).mono fun a b hab => ⟨hab.1, h2.trans hab.2⟩

theorem runFrom_kv (hc : RespW c₁ c₂) (hφ : SMono φ) {bs : List MBlock}
    (hbs : ∀ b ∈ bs, b.ops.toList.all kvOp = true ∧ "kv" ∉ termReads b.term) {j : Nat} :
    ∀ (g : Nat) (ops : List MOp) (term : MTerm) (r₁ r₂ : Regs) {m₁ m₂ : MemoryState}, ops.all kvOp = true →
      "kv" ∉ termReads term → Akv r₁ r₂ → MR φ m₁ m₂ → j < m₁.depth →
      Ref (fun a b => a.1 = b.1 ∧ Res φ j m₁ a.2 b.2) (runFrom T c₁ bs g ops term r₁ m₁)
        (runFrom T c₂ bs g ops term r₂ m₂)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => .fail
  | g + 1, ops, term, r₁, r₂, m₁, m₂, ho, ht, hr, h, hj => by
    rw [runFrom_split, runFrom_split]
    refine Ref.bind (execOps_kv hc hφ ops ho hr h hj) ?_
    rintro ⟨r₁, n₁⟩ ⟨r₂, n₂⟩ ⟨h1, h2⟩
    have hd : n₁.depth = m₁.depth := h2.dep
    refine term_sim term (fun s hs => h1 s fun he => ht (he ▸ hs)) (fun v => ⟨rfl, h2⟩) fun l _ args ha => ?_
    unfold jumpTo
    dsimp only
    cases hb : blockOf bs l with
    | none => exact .fail
    | some b =>
      rw [mapM_regs_congr args fun a hm => h1 a.1 fun he => ht (he ▸ ha a hm)]
      cases args.mapM (fun a => r₂ a.1) with
      | none => exact .fail
      | some vs =>
        dsimp only
        by_cases hl : b.args.length = vs.length
        · obtain ⟨q₁, e₁⟩ := bindInto_some r₁ b.args vs hl
          obtain ⟨q₂, e₂⟩ := bindInto_some r₂ b.args vs hl
          rw [e₁, e₂]
          obtain ⟨hb1, hb2⟩ := hbs b (List.mem_of_find?_eq_some hb)
          exact (runFrom_kv hc hφ hbs g _ _ q₁ q₂ hb1 hb2
            (fun s hs => bindInto_agree _ _ e₁ e₂ s (.inr (h1 s hs))) h2.mr (by rw [hd]; exact hj)).mono
            fun a b hab => ⟨hab.1, h2.trans hab.2⟩
        · rw [bindInto_none _ _ _ hl]; exact .fail

/-- **A function that does not read `kv`** keeps the relation. -/
theorem runFunc_kv (hc : RespW c₁ c₂) (g : Nat) {f : MFunc} (hf : kvFn f = true) :
    Resp (runFuncCFG T c₁ g f) (runFuncCFG T c₂ g f) := by
  have hbs : ∀ b ∈ f.blocks, b.ops.toList.all kvOp = true ∧ "kv" ∉ termReads b.term := fun b hb => by
    have := List.all_eq_true.1 hf b hb
    simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at this
    exact this
  intro φ hφ a m₁ m₂ h
  unfold runFuncCFG
  split
  · rename_i b₀ bs hB
    split
    · obtain ⟨h1, h2⟩ := hbs b₀ (by rw [hB]; exact List.mem_cons_self)
      exact call_resp hφ h (runFrom_kv hc (upφ_mono hφ _) hbs _ _ _ _ _ h1 h2 (fun _ _ => rfl)
        h.enter (Nat.lt_succ_self _))
    · exact .fail
  · exact .fail

/-! ## The runtime -/

theorem checkedRun_resp (f : MFunc) {g₁ g₂ : Ext} (h : Resp g₁ g₂) :
    Resp (checkedRun T f g₁) (checkedRun T f g₂) := by
  intro φ hφ a m₁ m₂ hm
  unfold checkedRun
  split
  · unfold checkRes
    rcases h φ hφ a m₁ m₂ hm with ⟨e, he⟩ | ⟨e, he⟩ | ⟨⟨n₁, v₁⟩, ⟨n₂, v₂⟩, e₁, e₂, h1, h2⟩
    · rw [he]; exact .fail
    · rw [he]; exact .ub
    · simp only at h1; subst h1
      rw [e₁, e₂]
      dsimp only
      split
      · exact .ok ⟨rfl, h2⟩
      · exact .fail
  · exact .fail

theorem layer_resp (F : Nat) (hc : RespW c₁ c₂) : ∀ (fs : List MFunc), (∀ f ∈ fs, kvFn f = true) →
    RespW (layer (checkedRun T) T F c₁ fs) (layer (checkedRun T) T F c₂ fs)
  | [], _ => hc
  | f :: fs, hf => by
    intro s
    have ih := layer_resp F hc fs (fun g hg => hf g (List.mem_cons_of_mem _ hg)) s
    simp only [layer]
    split
    · have h1 := checkedRun_resp (T := T) f (runFunc_kv (T := T) hc F (hf f List.mem_cons_self))
      exact ⟨h1.weak, fun _ => h1⟩
    · exact ih

/-- **No function of the runtime reads `kv`.** -/
theorem kvFns : ∀ f ∈ cntFns, kvFn f = true := by decide +kernel

theorem base_resp {K : CallOracle} (hK : KernelRuns K) : RespW (baseOracleC K) (baseOracleC idealK) := by
  intro s
  unfold baseOracleC
  split
  · exact ⟨pgFreeModel_resp.weak, fun _ => pgFreeModel_resp⟩
  unfold baseOracle
  split
  · exact ⟨pgAlloc_resp.weak, fun _ => pgAlloc_resp⟩
  split
  · exact kernel_resp hK s
  · have h : Resp (fun _ _ => .fail none) (fun _ _ => .fail none) := fun _ _ _ _ _ _ => .fail
    exact ⟨h.weak, fun _ => h⟩

/-- **The runtime over kernels that meet the contracts keeps the relation with the runtime over the ideal
    kernels**, at every symbol but the kernels. -/
theorem cntRuntime_resp {K : CallOracle} (hK : KernelRuns K) (F : Nat) :
    RespW (cntRuntime (checkedRun T) T F K) (cntRuntime (checkedRun T) T F idealK) := by
  have hf := kvFns
  unfold cntRuntime bigRuntimeC lowRuntimeC midRuntimeC limbRuntimeC
  exact layer_resp F (layer_resp F (layer_resp F (layer_resp F (layer_resp F (base_resp hK) _
    fun f h => hf f (by simp [cntFns, h])) _ fun f h => hf f (by simp [cntFns, h])) _
    fun f h => hf f (by simp [cntFns, h])) _ fun f h => hf f (by simp [cntFns, h])) _
    fun f h => hf f (by simp [cntFns, h])

end PureVeir.Proof.Loop
