module

public import PureVeir.Proof.RCCntDecl
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Constructors under the counted heap

* `ctorOps_spec`: the code that `genLet` emits for `let y := ctor i xs` (object variables as
  fields) runs, on any memory, as `allocCtor` (allocation, persistent header, field stores), the
  result register holding the new object. Unlike the control-flow simulation `sim_ctor_fields` it assumes nothing about
  the memory: the counted route runs this code on a memory whose relation to the λpure values
  holds on a view only.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- The fields of `let y := ctor i args` are object variables whose registers (old names) hold
    the pointers `qs`. -/
def ArgsRegs (env : Compiler.Env) (n₀ : Nat) (regs₀ : Regs) (args : Array (Arg .impure))
    (qs : List Pointer) : Prop :=
  qs.length = args.size ∧ ∀ k (hk : k < args.size) (hk' : k < qs.length), ∃ x s,
    args[k] = .fvar x ∧ env.vars[x]? = some (s, .obj) ∧ OldName n₀ s ∧
    regs₀ s = some (.addr (.val qs[k]))

/-- The state of the field loop on any memory: after the allocation and the header store (`mh`),
    the fields `0 … k − 1` stored. -/
def FieldInvE (n₀ : Nat) (regs₀ : Regs) (mh : MemoryState) (p : String) (P : Pointer)
    (qs : List Pointer) (nf k : Nat) : Nat → Regs → MemoryState → Prop :=
  fun n regs m => n₀ ≤ n ∧ OldName n p ∧ regs p = some (.addr (.val P)) ∧
    AgreeBelow n₀ regs₀ regs ∧ LiveHolds mh P.address.toNat (ctorObjOff nf) ∧
    0 < P.address.toNat ∧ storeWords mh (P.address.toNat + ctorObjOff 0) (qs.take k) = .ok m

/-- One iteration of the field loop on any memory. -/
theorem fieldBodyE_spec {env : Compiler.Env} {args : Array (Arg .impure)} {n₀ : Nat} {regs₀ : Regs}
    {qs : List Pointer} {mh : MemoryState} {p : String}
    {P : Pointer} (k : Nat) (hk : k < args.size) (hobj : ObjArg env args[k]) :
    Triple ctx T call (do
        let a ← argAs env args[k] .obj
        storeAt a .ptr p (ctorObjOff k)
        pure (ForInStep.yield PUnit.unit))
      (fun n regs m => FieldInvE n₀ regs₀ mh p P qs args.size k n regs m ∧ ArgsRegs env n₀ regs₀ args qs)
      (fun r n regs m => r = .yield PUnit.unit ∧ FieldInvE n₀ regs₀ mh p P qs args.size (k + 1) n regs m ∧
        ArgsRegs env n₀ regs₀ args qs) := by
  refine Triple.conseq (Triple.bind (argAs_spec hobj _) fun a =>
    Triple.bind (storeAt_spec (by unfold ctorObjOff; omega) _) fun _ =>
      Triple.pure (ForInStep.yield PUnit.unit) _) ?_ (fun _ _ _ _ h => h)
  intro n regs m ⟨hI, hA⟩
  have hA₀ := hA
  obtain ⟨hql, hA'⟩ := hA
  have hkq : k < qs.length := by omega
  obtain ⟨x, s, hx, hs, hold, hrs⟩ := hA' k hk hkq
  obtain ⟨hn0, hp, hpP, hag0, hlive, hpos, hsw⟩ := hI
  constructor
  · intro x' hx' s' hs'
    rw [hx] at hx'; cases hx'
    rw [hs] at hs'; cases hs'
    have hrs' : regs s = some (.addr (.val qs[k])) := by rw [hag0 s hold]; exact hrs
    refine ⟨P, hpP, .addr (.val qs[k]), ?_, ?_⟩
    · rw [Regs.set_other _ _ ((hold.mono hn0).ne digitFree_a (Nat.le_refl _))]; exact hrs'
    have hlt : P.address.toNat + 8 + 8 * args.size < 2 ^ 64 := by
      have := hlive.lt; unfold ctorObjOff at this; omega
    have hoff : P.address.toNat + ctorObjOff k + 8 ≤ P.address.toNat + ctorObjOff args.size := by
      unfold ctorObjOff; omega
    rw [gepPtr_eq (by unfold ctorObjOff; omega)]
    have htk : (qs.take k).length = k := by simp; omega
    obtain ⟨ho, -, -, -⟩ := storeWords_spec (qs.take k) hsw (by rw [htk]; unfold ctorObjOff; omega)
    have hl8 : LiveHolds m (P.address.toNat + ctorObjOff k) 8 :=
      (hlive.congr ho).sub (by unfold ctorObjOff; omega) hoff
    obtain ⟨m', hm'⟩ := llvmStore_ptr_ok hl8 (by unfold ctorObjOff; omega) qs[k]
    rw [hm']
    refine OkOrFail.ok ⟨rfl, ⟨by omega, hp.mono (by omega), ?_, ?_, hlive, hpos, ?_⟩, hA₀⟩
    · rw [Regs.set_other _ _ (hp.ne digitFree_a (Nat.le_refl _))]; exact hpP
    · exact hag0.trans (AgreeBelow.set digitFree_a (by omega) _)
    · rw [List.take_add_one, List.getElem?_eq_getElem hkq, Option.toList_some, storeWords_append, hsw]
      simp only [Interp.bind_ok, htk]
      rw [show P.address.toNat + ctorObjOff 0 + 8 * k = P.address.toNat + ctorObjOff k by
        unfold ctorObjOff; omega]
      exact hm'
  · intro hnf
    exact absurd hx (hnf x)

/-- The field loop with the allocation and the header store that produced it. -/
def CtorLoopE (i : CtorInfo) (n₀ : Nat) (regs₀ : Regs) (m₁ : MemoryState) (qs : List Pointer)
    (nf : Nat) (p : String) (k : Nat) : Nat → Regs → MemoryState → Prop :=
  fun n regs m => ∃ X : Pointer × MemoryState × MemoryState,
    m₁.alloc (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)) none = .ok (X.2.2, X.1) ∧
    X.2.2.llvmStore X.1 (cInt 64 (headerWord i.cidx i.size)) = .ok X.2.1 ∧
    FieldInvE n₀ regs₀ X.2.1 p X.1 qs nf k n regs m

/-- **The constructor code on any memory**: `genLet env (.ctor i args) .obj`, with the fields
    object variables holding the pointers `qs`, runs as `allocCtor m₁ i qs`, the result register
    (a new name) holding the new object. -/
theorem ctorOps_spec (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {env : Compiler.Env} {i : CtorInfo} {args : Array (Arg .impure)} {n₀ : Nat} {regs₀ : Regs}
    {m₁ : MemoryState} {qs : List Pointer} (hO : ∀ k (hk : k < args.size), ObjArg env args[k])
    (hsz : args.size = i.size) (hb : ctorBytes i.size i.usize i.ssize < 2 ^ 64)
    (hne : (i.size == 0 && i.usize == 0 && i.ssize == 0) = false) :
    Triple ctx T call (genLet env (.ctor i args) .obj)
      (fun n regs m => n = n₀ ∧ regs = regs₀ ∧ m = m₁ ∧ ArgsRegs env n₀ regs₀ args qs)
      (fun r n regs m => n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
        ∃ P, regs r = some (.addr (.val P)) ∧ allocCtor m₁ i qs = .ok (m, P)) := by
  simp only [genLet]
  have hc : (args.size != i.size) = false := by simp [hsz]
  simp only [hc, Bool.false_eq_true, ite_false, hne, coerce]
  refine Triple.bind (Triple.conseq (allocObj_spec hcall
    (fun p n regs m => CtorLoopE i n₀ regs₀ m₁ qs args.size p 0 n regs m ∧ ArgsRegs env n₀ regs₀ args qs))
    ?_ (fun _ _ _ _ h => h)) fun p => ?_
  · rintro n regs m ⟨rfl, rfl, rfl, hA⟩ m₂ P ha
    obtain ⟨hm1, hlt, -, -, h64k⟩ := alloc_ok ha
    have hbn : (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat =
        ctorBytes i.size i.usize i.ssize := UInt64.toNat_ofNat_of_lt' hb
    rw [hbn] at hlt
    have hcb : ctorBytes i.size i.usize i.ssize = 8 + 8 * i.size + 8 * i.usize + i.ssize := rfl
    have hlive : LiveHolds m₂ P.address.toNat (ctorBytes i.size i.usize i.ssize) := by
      refine ⟨⟨P.address, (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat, true, none⟩,
        by rw [hm1]; exact Array.mem_push_self, rfl, Nat.le_refl _, ?_, ?_⟩
      · simp only [hbn]; omega
      · simp only [hbn]; omega
    have hP : P = ptrAt P.address.toNat := by show P = ⟨UInt64.ofNat P.address.toNat⟩; simp
    obtain ⟨m₃, hm₃⟩ := llvmStore_i64_ok (hlive.sub (Nat.le_refl _) (by omega)) (by omega)
      (BitVec.ofInt 64 (headerWord i.cidx i.size))
    rw [← hP] at hm₃
    rw [hm₃]
    have ho3 := (MemoryState.llvmStore_objects hm₃).1
    refine OkOrFail.ok ⟨⟨(P, m₃, m₂), ha, hm₃, by omega,
      oldName_new digitFree_o |>.mono (by omega), ?_, ?_,
      (hlive.congr ho3).sub (Nat.le_refl _) (by dsimp only; unfold ctorObjOff; omega),
      by dsimp only; omega, by simp; rfl⟩, hA⟩
    · have hne' : nm "o" (n + 1) ≠ nm "c" (n + 2) := fun he => by
        have := fresh_ne digitFree_o digitFree_c he; omega
      rw [Regs.set_other _ _ hne', Regs.set_same]
    · exact ((AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans
        (AgreeBelow.set digitFree_o (by omega) _)).trans (AgreeBelow.set digitFree_c (by omega) _)
  · refine Triple.bind (Triple.forRange (fun k n regs m => CtorLoopE i n₀ regs₀ m₁ qs args.size p k n regs m ∧
      ArgsRegs env n₀ regs₀ args qs) args.size _ fun k hk => ?_) fun _ => ?_
    · refine Triple.conseq (Triple.exists (ι := Pointer × MemoryState × MemoryState)
        (P := fun X n regs m => (m₁.alloc (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)) none =
            .ok (X.2.2, X.1) ∧ X.2.2.llvmStore X.1 (cInt 64 (headerWord i.cidx i.size)) = .ok X.2.1) ∧
          (FieldInvE n₀ regs₀ X.2.1 p X.1 qs args.size k n regs m ∧ ArgsRegs env n₀ regs₀ args qs))
        (Q := fun X r n regs m => (m₁.alloc (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)) none =
            .ok (X.2.2, X.1) ∧ X.2.2.llvmStore X.1 (cInt 64 (headerWord i.cidx i.size)) = .ok X.2.1) ∧
          (r = .yield PUnit.unit ∧ FieldInvE n₀ regs₀ X.2.1 p X.1 qs args.size (k + 1) n regs m ∧
            ArgsRegs env n₀ regs₀ args qs))
        fun X => Triple.conseq (Triple.frame _ (fieldBodyE_spec (ctx := ctx) (T := T) (call := call)
            (mh := X.2.1) (p := p) (P := X.1) k hk.upper (hO k hk.upper)))
          (fun n r m h => ⟨h.2, h.1⟩) (fun _ _ _ _ h => ⟨h.2, h.1⟩)) ?_ ?_
      · rintro n r m ⟨⟨X, h1, h2, h3⟩, hA⟩
        exact ⟨X, ⟨h1, h2⟩, h3, hA⟩
      · rintro a n r m ⟨X, ⟨h1, h2⟩, rfl, h3, hA⟩
        exact ⟨rfl, ⟨X, h1, h2, h3⟩, hA⟩
    · refine Triple.conseq (Triple.pure p _) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨⟨⟨P, mh, m₂⟩, ha, hh, hn0, hp, hpP, hag0, -, -, hsw⟩, hA⟩
      refine ⟨hn0, hp, hag0, P, hpP, ?_⟩
      have htake : qs.take args.size = qs := List.take_of_length_le (by rw [hA.1]; exact Nat.le_refl _)
      rw [htake] at hsw
      simp only [allocCtor, ha, Interp.bind_ok]
      simp only [cInt, bitVec_ofInt_natCast] at hh
      rw [hh]; simp only [Interp.bind_ok, hsw]; rfl

/-! ## Allocation on the memory and on its view -/

/-- A store done on the memory and on its view, writing the same bytes, keeps the view. -/
theorem CountViewD.store {C D : List Nat} {m₀ m m₀' m' : MemoryState} (hv : CountViewD C D m₀ m)
    {a : Nat} {v : RuntimeValue} (ha : a < 2 ^ 64) (hn : a + storeBytes v ≤ 2 ^ 64)
    (hs : m.llvmStore (PureVeir.Proof.ptrAt a) v = .ok m') (hs₀ : m₀.llvmStore (PureVeir.Proof.ptrAt a) v = .ok m₀')
    (hin : ∀ i, i < storeBytes v → m₀'.byte (UInt64.ofNat (a + i)) = m'.byte (UInt64.ofNat (a + i))) :
    CountViewD C D m₀' m' := by
  obtain ⟨ho, hg, -, -⟩ := MemoryState.llvmStore_objects hs
  obtain ⟨ho₀, hg₀, -, -⟩ := MemoryState.llvmStore_objects hs₀
  have hpa : (PureVeir.Proof.ptrAt a).address.toNat = a := ptrAt_address ha
  refine ⟨by rw [ho, ho₀, hv.size], fun i hi => ?_, by rw [hg, hg₀, hv.globals], fun b hb hC => ?_⟩
  · have hi' : i < m₀.objects.size := by rw [← ho₀]; exact hi
    have := hv.objects i hi'
    simp only [ho, ho₀]
    exact this
  by_cases hr : a ≤ b ∧ b < a + storeBytes v
  · have := hin (b - a) (by omega)
    rwa [show a + (b - a) = b by omega] at this
  · have hd : b < (PureVeir.Proof.ptrAt a).address.toNat ∨ (PureVeir.Proof.ptrAt a).address.toNat + storeBytes v ≤ b := by
      rw [hpa]; omega
    rw [llvmStore_byte_other hs₀ hb (by rw [hpa]; exact hn) hd,
      llvmStore_byte_other hs hb (by rw [hpa]; exact hn) hd, hv.bytes b hb hC]

theorem CountViewD.store_ptr {C D : List Nat} {m₀ m m₀' m' : MemoryState} (hv : CountViewD C D m₀ m)
    {a : Nat} {q : Pointer} (ha : a + 8 ≤ 2 ^ 64) (ha' : a < 2 ^ 64)
    (hs : m.llvmStore (PureVeir.Proof.ptrAt a) (.addr (.val q)) = .ok m')
    (hs₀ : m₀.llvmStore (PureVeir.Proof.ptrAt a) (.addr (.val q)) = .ok m₀') : CountViewD C D m₀' m' := by
  refine hv.store ha' (by simp only [storeBytes]; exact ha) hs hs₀ fun i hi => ?_
  simp only [storeBytes] at hi
  have e := PureVeir.Proof.ptrAt_add (j := i) ha'
  rw [← e, llvmStore_ptr_bytes hs₀ hi, llvmStore_ptr_bytes hs hi]

theorem CountViewD.store_int {C D : List Nat} {m₀ m m₀' m' : MemoryState} (hv : CountViewD C D m₀ m)
    {a w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) {x : BitVec w} (ha : a + w / 8 ≤ 2 ^ 64)
    (ha' : a < 2 ^ 64)
    (hs : m.llvmStore (PureVeir.Proof.ptrAt a) (.int w (.val x)) = .ok m')
    (hs₀ : m₀.llvmStore (PureVeir.Proof.ptrAt a) (.int w (.val x)) = .ok m₀') : CountViewD C D m₀' m' := by
  have hsb : storeBytes (.int w (.val x)) = w / 8 := by simp only [storeBytes]; omega
  refine hv.store ha' (by rw [hsb]; exact ha) hs hs₀ fun i hi => ?_
  rw [hsb] at hi
  have e := PureVeir.Proof.ptrAt_add (j := i) ha'
  rw [← e, llvmStore_int_bytes hw hs₀ hi, llvmStore_int_bytes hw hs hi]

/-- The view's next base is the memory's: the objects have the same bases and sizes. -/
theorem CountViewD.nextBase {C D : List Nat} {m₀ m : MemoryState} (hv : CountViewD C D m₀ m) :
    m₀.nextBase = m.nextBase := by
  have hl : m.objects.toList.map (fun o => o.base.toNat + o.size + 1) =
      m₀.objects.toList.map (fun o => o.base.toNat + o.size + 1) := by
    apply List.ext_getElem (by simp [hv.size])
    intro i h1 h2
    simp only [List.getElem_map, Array.getElem_toList]
    have hi : i < m₀.objects.size := by simpa using h2
    have := hv.objects i hi
    rw [Array.getElem?_eq_getElem (by rw [hv.size]; exact hi)] at this
    rw [Option.some.inj this]
    unfold killIf; split <;> rfl
  unfold MemoryState.nextBase
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have e : ∀ (l : List MemoryObject) (init : Nat),
      l.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1)) init =
        (l.map (fun o => o.base.toNat + o.size + 1)).foldl (fun past x => max past x) init := by
    intro l init; rw [List.foldl_map]
  rw [e, e, hl]

/-- Pushing the same object on the memory and on its view keeps the view (the freed objects
    restricted to the existing indices). -/
theorem CountViewD.push {C D : List Nat} {m₀ m : MemoryState} (hv : CountViewD C D m₀ m)
    (o : MemoryObject) :
    CountViewD C (D.filter (· < m₀.objects.size)) ({ m₀ with objects := m₀.objects.push o } : MemoryState)
      ({ m with objects := m.objects.push o } : MemoryState) := by
  refine ⟨by simp [hv.size], fun j hj => ?_, hv.globals, fun b hb hC => hv.bytes b hb hC⟩
  simp only [Array.size_push] at hj
  simp only [Array.getElem?_push, Array.getElem_push]
  by_cases hjs : j < m₀.objects.size
  · have hjm : j ≠ m.objects.size := by rw [hv.size]; omega
    rw [if_neg hjm, dif_pos hjs, hv.objects j hjs]
    unfold killIf
    have hmem : j ∈ D ↔ j ∈ D.filter (· < m₀.objects.size) := by simp [List.mem_filter, hjs]
    simp only [hmem]
  · have hje : j = m.objects.size := by rw [hv.size]; omega
    rw [if_pos hje, dif_neg hjs]
    unfold killIf
    have hnot : j ∉ D.filter (· < m₀.objects.size) := by simp [List.mem_filter]; omega
    simp [hnot]

/-- The field stores on the memory and on its view. -/
theorem storeWords_view {C D : List Nat} : ∀ (qs : List Pointer) {m₀ m m' : MemoryState} {a : Nat},
    CountViewD C D m₀ m → LiveHolds m₀ a (8 * qs.length) → a ≠ 0 → a + 8 * qs.length < 2 ^ 64 →
    storeWords m a qs = .ok m' →
    ∃ m₀', storeWords m₀ a qs = .ok m₀' ∧ CountViewD C D m₀' m' ∧ m₀'.heapLimit = m₀.heapLimit ∧
      m'.heapLimit = m.heapLimit
  | [], m₀, m, m', a, hv, _, _, _, h => by
    simp only [storeWords] at h; cases h
    exact ⟨m₀, rfl, hv, rfl, rfl⟩
  | q :: qs, m₀, m, m', a, hv, hlive, h0, hlt, h => by
    simp only [storeWords] at h
    obtain ⟨mA, hA, h⟩ := Interp.bind_eq_ok h
    have hlt' : a + 8 * qs.length + 8 < 2 ^ 64 := by simp only [List.length_cons] at hlt; omega
    obtain ⟨m₀A, h₀A⟩ := llvmStore_ptr_ok (hlive.sub (Nat.le_refl _) (by simp only [List.length_cons]; omega)) h0 q
    have hvA := hv.store_ptr (by omega) (by omega) hA h₀A
    obtain ⟨ho₀, -, hl₀, -⟩ := MemoryState.llvmStore_objects h₀A
    obtain ⟨-, -, hlA, -⟩ := MemoryState.llvmStore_objects hA
    obtain ⟨m₀', h1, h2, h3, h4⟩ := storeWords_view qs hvA
      ((hlive.congr ho₀).sub (by omega) (by simp only [List.length_cons]; omega)) (by omega)
      (by omega) h
    refine ⟨m₀', ?_, h2, h3.trans hl₀, h4.trans hlA⟩
    simp only [storeWords, h₀A, Interp.bind_ok]; exact h1

/-- **`allocCtor` on the memory and on its view**: the same object at the same address, the view
    kept (the freed objects restricted to existing indices). -/
theorem allocCtor_view {C D : List Nat} {m₀ m m' : MemoryState} (hv : CountViewD C D m₀ m)
    (hl : m₀.heapLimit = m.heapLimit) {i : CtorInfo} {qs : List Pointer} {P : Pointer}
    (h : PureVeir.Proof.allocCtor m i qs = .ok (m', P)) (hlen : qs.length = i.size)
    (hb : ctorBytes i.size i.usize i.ssize < 2 ^ 64) :
    ∃ m₀', PureVeir.Proof.allocCtor m₀ i qs = .ok (m₀', P) ∧
      CountViewD C (D.filter (· < m₀.objects.size)) m₀' m' ∧ m₀'.heapLimit = m'.heapLimit := by
  simp only [PureVeir.Proof.allocCtor] at h
  obtain ⟨⟨m1, p1⟩, ha, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m2, hs, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m3, hw, h⟩ := Interp.bind_eq_ok h
  simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only at hs hw
  have hbn : (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat =
      ctorBytes i.size i.usize i.ssize := UInt64.toNat_ofNat_of_lt' hb
  obtain ⟨hm1, hlt, hpast, h16, h64k⟩ := alloc_ok ha
  rw [hbn] at hlt
  have hnb := hv.nextBase
  -- the allocation on the view
  have ha₀ : m₀.alloc (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)) none =
      .ok ({ m₀ with objects := m₀.objects.push (MemoryObject.mk p1.address (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat true none) }, p1) := by
    unfold MemoryState.alloc at ha ⊢
    simp only [hnb, hl] at ha ⊢
    split at ha
    · cases ha
    · rename_i hc
      rw [if_neg hc]
      simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at ha ⊢
      obtain ⟨-, rfl⟩ := ha
      exact ⟨rfl, rfl⟩
  let D' := D.filter (· < m₀.objects.size)
  let o : MemoryObject := MemoryObject.mk p1.address (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat true none
  let m₀1 : MemoryState := { m₀ with objects := m₀.objects.push o }
  have hv1 : CountViewD C D' m₀1 m1 := by
    rw [hm1]; exact hv.push o
  -- the new object is live in the view
  have hlive₀ : LiveHolds m₀1 p1.address.toNat (ctorBytes i.size i.usize i.ssize) :=
    ⟨o, Array.mem_push_self, rfl, Nat.le_refl _, by simp [o, hbn], by simp [o, hbn]; omega⟩
  have hcb : ctorBytes i.size i.usize i.ssize = 8 + 8 * i.size + 8 * i.usize + i.ssize := rfl
  have hP : p1 = ptrAt p1.address.toNat := by show p1 = ⟨UInt64.ofNat p1.address.toNat⟩; simp
  -- the header store
  obtain ⟨m₀2, hs₀⟩ := llvmStore_i64_ok (hlive₀.sub (Nat.le_refl _) (by omega)) (by omega)
    (BitVec.ofNat 64 (headerWord i.cidx i.size))
  rw [← hP] at hs₀
  rw [hP] at hs hs₀
  have hv2 := hv1.store_int (w := 64) (by simp) (by omega) (by omega) hs hs₀
  obtain ⟨ho2, -, hl2, -⟩ := MemoryState.llvmStore_objects hs₀
  -- the field stores
  obtain ⟨m₀3, hw₀, hv3, hl3, hl3m⟩ := storeWords_view qs hv2
    ((hlive₀.congr ho2).sub (by unfold ctorObjOff; omega) (by unfold ctorObjOff; rw [hlen]; omega))
    (by unfold ctorObjOff; omega) (by unfold ctorObjOff; rw [hlen]; omega) hw
  refine ⟨m₀3, ?_, hv3, ?_⟩
  · simp only [PureVeir.Proof.allocCtor, ha₀, Interp.bind_ok]
    rw [← hP] at hs₀
    rw [hs₀]; simp only [Interp.bind_ok, hw₀]; rfl
  · obtain ⟨-, -, hl2', -⟩ := MemoryState.llvmStore_objects hs
    have hl1 : m1.heapLimit = m.heapLimit := by rw [hm1]
    rw [hl3, hl2, hl3m, hl2', hl1]
    exact hl

/-! ## The new object -/

theorem storeWords_heapLimit : ∀ (qs : List Pointer) {m m' : MemoryState} {a : Nat},
    storeWords m a qs = .ok m' → m'.heapLimit = m.heapLimit
  | [], m, m', a, h => by simp only [storeWords] at h; cases h; rfl
  | q :: qs, m, m', a, h => by
    simp only [storeWords] at h
    obtain ⟨mA, hA, h⟩ := Interp.bind_eq_ok h
    rw [storeWords_heapLimit qs h, (MemoryState.llvmStore_objects hA).2.2.1]

/-- What `allocCtor` does to the memory: the object pushed at a fresh base past every object, the
    header word and the fields written into it, nothing else changed. -/
theorem allocCtor_facts {m m' : MemoryState} {i : CtorInfo} {qs : List Pointer} {P : Pointer}
    (h : PureVeir.Proof.allocCtor m i qs = .ok (m', P)) (hlen : qs.length = i.size)
    (htag : i.cidx < 256) (hsz : i.size < 256) (hb : ctorBytes i.size i.usize i.ssize < 2 ^ 64)
    (hus : i.usize = 0) (hss : i.ssize = 0) :
    m'.objects = m.objects.push ⟨P.address, ctorBytes i.size i.usize i.ssize, true, none⟩ ∧
    P.address.toNat + ctorBytes i.size i.usize i.ssize < 2 ^ 64 ∧
    (∀ o ∈ m.objects, o.base.toNat + o.size < P.address.toNat) ∧ P.address.toNat % 16 = 0 ∧
    65536 ≤ P.address.toNat ∧
    BytesVal m' P.address.toNat 8 (headerWord i.cidx i.size) ∧
    (∀ k (hk : k < qs.length), BytesVal m' (P.address.toNat + 8 + 8 * k) 8 qs[k].address.toNat) ∧
    (∀ b, b < 2 ^ 64 → (b < P.address.toNat ∨ P.address.toNat + ctorBytes i.size i.usize i.ssize ≤ b) →
      m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)) ∧
    m'.globals = m.globals ∧ m'.heapLimit = m.heapLimit := by
  simp only [PureVeir.Proof.allocCtor] at h
  obtain ⟨⟨m1, p1⟩, ha, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m2, hs, h⟩ := Interp.bind_eq_ok h
  obtain ⟨m3, hw, h⟩ := Interp.bind_eq_ok h
  simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only at hs hw
  have hbn : (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat =
      ctorBytes i.size i.usize i.ssize := UInt64.toNat_ofNat_of_lt' hb
  obtain ⟨hm1, hlt, hpast, h16, h64k⟩ := alloc_ok ha
  rw [hbn] at hlt
  have hcb : ctorBytes i.size i.usize i.ssize = 8 + 8 * i.size + 8 * i.usize + i.ssize := rfl
  have hP : p1 = ptrAt p1.address.toNat := by show p1 = ⟨UInt64.ofNat p1.address.toNat⟩; simp
  have hhw : headerWord i.cidx i.size < 2 ^ 64 := headerWord_lt' htag hsz
  rw [hP] at hs
  obtain ⟨ho2, hg2, hl2, -⟩ := MemoryState.llvmStore_objects hs
  have hws := storeWords_spec qs hw (by unfold ctorObjOff; rw [hlen]; omega)
  obtain ⟨ho3, hg3, hb3, hf3⟩ := hws
  have hl3 : m3.heapLimit = m2.heapLimit := storeWords_heapLimit qs hw
  refine ⟨by rw [ho3, ho2, hm1, hbn], hlt, hpast, h16, h64k, ⟨hhw, fun j hj => ?_⟩, fun k hk => ⟨?_, fun j hj => ?_⟩,
    fun b hb hd => ?_, by rw [hg3, hg2, alloc_globals ha], ?_⟩
  · simp only [leBytes_length] at hj
    rw [hb3 _ (by omega) (by left; unfold ctorObjOff; omega)]
    rw [llvmStore_int_bytes' (w := 64) (by simp) hhw (by omega) hs (by omega)]
    simp [leBytes_getElem]
  · have := qs[k].address.toNat_lt; simpa using this
  · simp only [leBytes_length] at hj
    have := hf3 k hk j (by omega)
    rw [show p1.address.toNat + ctorObjOff 0 + 8 * k + j = p1.address.toNat + 8 + 8 * k + j by
      unfold ctorObjOff; omega] at this
    rw [this]; simp [leBytes_getElem]
  · rw [hb3 b hb (by unfold ctorObjOff; rw [hlen]; omega)]
    rw [llvmStore_byte_other hs hb (by simp [storeBytes]; rw [ptrAt_address (by omega)]; omega)
      (by rw [ptrAt_address (by omega)]; simp [storeBytes]; omega)]
    exact alloc_byte ha _
  · rw [hl3, hl2, hm1]

end PureVeir.Proof
