module

public import PureVeir.Proof.RCLink
public import PureVeir.Proof.Memcpy
import all Veir.Interpreter.Memory

/-!
# Refinement of runs, registers outside a set of names, frames above the depth

The notions with which the inline fast path of `pg_dec` (`inlineDec`) is compared with the call of
`pg_dec` that it replaces (`PureVeir.Proof.InlineDec.Sim`):

* `RefR R x y`: the run `x` fails, or `x` and `y` have the same outcome, with results related by
  `R`; `RefR Eq x y` and `OkOrFail y Q` give `OkOrFail x Q` (`RefR.okOrFail`).
* `RegsAg X ri ro`: two register files agree outside the names `X`.
* `NLA m`: no live object of `m` belongs to a frame deeper than `m.depth`. `runFuncCFG` pushes a
  frame and pops it (`popFrame`), which marks the objects of that frame dead; on a memory with
  `NLA`, a call that allocates nothing in its frame returns the caller's memory unchanged
  (`callMem_nla`), as the inline path does.
* `OracleNLA c`: a call keeps the depth and `NLA`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-! ## Refinement of outcomes -/

/-- `x` fails, or `x` and `y` have the same outcome (results related by `R`). -/
def RefR {α β : Type} (R : α → β → Prop) : Interp α → Interp β → Prop
  | .fail _, _ => True
  | .ok a, .ok b => R a b
  | .ub o, .ub o' => o = o'
  | _, _ => False

theorem RefR.fail_left {α β : Type} {R : α → β → Prop} (o : Option OperationPtr) (y : Interp β) :
    RefR R (.fail o) y := trivial

theorem RefR.refl {α : Type} : ∀ x : Interp α, RefR Eq x x
  | .fail _ => trivial
  | .ok _ => rfl
  | .ub _ => rfl

theorem RefR.bind {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {x : Interp α}
    {y : Interp β} {f : α → Interp γ} {g : β → Interp δ} (h : RefR R x y)
    (hf : ∀ a b, R a b → RefR S (f a) (g b)) : RefR S (x >>= f) (y >>= g) := by
  cases x with
  | fail o => exact trivial
  | ub o =>
    cases y with
    | ub o' => cases h; exact rfl
    | _ => exact h.elim
  | ok a =>
    cases y with
    | ok b => exact hf a b h
    | _ => exact h.elim

theorem RefR.mono {α β : Type} {R S : α → β → Prop} (hRS : ∀ a b, R a b → S a b) :
    ∀ {x : Interp α} {y : Interp β}, RefR R x y → RefR S x y
  | .fail _, _, _ => trivial
  | .ok _, .ok _, h => hRS _ _ h
  | .ub _, .ub _, h => h
  | .ok _, .fail _, h => h.elim
  | .ok _, .ub _, h => h.elim
  | .ub _, .fail _, h => h.elim
  | .ub _, .ok _, h => h.elim

theorem RefR.eq_of_ok {α : Type} {x y : Interp α} (h : RefR Eq x y) {a : α} (hx : x = .ok a) :
    y = .ok a := by
  subst hx
  cases y with
  | ok b => exact congrArg Interp.ok h.symm
  | _ => exact h.elim

/-- **Refinement transfers `OkOrFail`.** -/
theorem RefR.okOrFail {α : Type} {x y : Interp α} {Q : α → Prop} (h : RefR Eq x y)
    (hy : OkOrFail y Q) : OkOrFail x Q := by
  cases x with
  | fail o => exact .inl ⟨o, rfl⟩
  | ub o =>
    cases y with
    | ub o' => rcases hy with ⟨_, h1⟩ | ⟨_, h1, _⟩ <;> cases h1
    | _ => exact h.elim
  | ok a =>
    cases y with
    | ok b =>
      cases h
      rcases hy with ⟨_, h1⟩ | ⟨a', h1, h2⟩
      · cases h1
      · cases h1; exact .inr ⟨_, rfl, h2⟩
    | _ => exact h.elim

/-- A run with less fuel that does not run out refines the run with more fuel (`runFrom_fuel`). -/
theorem RefR.of_fuel {α : Type} {x y y' : Interp α} (h : RefR Eq x y')
    (hy : y' = .fail none ∨ y' = y) : RefR Eq x y := by
  rcases hy with hy | hy
  · subst hy
    cases x with
    | fail o => exact trivial
    | _ => exact h.elim
  · exact hy ▸ h

/-! ## Registers outside a set of names -/

/-- Two register files that agree outside `X`. -/
def RegsAg (X : String → Prop) (ri ro : Regs) : Prop := ∀ s, ¬ X s → ri s = ro s

theorem RegsAg.set {X : String → Prop} {ri ro : Regs} (h : RegsAg X ri ro) (s : String)
    (v : RuntimeValue) : RegsAg X (ri.set s v) (ro.set s v) := by
  intro t ht
  simp only [Regs.set]
  split
  · rfl
  · exact h t ht

theorem RegsAg.set_left {X : String → Prop} {ri ro : Regs} (h : RegsAg X ri ro) {s : String}
    (hs : X s) (v : RuntimeValue) : RegsAg X (ri.set s v) ro := by
  intro t ht
  have hts : t ≠ s := fun he => ht (he ▸ hs)
  rw [Regs.set_other _ _ hts]; exact h t ht

theorem RegsAg.set_right {X : String → Prop} {ri ro : Regs} (h : RegsAg X ri ro) {s : String}
    (hs : X s) (v : RuntimeValue) : RegsAg X ri (ro.set s v) := by
  intro t ht
  have hts : t ≠ s := fun he => ht (he ▸ hs)
  rw [Regs.set_other _ _ hts]; exact h t ht

theorem mapM_regs_congr {ri ro : Regs} :
    ∀ (args : List MArg), (∀ a ∈ args, ri a.1 = ro a.1) →
      args.mapM (fun a => ri a.1) = args.mapM (fun a => ro a.1)
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.mapM_cons]
    rw [h a (by simp), mapM_regs_congr as (fun b hb => h b (by simp [hb]))]

theorem bindInto_ag {X : String → Prop} {ri ro : Regs} (h : RegsAg X ri ro) :
    ∀ (as : List MArg) (vs : List RuntimeValue),
      match bindInto ri as vs, bindInto ro as vs with
      | some ri', some ro' => RegsAg X ri' ro'
      | none, none => True
      | _, _ => False
  | [], [] => h
  | [], _ :: _ => trivial
  | _ :: _, [] => trivial
  | (s, _) :: ps, v :: vs => by
    have ih := bindInto_ag h ps vs
    simp only [bindInto]
    revert ih
    cases bindInto ri ps vs <;> cases bindInto ro ps vs <;> simp only [Option.map] <;>
      intro ih <;> first | exact ih | exact ih.set s v | exact trivial

/-! ## The names an operation reads -/

/-- The register names that an operation reads. -/
def opReads : MOp → List String
  | .const .. => []
  | .binop _ _ _ a b => [a, b]
  | .icmp _ _ _ a b => [a, b]
  | .cast _ _ _ _ a => [a]
  | .gep _ b _ => [b]
  | .gepDyn _ b i => [b, i]
  | .load _ _ p => [p]
  | .store v _ p => [v, p]
  | .call _ _ _ args => args.map (·.1)
  | .callInd _ _ fp args => fp :: args.map (·.1)
  | .addressof .. => []
  | .alloca _ n => [n]
  | .memcpy d s n => [d, s, n]

/-- The register names that a terminator reads (its condition, switch value and jump arguments). -/
def termReads : MTerm → List String
  | .ret (v, _) => [v]
  | .br _ args => args.map (·.1)
  | .condBr c _ ta _ ea => c :: (ta.map (·.1) ++ ea.map (·.1))
  | .switch v _ _ _ => [v]
  | .unreachable => []

/-- The labels a terminator jumps to. -/
def termTargets : MTerm → List String
  | .ret _ => []
  | .br l _ => [l]
  | .condBr _ t _ e _ => [t, e]
  | .switch _ _ d cs => d :: cs.map (·.2)
  | .unreachable => []

/-- The register an operation writes, if any. -/
def opWrites : MOp → Option String
  | .const r .. | .binop r .. | .icmp r .. | .cast r .. | .gep r .. | .gepDyn r .. | .load r ..
  | .call r .. | .callInd r .. | .addressof r .. | .alloca r .. => some r
  | .store .. | .memcpy .. => none

theorem Regs.int_ag {ri ro : Regs} {a : String} (h : ri a = ro a) (w : Nat) :
    ri.int a w = ro.int a w := by
  simp only [Regs.int, h]

/-- **One operation on registers that agree on what it reads**: the same outcome, the same
    memory, registers that agree outside `X`. -/
theorem execOp_ag {T : MTy → TypeAttr} {call : CallOracle} {X : String → Prop} {ri ro : Regs}
    (h : RegsAg X ri ro) (m : MemoryState) (o : MOp) (hr : ∀ s ∈ opReads o, ¬ X s) :
    RefR (fun a b => RegsAg X a.1 b.1 ∧ a.2 = b.2) (execOp T call o (ri, m))
      (execOp T call o (ro, m)) := by
  have hr' : ∀ s ∈ opReads o, ri s = ro s := fun s hs => h s (hr s hs)
  have fin : ∀ (r : String) (v : RuntimeValue) (m' : MemoryState),
      RefR (fun a b => RegsAg X a.1 b.1 ∧ a.2 = b.2)
        (Interp.ok (ri.set r v, m') : Interp (Regs × MemoryState)) (Interp.ok (ro.set r v, m')) :=
    fun r v m' => ⟨h.set r v, rfl⟩
  cases o with
  | const r ty v =>
    cases ty with
    | i w => exact fin _ _ _
    | ptr => exact trivial
  | binop r op ty a b =>
    cases ty with
    | i w =>
      simp only [opReads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr'
      simp only [execOp, Regs.int_ag hr'.1, Regs.int_ag hr'.2]
      split
      · split
        · exact fin _ _ _
        · unfold binopFail; split <;> first | exact rfl | exact trivial
      · exact trivial
    | ptr => exact trivial
  | icmp r pred ty a b =>
    cases ty with
    | i w =>
      simp only [opReads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr'
      simp only [execOp, Regs.int_ag hr'.1, Regs.int_ag hr'.2]
      split
      · exact fin _ _ _
      · exact trivial
    | ptr => exact trivial
  | cast r op src dst a =>
    simp only [opReads, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hr'
    simp only [execOp, hr']
    split
    · split
      · exact fin _ _ _
      · exact trivial
    · exact trivial
  | gep r b off =>
    simp only [opReads, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hr'
    simp only [execOp, hr']
    split
    · exact fin _ _ _
    · exact trivial
  | gepDyn r b i =>
    simp only [opReads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr'
    simp only [execOp, hr'.1, hr'.2]
    split
    · exact fin _ _ _
    · exact fin _ _ _
    · exact fin _ _ _
    · exact trivial
  | load r ty p =>
    simp only [opReads, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hr'
    simp only [execOp, hr']
    split
    · exact RefR.bind (RefR.refl _) fun a b hab => hab ▸ fin _ _ _
    · exact rfl
    · exact trivial
  | store v ty p =>
    simp only [opReads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr'
    simp only [execOp, hr'.1, hr'.2]
    split
    · exact RefR.bind (RefR.refl _) fun a b hab => hab ▸ ⟨h, rfl⟩
    · exact rfl
    · exact trivial
  | call r ty f args =>
    simp only [opReads, List.mem_map] at hr'
    simp only [execOp, mapM_regs_congr args (fun a ha => hr' a.1 ⟨a, ha, rfl⟩)]
    split
    · refine RefR.bind (RefR.refl _) fun a b hab => ?_
      subst hab
      split
      · exact fin _ _ _
      · exact trivial
    · exact trivial
  | callInd r ty fp args =>
    simp only [opReads, List.mem_cons, List.mem_map, forall_eq_or_imp] at hr'
    simp only [execOp, hr'.1, mapM_regs_congr args (fun a ha => hr'.2 a.1 ⟨a, ha, rfl⟩)]
    split
    · split
      · refine RefR.bind (RefR.refl _) fun a b hab => ?_
        subst hab
        split
        · exact fin _ _ _
        · exact trivial
      · exact rfl
    · exact rfl
    · exact trivial
  | addressof r s =>
    simp only [execOp]
    split
    · exact fin _ _ _
    · exact trivial
  | alloca r n =>
    simp only [opReads, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hr'
    simp only [execOp, hr']
    split
    · exact RefR.bind (RefR.refl _) fun a b hab => hab ▸ fin _ _ _
    · split
      · exact RefR.bind (RefR.refl _) fun a b hab => hab ▸ fin _ _ _
      · exact rfl
    · exact trivial
  | memcpy d s n =>
    simp only [opReads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr'
    simp only [execOp, hr'.1, hr'.2.1, hr'.2.2]
    split
    · split
      · exact ⟨h, rfl⟩
      · exact RefR.bind (RefR.refl _) fun a b hab => hab ▸ ⟨h, rfl⟩
    · split
      · exact ⟨h, rfl⟩
      · split
        · exact RefR.bind (RefR.refl _) fun a b hab => hab ▸ ⟨h, rfl⟩
        · exact rfl
    · exact rfl
    · exact trivial

/-- **Operations on registers that agree on what they read.** -/
theorem execOps_ag {T : MTy → TypeAttr} {call : CallOracle} {X : String → Prop} :
    ∀ (os : List MOp) {ri ro : Regs} (m : MemoryState), RegsAg X ri ro →
      (∀ o ∈ os, ∀ s ∈ opReads o, ¬ X s) →
      RefR (fun a b => RegsAg X a.1 b.1 ∧ a.2 = b.2) (execOps T call os (ri, m))
        (execOps T call os (ro, m))
  | [], _, _, m, h, _ => ⟨h, rfl⟩
  | o :: os, ri, ro, m, h, hr => by
    rw [execOps_cons, execOps_cons]
    refine RefR.bind (execOp_ag h m o (hr o (by simp))) fun a b ⟨hab, hm⟩ => ?_
    obtain ⟨ri', m'⟩ := a
    obtain ⟨ro', m''⟩ := b
    simp only at hm hab
    subst hm
    exact execOps_ag os m' hab fun o' ho' => hr o' (by simp [ho'])

/-! ## Frames above the depth -/

/-- No live object belongs to a frame deeper than the current depth. -/
def NLA (m : MemoryState) : Prop :=
  ∀ o ∈ m.objects, ∀ k, o.frame = some k → m.depth < k → o.live = false

/-- A call from a memory with `NLA` keeps the depth and `NLA`. -/
def OracleNLA (c : CallOracle) : Prop :=
  ∀ s a m r, c s a m = .ok r → NLA m → NLA r.1 ∧ r.1.depth = m.depth

theorem NLA.of_objects {m m' : MemoryState} (h : NLA m) (ho : m'.objects = m.objects)
    (hd : m'.depth = m.depth) : NLA m' := by
  intro o hoo k hk hlt
  rw [ho] at hoo; rw [hd] at hlt
  exact h o hoo k hk hlt

theorem popFrame_nla {m : MemoryState} {d : Nat} (h : NLA m) (hd : m.depth = d + 1) :
    NLA (m.popFrame d) := by
  intro o ho k hk hlt
  simp only [MemoryState.popFrame, Array.mem_map] at ho hlt
  obtain ⟨o', ho', rfl⟩ := ho
  by_cases hf : o'.frame = some (d + 1)
  · simp [hf]
  · simp only [hf, ite_false] at hk ⊢
    have : k ≠ d + 1 := fun he => hf (he ▸ hk)
    exact h o' ho' k hk (by omega)

/-- On a memory with `NLA`, the frame pushed and popped by a call that allocates nothing leaves
    the memory unchanged. -/
theorem popFrame_depth_nla {m : MemoryState} (h : NLA m) :
    ({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth = m := by
  have hobj : m.objects.map (fun o => if o.frame = some (m.depth + 1) then { o with live := false }
      else o) = m.objects := by
    apply Array.ext'
    rw [Array.toList_map]
    conv => rhs; rw [← List.map_id m.objects.toList]
    apply List.map_congr_left
    intro o ho
    split
    · rename_i hf
      have hl := h o (Array.mem_toList_iff.mp ho) (m.depth + 1) hf (by omega)
      cases o; simp_all
    · rfl
  cases m
  simp only [MemoryState.popFrame] at hobj ⊢
  rw [hobj]

theorem callMem_nla {m : MemoryState} (h : NLA m) : callMem m = m := popFrame_depth_nla h

/-! ## Memory operations and the depth -/

theorem checkAccess_depth (m : MemoryState) (d : Nat) (p : Pointer) (n : UInt64) :
    ({ m with depth := d } : MemoryState).checkAccess p n = m.checkAccess p n := by
  unfold MemoryState.checkAccess; rfl

theorem llvmLoad_depth (m : MemoryState) (d : Nat) (p : Pointer) (t : TypeAttr) :
    ({ m with depth := d } : MemoryState).llvmLoad p t = m.llvmLoad p t := by
  unfold MemoryState.llvmLoad MemoryState.load MemoryState.hasPoison MemoryState.loadPoison
    MemoryState.loadByte MemoryState.checkAccess MemoryState.byte MemoryState.ptrOfByte
    MemoryState.decode
  rfl

theorem store_depth (m : MemoryState) (d : Nat) (p : Pointer) (val poison : ByteArray)
    (h : poison.size = val.size) :
    ({ m with depth := d } : MemoryState).store p val poison h =
      (m.store p val poison h).map fun m' => { m' with depth := d } := by
  rw [MemoryState.store_eq, MemoryState.store_eq, checkAccess_depth]
  cases m.checkAccess p val.size.toUInt64 <;> rfl

theorem storeInt_depth {n : Nat} (m : MemoryState) (d : Nat) (p : Pointer) (v : LLVM.Int n) :
    ({ m with depth := d } : MemoryState).storeInt p v =
      (m.storeInt p v).map fun m' => { m' with depth := d } := by
  cases v <;> simp only [MemoryState.storeInt, MemoryState.empoison, MemoryState.storeBits] <;>
    apply store_depth

/-- A loop whose steps commute with `g` commutes with `g`. -/
theorem foldlM_map {α β : Type} (g : β → β) {f : β → α → Interp β}
    (hf : ∀ b a, f (g b) a = (f b a).map g) :
    ∀ (l : List α) (b : β), l.foldlM f (g b) = (l.foldlM f b).map g
  | [], _ => rfl
  | a :: l, b => by
    rw [List.foldlM_cons, List.foldlM_cons, hf]
    cases f b a with
    | ok b' => exact foldlM_map g hf l b'
    | ub _ => rfl
    | fail _ => rfl

theorem llvmStore_depth (m : MemoryState) (d : Nat) (p : Pointer) (v : RuntimeValue) :
    ({ m with depth := d } : MemoryState).llvmStore p v =
      (m.llvmStore p v).map fun m' => { m' with depth := d } := by
  unfold MemoryState.llvmStore
  split
  · rfl
  · split
    · apply storeInt_depth
    · apply store_depth
    · apply store_depth
    · apply store_depth
    · split
      · rfl
      · rw [← Array.foldlM_toList, ← Array.foldlM_toList]
        exact foldlM_map (fun m' : MemoryState => { m' with depth := d })
          (fun b a => storeInt_depth b d _ _) _ m
    · rfl

theorem copyLoop_objects (dst src : Pointer) : ∀ (l : List Nat) {m m' : MemoryState},
    copyLoop dst src l m = .ok m' → m'.objects = m.objects ∧ m'.depth = m.depth
  | [], m, m', h => by cases h; exact ⟨rfl, rfl⟩
  | i :: is, m, m', h => by
    simp only [copyLoop] at h
    obtain ⟨v, -, h2⟩ := Interp.bind_eq_ok h
    obtain ⟨m1, h3, h4⟩ := Interp.bind_eq_ok h2
    obtain ⟨ho, -, -, hd⟩ := MemoryState.llvmStore_objects h3
    obtain ⟨ho', hd'⟩ := copyLoop_objects dst src is h4
    exact ⟨ho'.trans ho, hd'.trans hd⟩

theorem memcpy_objects {m m' : MemoryState} {dst src : Pointer} {len : Nat}
    (h : m.memcpy dst src len = .ok m') : m'.objects = m.objects ∧ m'.depth = m.depth := by
  by_cases hov : dst.address.toNat ≠ src.address.toNat ∧ dst.address.toNat < src.address.toNat + len ∧
      src.address.toNat < dst.address.toNat + len
  · unfold MemoryState.memcpy at h
    simp [hov] at h
  · rw [memcpy_eq m dst src len hov] at h
    exact copyLoop_objects dst src _ h

theorem alloc_nla {m m' : MemoryState} {n : UInt64} {p : Pointer} (hm : NLA m)
    (h : m.alloc n (some m.depth) = .ok (m', p)) : NLA m' ∧ m'.depth = m.depth := by
  unfold MemoryState.alloc at h
  dsimp only at h
  split at h
  · cases h
  · simp only [pure, Interp.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    refine ⟨?_, rfl⟩
    intro o ho k hk hlt
    simp only [Array.mem_push] at ho
    rcases ho with ho | rfl
    · exact hm o ho k hk hlt
    · simp only [Option.some.injEq] at hk
      simp only at hlt
      omega

/-- **One operation keeps the depth and `NLA`**, under an oracle that keeps them. -/
theorem execOp_nla {T : MTy → TypeAttr} {call : CallOracle} (hc : OracleNLA call) (o : MOp)
    {regs regs' : Regs} {m m' : MemoryState} (h : execOp T call o (regs, m) = .ok (regs', m'))
    (hm : NLA m) : NLA m' ∧ m'.depth = m.depth := by
  have same : ∀ (r : Regs), Interp.ok (r, m) = (Interp.ok (regs', m') : Interp (Regs × MemoryState)) →
      NLA m' ∧ m'.depth = m.depth := by
    intro r he; cases he; exact ⟨hm, rfl⟩
  cases o with
  | const r ty v => cases ty <;> simp only [execOp] at h <;> first | exact same _ h | cases h
  | binop r op ty a b =>
    cases ty with
    | i w =>
      simp only [execOp] at h
      split at h
      · split at h
        · exact same _ h
        · exact absurd h binopFail_ne_ok
      · cases h
    | ptr => cases h
  | icmp r pred ty a b =>
    cases ty with
    | i w =>
      simp only [execOp] at h
      split at h
      · exact same _ h
      · cases h
    | ptr => cases h
  | cast r op src dst a =>
    simp only [execOp] at h
    split at h
    · split at h
      · exact same _ h
      · cases h
    · cases h
  | gep r b off =>
    simp only [execOp] at h
    split at h
    · exact same _ h
    · cases h
  | gepDyn r b i =>
    simp only [execOp] at h
    split at h
    · exact same _ h
    · exact same _ h
    · exact same _ h
    · cases h
  | load r ty p =>
    simp only [execOp] at h
    split at h
    · obtain ⟨v, -, h2⟩ := Interp.bind_eq_ok h
      exact same _ h2
    · cases h
    · cases h
  | store v ty p =>
    simp only [execOp] at h
    split at h
    · obtain ⟨m1, h1, h2⟩ := Interp.bind_eq_ok h
      cases h2
      obtain ⟨ho, -, -, hd⟩ := MemoryState.llvmStore_objects h1
      exact ⟨hm.of_objects ho hd, hd⟩
    · cases h
    · cases h
  | call r ty f args =>
    simp only [execOp] at h
    split at h
    · obtain ⟨⟨m1, rs⟩, h1, h2⟩ := Interp.bind_eq_ok h
      obtain ⟨hn, hd⟩ := hc _ _ _ _ h1 hm
      simp only at h2
      split at h2
      · cases h2; exact ⟨hn, hd⟩
      · cases h2
    · cases h
  | callInd r ty fp args =>
    simp only [execOp] at h
    split at h
    · split at h
      · obtain ⟨⟨m1, rs⟩, h1, h2⟩ := Interp.bind_eq_ok h
        obtain ⟨hn, hd⟩ := hc _ _ _ _ h1 hm
        simp only at h2
        split at h2
        · cases h2; exact ⟨hn, hd⟩
        · cases h2
      · cases h
    all_goals cases h
  | addressof r s =>
    simp only [execOp] at h
    split at h
    · exact same _ h
    · cases h
  | alloca r n =>
    simp only [execOp] at h
    split at h
    · obtain ⟨⟨m1, a⟩, h1, h2⟩ := Interp.bind_eq_ok h
      cases h2
      exact alloc_nla hm h1
    · split at h
      · obtain ⟨⟨m1, a⟩, h1, h2⟩ := Interp.bind_eq_ok h
        cases h2
        exact alloc_nla hm h1
      · cases h
    · cases h
  | memcpy d s n =>
    simp only [execOp] at h
    split at h
    · split at h
      · exact same _ h
      · obtain ⟨m1, h1, h2⟩ := Interp.bind_eq_ok h
        cases h2
        obtain ⟨ho, hd⟩ := memcpy_objects h1
        exact ⟨hm.of_objects ho hd, hd⟩
    · split at h
      · exact same _ h
      · split at h
        · obtain ⟨m1, h1, h2⟩ := Interp.bind_eq_ok h
          cases h2
          obtain ⟨ho, hd⟩ := memcpy_objects h1
          exact ⟨hm.of_objects ho hd, hd⟩
        · cases h
    · cases h
    · cases h

theorem execOps_nla {T : MTy → TypeAttr} {call : CallOracle} (hc : OracleNLA call) :
    ∀ (os : List MOp) {regs regs' : Regs} {m m' : MemoryState},
      execOps T call os (regs, m) = .ok (regs', m') → NLA m → NLA m' ∧ m'.depth = m.depth
  | [], _, _, _, _, h, hm => by cases h; exact ⟨hm, rfl⟩
  | o :: os, regs, regs', m, m', h, hm => by
    rw [execOps_cons] at h
    obtain ⟨⟨r1, m1⟩, h1, h2⟩ := Interp.bind_eq_ok h
    obtain ⟨hn1, hd1⟩ := execOp_nla hc o h1 hm
    obtain ⟨hn2, hd2⟩ := execOps_nla hc os h2 hn1
    exact ⟨hn2, hd2.trans hd1⟩

end PureVeir.Proof
