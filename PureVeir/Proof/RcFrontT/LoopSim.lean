module

public import PureVeir.Proof.RcFrontT.LoopRel
public import PureVeir.Proof.RcRet.Base
public import PureVeir.Proof.RcNumR.Inline
import all Veir.Interpreter.Memory

/-!
# The function with loops returns when the function with calls returns

The converse of `Loop/Sim.lean`. The run with loops has no fuel (`RcRet.runFrom`, the result at any fuel that suffices), so
the statements need no bound for it. The operations are the text of `Loop/Sim.lean` with `Con` for `Ref`.
`loop_con`: the function `loopFn f` over an oracle returns when `f` does over the oracles `O L` that answer the self calls.
-/

@[expose] public section

namespace PureVeir.Proof.Loop.Conv

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {c₁ c₂ : CallOracle} {φ : Nat → Nat} {m₁ m₂ : MemoryState}

/-! ## Operations -/

/-- **One operation**, on registers that agree on `P`, which has the names that it reads. -/
theorem execOp_sim (hc : RespC c₁ c₂) (hφ : SMono φ) (h : MR φ m₁ m₂) {P : String → Prop} {r₁ r₂ : Regs}
    (hr : ∀ s, P s → r₁ s = r₂ s) (o : MOp) (hrd : ∀ s ∈ opReads o, P s) {j : Nat} (hj : j ≤ m₁.depth)
    (ha : isAlloca o = true → j < m₁.depth) :
    Con (fun a b => (∀ s, P s ∨ opWrites o = some s → a.1 s = b.1 s) ∧ Res φ j m₁ a.2 b.2)
      (execOp T c₁ o (r₁, m₁)) (execOp T c₂ o (r₂, m₂)) := by
  have hr' : ∀ s ∈ opReads o, r₁ s = r₂ s := fun s hs => hr s (hrd s hs)
  have fin : ∀ (r : String) (v : RuntimeValue) (n₁ n₂ : MemoryState), opWrites o = some r → Res φ j m₁ n₁ n₂ →
      Con (fun a b => (∀ s, P s ∨ opWrites o = some s → a.1 s = b.1 s) ∧ Res φ j m₁ a.2 b.2)
        (Interp.ok (r₁.set r v, n₁) : Interp (Regs × MemoryState)) (Interp.ok (r₂.set r v, n₂)) := by
    intro r v n₁ n₂ hw hn
    refine .ok ⟨fun s hs => ?_, hn⟩
    simp only [Regs.set]
    split
    · rfl
    · rename_i hne
      rcases hs with hs | hs
      · exact hr s hs
      · rw [hw] at hs; cases hs; exact absurd rfl hne
  have keep : ∀ (n₁ n₂ : MemoryState), opWrites o = none → Res φ j m₁ n₁ n₂ →
      Con (fun a b => (∀ s, P s ∨ opWrites o = some s → a.1 s = b.1 s) ∧ Res φ j m₁ a.2 b.2)
        (Interp.ok (r₁, n₁) : Interp (Regs × MemoryState)) (Interp.ok (r₂, n₂)) := by
    intro n₁ n₂ hw hn
    refine .ok ⟨fun s hs => ?_, hn⟩
    rcases hs with hs | hs
    · exact hr s hs
    · rw [hw] at hs; cases hs
  have calls : ∀ (r : String) (s : ByteArray) (vs : List RuntimeValue), opWrites o = some r →
      Con (fun a b => (∀ s, P s ∨ opWrites o = some s → a.1 s = b.1 s) ∧ Res φ j m₁ a.2 b.2)
        (do let (m, rs) ← c₁ s vs.toArray m₁
            match rs.toList with
            | [rv] => return (r₁.set r rv, m)
            | _ => .fail none : Interp (Regs × MemoryState))
        (do let (m, rs) ← c₂ s vs.toArray m₂
            match rs.toList with
            | [rv] => return (r₂.set r rv, m)
            | _ => .fail none) := by
    intro r s vs hw
    refine Con.bind (hc s φ hφ vs.toArray m₁ m₂ h) ?_
    rintro ⟨n₁, rs₁⟩ ⟨n₂, rs₂⟩ ⟨h1, h2⟩
    simp only at h1; subst h1
    dsimp only
    split
    · exact fin _ _ _ _ hw ⟨h2.mr, h2.dep, h2.kl.le hj⟩
    · exact .fail
  have allo : ∀ (r : String) (n : UInt64), opWrites o = some r → j < m₁.depth →
      Con (fun a b => (∀ s, P s ∨ opWrites o = some s → a.1 s = b.1 s) ∧ Res φ j m₁ a.2 b.2)
        (do let (m', a) ← m₁.alloc n (some m₁.depth)
            return (r₁.set r (.addr (.val a)), m') : Interp (Regs × MemoryState))
        (do let (m', a) ← m₂.alloc n (some m₂.depth)
            return (r₂.set r (.addr (.val a)), m')) := by
    intro r n hw hlt
    refine Con.bind (alloc_con h (j := j) n (.inr ⟨rfl, rfl, hlt⟩)) ?_
    rintro ⟨n₁, a₁⟩ ⟨n₂, a₂⟩ ⟨h1, h2⟩
    simp only at h1; subst h1
    exact fin _ _ _ _ hw h2
  have cpy : ∀ (p q : Pointer) (n : Nat), opWrites o = none →
      Con (fun a b => (∀ s, P s ∨ opWrites o = some s → a.1 s = b.1 s) ∧ Res φ j m₁ a.2 b.2)
        (do let m' ← m₁.memcpy p q n
            return (r₁, m') : Interp (Regs × MemoryState))
        (do let m' ← m₂.memcpy p q n
            return (r₂, m')) := by
    intro p q n hw
    exact Con.bind (memcpy_con h (j := j) p q n) fun a b hab => keep _ _ hw hab
  cases o with
  | const r ty v =>
    cases ty with
    | i w => exact fin _ _ _ _ rfl h.res
    | ptr => exact .fail
  | binop r op ty a b =>
    cases ty with
    | i w =>
      simp only [opReads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr'
      simp only [execOp, Regs.int_ag hr'.1, Regs.int_ag hr'.2]
      split
      · split
        · exact fin _ _ _ _ rfl h.res
        · unfold binopFail; split
          · exact .ub
          · exact .fail
      · exact .fail
    | ptr => exact .fail
  | icmp r pred ty a b =>
    cases ty with
    | i w =>
      simp only [opReads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr'
      simp only [execOp, Regs.int_ag hr'.1, Regs.int_ag hr'.2]
      split
      · exact fin _ _ _ _ rfl h.res
      · exact .fail
    | ptr => exact .fail
  | cast r op src dst a =>
    simp only [opReads, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hr'
    simp only [execOp, hr', h.cast]
    split
    · split
      · exact fin _ _ _ _ rfl h.res
      · exact .fail
    · exact .fail
  | gep r b off =>
    simp only [opReads, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hr'
    simp only [execOp, hr']
    split
    · exact fin _ _ _ _ rfl h.res
    · exact .fail
  | gepDyn r b i =>
    simp only [opReads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr'
    simp only [execOp, hr'.1, hr'.2]
    split
    · exact fin _ _ _ _ rfl h.res
    · exact fin _ _ _ _ rfl h.res
    · exact fin _ _ _ _ rfl h.res
    · exact .fail
  | load r ty p =>
    simp only [opReads, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hr'
    simp only [execOp, hr', h.load]
    split
    · rename_i q _
      cases m₁.llvmLoad q (T ty) with
      | ok v => exact fin _ _ _ _ rfl h.res
      | fail e => exact .fail
      | ub e => exact .ub
    · exact .ub
    · exact .fail
  | store v ty p =>
    simp only [opReads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr'
    simp only [execOp, hr'.1, hr'.2]
    split
    · exact Con.bind (store_con h (j := j) _ _) fun a b hab => keep _ _ rfl hab
    · exact .ub
    · exact .fail
  | call r ty f args =>
    simp only [opReads, List.mem_map] at hr'
    simp only [execOp, mapM_regs_congr args (fun a ha => hr' a.1 ⟨a, ha, rfl⟩)]
    split
    · exact calls _ _ _ rfl
    · exact .fail
  | callInd r ty fp args =>
    simp only [opReads, List.mem_cons, List.mem_map, forall_eq_or_imp] at hr'
    simp only [execOp, hr'.1, mapM_regs_congr args (fun a ha => hr'.2 a.1 ⟨a, ha, rfl⟩), h.globalAt]
    split
    · split
      · exact calls _ _ _ rfl
      · exact .ub
    · exact .ub
    · exact .fail
  | addressof r s =>
    simp only [execOp, h.pointerToGlobal]
    split
    · exact fin _ _ _ _ rfl h.res
    · exact .fail
  | alloca r n =>
    have hlt := ha rfl
    simp only [opReads, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hr'
    simp only [execOp, hr']
    split
    · exact allo _ _ rfl hlt
    · split
      · exact allo _ _ rfl hlt
      · exact .ub
    · exact .fail
  | memcpy d s n =>
    simp only [opReads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr'
    simp only [execOp, hr'.1, hr'.2.1, hr'.2.2]
    split
    · split
      · exact keep _ _ rfl h.res
      · exact cpy _ _ _ rfl
    · split
      · exact keep _ _ rfl h.res
      · split
        · exact cpy _ _ _ rfl
        · exact .ub
    · exact .ub
    · exact .fail

/-- Operations that pass `scanO`: the registers agree on the names set. -/
theorem scan_sim (hc : RespC c₁ c₂) (hφ : SMono φ) : ∀ (os : List MOp) {av av' : List String} {r₁ r₂ : Regs}
    {m₁ m₂ : MemoryState}, scanO av os = some av' → (∀ s ∈ av, r₁ s = r₂ s) → MR φ m₁ m₂ →
    Con (fun a b => (∀ s ∈ av', a.1 s = b.1 s) ∧ Res φ m₁.depth m₁ a.2 b.2) (execOps T c₁ os (r₁, m₁))
      (execOps T c₂ os (r₂, m₂))
  | [], _, _, _, _, _, _, hs, hr, h => by
    cases hs; exact .ok ⟨hr, h.res⟩
  | o :: os, av, av', r₁, r₂, m₁, m₂, hs, hr, h => by
    simp only [scanO] at hs
    split at hs
    · rename_i hck
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hck
      rw [execOps_cons, execOps_cons]
      refine Con.bind (execOp_sim hc hφ h (P := (· ∈ av)) hr o hck.1 (Nat.le_refl _)
        (fun ha => by rw [hck.2] at ha; cases ha)) ?_
      rintro ⟨r₁', n₁⟩ ⟨r₂', n₂⟩ ⟨h1, h2⟩
      have ih := scan_sim hc hφ os hs (r₁ := r₁') (r₂ := r₂') (fun s hs => by
        rcases List.mem_append.1 hs with hs | hs
        · exact h1 s (.inr (by simpa using hs))
        · exact h1 s (.inl hs)) h2.mr
      refine ih.mono fun a b hab => ⟨hab.1, ?_⟩
      have h3 := hab.2
      have hd : n₁.depth = m₁.depth := h2.dep
      rw [hd] at h3
      exact h2.trans h3
    · cases hs

/-- The same operations on the same registers. -/
theorem execOps_same (hc : RespC c₁ c₂) (hφ : SMono φ) {j : Nat} : ∀ (os : List MOp) {r : Regs}
    {m₁ m₂ : MemoryState}, MR φ m₁ m₂ → j < m₁.depth →
    Con (fun a b => a.1 = b.1 ∧ Res φ j m₁ a.2 b.2) (execOps T c₁ os (r, m₁)) (execOps T c₂ os (r, m₂))
  | [], _, _, _, h, _ => .ok ⟨rfl, h.res⟩
  | o :: os, r, m₁, m₂, h, hj => by
    rw [execOps_cons, execOps_cons]
    refine Con.bind (execOp_sim hc hφ h (P := fun _ => True) (fun _ _ => rfl) o (fun _ _ => trivial)
      (Nat.le_of_lt hj) (fun _ => hj)) ?_
    rintro ⟨r₁', n₁⟩ ⟨r₂', n₂⟩ ⟨h1, h2⟩
    obtain rfl : r₁' = r₂' := funext fun s => h1 s (.inl trivial)
    have hd : n₁.depth = m₁.depth := h2.dep
    exact (execOps_same hc hφ os h2.mr (by rw [hd]; exact hj)).mono fun a b hab => ⟨hab.1, h2.trans hab.2⟩

/-! ## Exits -/

/-- The exit of a block does not change when the registers agree on the names that the terminator reads. -/
theorem termExit_ag {r₁ r₂ : Regs} (term : MTerm) (hr : ∀ s ∈ termReads term, r₁ s = r₂ s) :
    termExit r₁ term = termExit r₂ term := by
  cases term with
  | ret v =>
    obtain ⟨v, ty⟩ := v
    simp only [termExit, hr v (by simp [termReads])]
  | br l args => rfl
  | condBr c t ta e ea => simp only [termExit, hr c (by simp [termReads])]
  | switch v ty d cases =>
    cases ty with
    | ptr => rfl
    | i w => simp only [termExit, Regs.int_ag (hr v (by simp [termReads])) w]
  | unreachable => rfl

/-- The target and the arguments of a jump are those of the terminator. -/
theorem termExit_jump {r : Regs} {term : MTerm} {l : String} {args : List MArg}
    (h : termExit r term = .ok (.inr (l, args))) :
    l ∈ termTargets term ∧ ∀ a ∈ args, a.1 ∈ termReads term := by
  cases term with
  | ret v =>
    obtain ⟨v, ty⟩ := v
    simp only [termExit] at h
    split at h <;> simp at h
  | br l' args' =>
    simp only [termExit, Interp.ok.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [termTargets], fun a ha => List.mem_map.2 ⟨a, ha, rfl⟩⟩
  | condBr c t ta e ea =>
    simp only [termExit] at h
    split at h
    · simp only [Interp.ok.injEq, Sum.inr.injEq] at h
      split at h
      · cases h
        exact ⟨by simp [termTargets], fun a ha => by
          simp only [termReads, List.mem_cons, List.mem_append, List.mem_map]
          exact .inr (.inl ⟨a, ha, rfl⟩)⟩
      · cases h
        exact ⟨by simp [termTargets], fun a ha => by
          simp only [termReads, List.mem_cons, List.mem_append, List.mem_map]
          exact .inr (.inr ⟨a, ha, rfl⟩)⟩
    · cases h
    · cases h
  | switch v ty d cases =>
    cases ty with
    | ptr => cases h
    | i w =>
      simp only [termExit] at h
      split at h
      · rename_i x _
        simp only [Interp.ok.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, fun a ha => by cases ha⟩
        cases hf : cases.find? fun c => BitVec.ofNat w c.1 == x with
        | none => simp [termTargets]
        | some c =>
          simp only [termTargets, Option.map_some, Option.getD_some, List.mem_cons, List.mem_map]
          exact .inr ⟨c, List.mem_of_find?_eq_some hf, rfl⟩
      · cases h
      · cases h
  | unreachable => cases h


/-- The run without fuel, of a block that returns. -/
theorem lim_ret {c : CallOracle} {bs : List MBlock} {ops : List MOp} {term : MTerm} {r : Regs} {m : MemoryState}
    {s : Regs × MemoryState} {v : RuntimeValue} (h1 : execOps T c ops (r, m) = .ok s)
    (h2 : termExit s.1 term = .ok (.inl v)) : RcRet.runFrom T c bs 0 ops term r m = .ok (v, s.2) := by
  rw [RcRet.runFrom_succ T c bs 0 0, h1, Interp.bind_ok, h2]; rfl

/-- The run without fuel, of a block that jumps. -/
theorem lim_jump {c : CallOracle} {bs : List MBlock} {ops : List MOp} {term : MTerm} {r r' : Regs} {m : MemoryState}
    {s : Regs × MemoryState} {l : String} {args : List MArg} {b : MBlock} {vs : List RuntimeValue}
    (h1 : execOps T c ops (r, m) = .ok s) (h2 : termExit s.1 term = .ok (.inr (l, args)))
    (h3 : blockOf bs l = some b) (h4 : args.mapM (fun a => s.1 a.1) = some vs) (h5 : bindInto s.1 b.args vs = some r') :
    RcRet.runFrom T c bs 0 ops term r m = RcRet.runFrom T c bs 0 b.ops.toList b.term r' s.2 := by
  rw [RcRet.runFrom_succ T c bs 0 0, h1, Interp.bind_ok, h2, Interp.bind_ok]; simp only [h3, h4, h5]

/-! ## The same function -/

/-- The same blocks over two oracles. -/
theorem runFrom_same (hc : RespC c₁ c₂) (hφ : SMono φ) (bs : List MBlock) {j : Nat} :
    ∀ (g : Nat) (ops : List MOp) (term : MTerm) (r : Regs) {m₁ m₂ : MemoryState}, MR φ m₁ m₂ →
      j < m₁.depth → Con (fun a b => a.1 = b.1 ∧ Res φ j m₁ a.2 b.2) (RcRet.runFrom T c₁ bs 0 ops term r m₁)
        (runFrom T c₂ bs g ops term r m₂)
  | 0, _, _, _, _, _, _, _ => by simp only [runFrom]; exact .fail
  | g + 1, ops, term, r, m₁, m₂, h, hj => by
    intro x hx
    obtain ⟨⟨r₂, n₂⟩, h1, h2⟩ := run_ok hx
    obtain ⟨⟨r₁, n₁⟩, h3, h4, h5⟩ := execOps_same hc hφ ops h hj _ h1
    simp only at h4 h5; subst h4
    have hd : n₁.depth = m₁.depth := h5.dep
    rcases h2 with ⟨v, h6, rfl⟩ | ⟨l, args, b, vs, r', h6, h7, h8, h9, h10⟩
    · exact ⟨(v, n₁), lim_ret h3 h6, rfl, h5⟩
    · obtain ⟨a, h11, h12, h13⟩ := runFrom_same hc hφ bs g _ _ r' h5.mr (by rw [hd]; exact hj) _ h10
      exact ⟨a, (lim_jump h3 h6 h7 h8 h9).trans h11, h12, h5.trans h13⟩

/-- From the run of the blocks to the call. -/
theorem call_con (hφ : SMono φ) (h : MR φ m₁ m₂) {x y : Interp (RuntimeValue × MemoryState)}
    (hx : Con (fun a b => a.1 = b.1 ∧
      Res (upφ φ m₁.depth) m₁.depth { m₁ with depth := m₁.depth + 1 } a.2 b.2) x y) :
    Con (fun r₁ r₂ => r₁.2 = r₂.2 ∧ Res φ m₁.depth m₁ r₁.1 r₂.1)
      (do let (rv, m') ← x
          return (m'.popFrame m₁.depth, #[rv]) : Interp (MemoryState × Array RuntimeValue))
      (do let (rv, m') ← y
          return (m'.popFrame m₂.depth, #[rv])) := by
  refine Con.bind hx ?_
  rintro ⟨v₁, n₁⟩ ⟨v₂, n₂⟩ ⟨h1, h2⟩
  simp only at h1 h2; subst h1
  rcases call_resp hφ h (x := .ok (v₁, n₁)) (y := .ok (v₁, n₂)) (.ok ⟨rfl, h2⟩) with
    ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h3, h4, h5⟩
  · cases h
  · cases h
  · cases h3; cases h4; exact .ok h5

/-- **One function over two oracles.** -/
theorem runFunc_same (hc : RespC c₁ c₂) (g : Nat) (f : MFunc) :
    RespF (RcRet.runFuncCFG T c₁ 0 f) (runFuncCFG T c₂ g f) := by
  intro φ hφ a m₁ m₂ h
  unfold RcRet.runFuncCFG runFuncCFG
  cases f.blocks with
  | nil => exact .fail
  | cons b bs =>
    dsimp only
    cases bindArgs b.args a.toList with
    | none => exact .fail
    | some r => exact call_con hφ h (runFrom_same hc (upφ_mono hφ _) _ _ _ _ _ h.enter (Nat.lt_succ_self _))

/-! ## The function with loops -/

variable {f : MFunc} {b₀ : MBlock} {bs : List MBlock} {A : Avail} {O : Nat → CallOracle} {fu : Nat}

/-- **The run with jumps returns when the run with calls returns**, from one block. The second run has the oracle `O L`,
    which answers a call of `f` by a run of `f` over `O (L - 1)`, and not at all for `L = 0`. The induction is on the depth
    `L`, and for one depth on the fuel of the second run. -/
theorem runLoop_con (hB : f.blocks = b₀ :: bs) (hA0 : A.at b₀.label = some [])
    (hA : ∀ b ∈ b₀ :: bs, blockOK A b = true)
    (hst : ∀ b ∈ b₀ :: bs, b.label ≠ loopStart ∧ loopStart ∉ termTargets b.term)
    (hself : ∀ L a m, O (L + 1) (sym f.name) a m = runFuncCFG T (O L) fu f a m)
    (hzero : ∀ a m, O 0 (sym f.name) a m = .fail none) :
    ∀ (L : Nat), (∀ K ≤ L, RespC c₁ (O K)) → ∀ (g : Nat),
      ∀ b ∈ b₀ :: bs, ∀ av, A.at b.label = some av → ∀ (φ : Nat → Nat), SMono φ →
      ∀ (r₁ r₂ : Regs) (m₁ m₂ : MemoryState), MR φ m₁ m₂ → NF m₁ →
      (∀ s ∈ b.args.map (·.1) ++ av, r₁ s = r₂ s) →
      Con (fun a b => a.1 = b.1 ∧ Res φ m₁.depth m₁ a.2 b.2)
        (RcRet.runFrom T c₁ (loopBs f.name b₀ bs) 0 (loopBlock f.name b₀.label (b₀ :: bs) b).ops.toList
          (loopBlock f.name b₀.label (b₀ :: bs) b).term r₁ m₁)
        (runFrom T (O L) (b₀ :: bs) g b.ops.toList b.term r₂ m₂) := by
  intro L
  induction L with
  | zero => ?_
  | succ K ihL => ?_
  all_goals
    intro hO g
    induction g with
    | zero => intro b _ av _ φ _ r₁ r₂ m₁ m₂ _ _ _; simp only [runFrom]; exact .fail
    | succ g ihg => ?_
    intro b hb av hav φ hφ r₁ r₂ m₁ m₂ h hnf hr x hx
    obtain ⟨av', hs, hrd, htg⟩ := blockOK_iff (hA b hb) hav
    have hcL := hO _ (Nat.le_refl _)
    obtain ⟨⟨q₂, n₂⟩, h1, h2⟩ := run_ok hx
    cases ht : tailArgs f.name (b₀ :: bs) b with
    | none =>
      have e : loopBlock f.name b₀.label (b₀ :: bs) b = b := by unfold loopBlock; rw [ht]
      rw [e]
      obtain ⟨⟨q₁, n₁⟩, h3, h4, h5⟩ := scan_sim hcL hφ _ hs hr h _ h1
      dsimp only at h4 h5 h2
      have hd : n₁.depth = m₁.depth := h5.dep
      have hte := termExit_ag b.term fun s hs => h4 s (hrd s hs)
      rcases h2 with ⟨v, h6, rfl⟩ | ⟨l, args, b', vs, p₂, h6, h7, h8, h9, h10⟩
      · exact ⟨(v, n₁), lim_ret h3 (hte.trans h6), rfl, h5⟩
      · obtain ⟨hl, ha⟩ := termExit_jump h6
        obtain ⟨al, hal, hsub⟩ := htg l hl
        have hls : l ≠ loopStart := fun he => (hst b hb).2 (he ▸ hl)
        have hb' : b' ∈ b₀ :: bs := List.mem_of_find?_eq_some h7
        have hlb : b'.label = l := by simpa using List.find?_some h7
        have hlen := bindInto_length h9
        obtain ⟨p₁, hp₁⟩ := bindInto_some q₁ b'.args vs hlen
        obtain ⟨a, h11, h12, h13⟩ := ihg b' hb' al (hlb ▸ hal) φ hφ p₁ p₂ n₁ n₂ h5.mr
          (hnf.res h5 (Nat.le_refl _)) (fun s hs => bindInto_agree _ _ hp₁ h9 s (by
            rcases List.mem_append.1 hs with hs | hs
            · exact .inl hs
            · exact .inr (h4 s (hsub s hs)))) _ h10
        refine ⟨a, (lim_jump (b := loopBlock f.name b₀.label (b₀ :: bs) b') (r' := p₁) h3 (hte.trans h6)
          (by rw [blockOf_loop hls, h7]; rfl)
          ((mapM_regs_congr args fun a h3 => h4 a.1 (hrd _ (ha a h3))).trans h8)
          (by rw [loopBlock_args]; exact hp₁)).trans h11, h12, ?_⟩
        rw [hd] at h13
        exact h5.trans h13
    | some args => ?_
    obtain ⟨pre, r, ty, hop, hpop, hret⟩ := tailArgs_some ht
    have e1 : (loopBlock f.name b₀.label (b₀ :: bs) b).ops.toList = pre := by unfold loopBlock; rw [ht]; exact hpop
    have e2 : (loopBlock f.name b₀.label (b₀ :: bs) b).term = .br b₀.label args := by unfold loopBlock; rw [ht]
    rw [hop] at hs
    obtain ⟨a1, hs1, hrd1⟩ := scanO_concat pre hs
    rw [hop, execOps_concat] at h1
    obtain ⟨⟨q₃, n₃⟩, h1a, h1b⟩ := Interp.bind_eq_ok h1
    simp only [execOp] at h1b
    split at h1b
    rotate_left
    · cases h1b
    rename_i vs hvs
    obtain ⟨⟨k₂, rs⟩, hcall, h1c⟩ := Interp.bind_eq_ok h1b
  · rw [hzero] at hcall; cases hcall
  · rw [hself K] at hcall
    obtain ⟨⟨q₁, n₁⟩, h3, h4, h5⟩ := scan_sim hcL hφ _ hs1 hr h _ h1a
    dsimp only at h4 h5
    have hd : n₁.depth = m₁.depth := h5.dep
    have hnf' : NF n₁ := hnf.res h5 (Nat.le_refl _)
    unfold runFuncCFG at hcall
    rw [hB] at hcall
    dsimp only at hcall
    rw [bindArgs_eq] at hcall
    split at hcall
    rotate_left
    · cases hcall
    rename_i p₂ hp₂
    obtain ⟨⟨v₂, k₃⟩, h6, h7⟩ := Interp.bind_eq_ok hcall
    have hlen := bindInto_length hp₂
    obtain ⟨p₁, hp₁⟩ := bindInto_some q₁ b₀.args vs hlen
    obtain ⟨⟨v₁, k₁⟩, h8, h9, h10⟩ := ihL (fun K' hK => hO K' (by omega)) fu b₀ (by simp) [] hA0 (jmpφ φ n₁.depth)
      (jmpφ_mono hφ _) p₁ p₂ n₁ _ (h5.mr.jump hnf') hnf'
      (fun s hs => bindInto_agree _ _ hp₁ hp₂ s (.inl (by simpa using hs))) _ h6
    dsimp only at h9 h10; subst h9
    cases h7
    cases h1c
    -- the calling block returns the value of the call
    have hrun := retsB_run (T := T) (O (K + 1)) (b₀ :: bs) (k₃.popFrame n₃.depth) v₁ (b₀ :: bs).length
      (g + 1 + (b₀ :: bs).length) b.term r (q₃.set r v₁) hret (Regs.set_same _ _ _) (by omega)
    have hx' : runFrom T (O (K + 1)) (b₀ :: bs) (g + 1) [] b.term (q₃.set r v₁) (k₃.popFrame n₃.depth) = .ok x := by
      rw [runFrom_split, hop, execOps_concat, h1a] at hx
      rw [← hx, Interp.bind_ok]
      simp only [execOp, hvs]
      rw [hself K]
      unfold runFuncCFG
      rw [hB]
      dsimp only
      rw [bindArgs_eq, hp₂]
      dsimp only
      rw [h6]
      rfl
    rcases runFrom_fuel T (O (K + 1)) (b₀ :: bs) (g + 1) (b₀ :: bs).length [] b.term (q₃.set r v₁)
      (k₃.popFrame n₃.depth) with h11 | h11
    · rw [hx'] at h11; cases h11
    rw [hx', hrun] at h11
    cases h11
    have hk : k₁.depth = n₁.depth := h10.dep
    have h12 := h10.mr
    rw [← hk] at h12
    have h13 := h12.back (hnf'.res h10 (Nat.le_refl _)) hφ
    rw [hk, ← h5.mr.depth] at h13
    have h14 : Res φ n₁.depth n₁ k₁ (k₃.popFrame n₃.depth) := ⟨h13, h10.dep, h10.kl⟩
    rw [hd] at h14
    refine ⟨(v₁, k₁), ?_, rfl, h5.trans h14⟩
    rw [e1, e2]
    refine (lim_jump (b := loopBlock f.name b₀.label (b₀ :: bs) b₀) (l := b₀.label) (args := args) (r' := p₁) h3 rfl ?_
      ((mapM_regs_congr args fun a h3 => h4 a.1 (hrd1 _ (List.mem_map.2 ⟨a, h3, rfl⟩))).trans hvs)
      (by rw [loopBlock_args]; exact hp₁)).trans h8
    rw [blockOf_loop (hst b₀ (by simp)).1]; simp [blockOf]

/-- **The function with loops returns when the function with calls returns.** -/
theorem loop_con (hck : loopOK f = true) {L : Nat} (hO : ∀ K ≤ L, RespC c₁ (O K))
    (hself : f.name ∉ loopSkip → ∀ L a m, O (L + 1) (sym f.name) a m = runFuncCFG T (O L) fu f a m)
    (hzero : f.name ∉ loopSkip → ∀ a m, O 0 (sym f.name) a m = .fail none) (g : Nat) :
    RespF (RcRet.runFuncCFG T c₁ 0 (loopFn f)) (runFuncCFG T (O L) g f) := by
  by_cases he : loopFn f = f
  · rw [he]; exact runFunc_same (hO L (Nat.le_refl _)) g f
  simp only [loopOK, Bool.or_eq_true, decide_eq_true_eq, he, false_or, Bool.and_eq_true] at hck
  obtain ⟨hst, hav⟩ := hck
  cases hB : f.blocks with
  | nil => exact absurd (by unfold loopFn; rw [hB]) he
  | cons b₀ bs =>
    rw [hB] at hst hav
    have hname : f.name ∉ loopSkip := fun hs => he (by unfold loopFn; rw [hB]; dsimp only; rw [ite_eq_left hs])
    have hbl : (loopFn f).blocks = loopBs f.name b₀ bs := by
      unfold loopFn at he ⊢
      rw [hB] at he ⊢
      dsimp only at he ⊢
      rw [ite_eq_right hname] at he ⊢
      split at he
      · rename_i h; rw [ite_eq_left h]; rfl
      · exact absurd rfl he
    obtain ⟨hnd, hst⟩ := startOK_iff hst
    simp only [availB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hav
    intro φ hφ a m₁ m₂ h
    unfold RcRet.runFuncCFG runFuncCFG
    rw [hbl, hB]
    dsimp only [loopBs]
    rw [bindArgs_eq, bindArgs_eq]
    have hll : (loopArgs b₀.args).length = b₀.args.length := by simp [loopArgs]
    by_cases hlen : b₀.args.length = a.toList.length
    · obtain ⟨p₁, hp₁⟩ := bindInto_some (fun _ => none) (loopArgs b₀.args) a.toList (hll.trans hlen)
      obtain ⟨p₂, hp₂⟩ := bindInto_some (fun _ => none) b₀.args a.toList hlen
      obtain ⟨p₃, hp₃⟩ := bindInto_some p₁ b₀.args a.toList hlen
      rw [hp₁, hp₂]
      refine call_con hφ h ?_
      have key := (runLoop_con (T := T) (c₁ := c₁) hB hav.1 hav.2 hst (hself hname) (hzero hname) L hO g b₀ (by simp)
        [] hav.1 _ (upφ_mono hφ _) p₃ p₂ _ _ h.enter (NF.enter h.nla)
        fun s hs => bindInto_agree _ _ hp₃ hp₂ s (.inl (by simpa using hs))).mono fun a b hab =>
          (⟨hab.1, hab.2.mr, hab.2.dep, hab.2.kl.le (Nat.le_succ _)⟩ : a.1 = b.1 ∧
            Res (upφ φ m₁.depth) m₁.depth { m₁ with depth := m₁.depth + 1 } a.2 b.2)
      intro x hx
      obtain ⟨y, h1, h2⟩ := key x hx
      refine ⟨y, (lim_jump (b := loopBlock f.name b₀.label (b₀ :: bs) b₀) (l := b₀.label) (args := loopArgs b₀.args)
        (r' := p₃) (s := (p₁, _)) rfl rfl ?_ (bindInto_read _ _ hnd hp₁) (by rw [loopBlock_args]; exact hp₃)).trans h1, h2⟩
      show blockOf (loopBs f.name b₀ bs) b₀.label = _
      rw [blockOf_loop (hst b₀ (by simp)).1]; simp [blockOf]
    · rw [bindInto_none _ b₀.args _ hlen]; exact .fail

end PureVeir.Proof.Loop.Conv
