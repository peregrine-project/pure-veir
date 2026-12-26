module

public import PureVeir.Proof.Loop.Rel
public import PureVeir.Proof.Loop.Check
import all Veir.Interpreter.Memory

/-!
# A function with loops and the function with calls

`runFunc_same`: one function, run over two oracles that keep the relation, keeps it.
`loop_resp`: `loopFn f` over an oracle, and `f` over an oracle that answers a call of `f` by a run of `f`, one
level deeper for each jump.
-/

@[expose] public section

namespace PureVeir.Proof.Loop

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {c₁ c₂ : CallOracle} {φ : Nat → Nat} {m₁ m₂ : MemoryState}

/-! ## Operations -/

/-- **One operation**, on registers that agree on `P`, which has the names that it reads. -/
theorem execOp_sim (hc : RespO c₁ c₂) (hφ : SMono φ) (h : MR φ m₁ m₂) {P : String → Prop} {r₁ r₂ : Regs}
    (hr : ∀ s, P s → r₁ s = r₂ s) (o : MOp) (hrd : ∀ s ∈ opReads o, P s) {j : Nat} (hj : j ≤ m₁.depth)
    (ha : isAlloca o = true → j < m₁.depth) :
    Ref (fun a b => (∀ s, P s ∨ opWrites o = some s → a.1 s = b.1 s) ∧ Res φ j m₁ a.2 b.2)
      (execOp T c₁ o (r₁, m₁)) (execOp T c₂ o (r₂, m₂)) := by
  have hr' : ∀ s ∈ opReads o, r₁ s = r₂ s := fun s hs => hr s (hrd s hs)
  have fin : ∀ (r : String) (v : RuntimeValue) (n₁ n₂ : MemoryState), opWrites o = some r → Res φ j m₁ n₁ n₂ →
      Ref (fun a b => (∀ s, P s ∨ opWrites o = some s → a.1 s = b.1 s) ∧ Res φ j m₁ a.2 b.2)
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
      Ref (fun a b => (∀ s, P s ∨ opWrites o = some s → a.1 s = b.1 s) ∧ Res φ j m₁ a.2 b.2)
        (Interp.ok (r₁, n₁) : Interp (Regs × MemoryState)) (Interp.ok (r₂, n₂)) := by
    intro n₁ n₂ hw hn
    refine .ok ⟨fun s hs => ?_, hn⟩
    rcases hs with hs | hs
    · exact hr s hs
    · rw [hw] at hs; cases hs
  have calls : ∀ (r : String) (s : ByteArray) (vs : List RuntimeValue), opWrites o = some r →
      Ref (fun a b => (∀ s, P s ∨ opWrites o = some s → a.1 s = b.1 s) ∧ Res φ j m₁ a.2 b.2)
        (do let (m, rs) ← c₁ s vs.toArray m₁
            match rs.toList with
            | [rv] => return (r₁.set r rv, m)
            | _ => .fail none : Interp (Regs × MemoryState))
        (do let (m, rs) ← c₂ s vs.toArray m₂
            match rs.toList with
            | [rv] => return (r₂.set r rv, m)
            | _ => .fail none) := by
    intro r s vs hw
    refine Ref.bind (hc s φ hφ vs.toArray m₁ m₂ h) ?_
    rintro ⟨n₁, rs₁⟩ ⟨n₂, rs₂⟩ ⟨h1, h2⟩
    simp only at h1; subst h1
    dsimp only
    split
    · exact fin _ _ _ _ hw ⟨h2.mr, h2.dep, h2.kl.le hj⟩
    · exact .fail
  have allo : ∀ (r : String) (n : UInt64), opWrites o = some r → j < m₁.depth →
      Ref (fun a b => (∀ s, P s ∨ opWrites o = some s → a.1 s = b.1 s) ∧ Res φ j m₁ a.2 b.2)
        (do let (m', a) ← m₁.alloc n (some m₁.depth)
            return (r₁.set r (.addr (.val a)), m') : Interp (Regs × MemoryState))
        (do let (m', a) ← m₂.alloc n (some m₂.depth)
            return (r₂.set r (.addr (.val a)), m')) := by
    intro r n hw hlt
    refine Ref.bind (h.alloc (j := j) n (.inr ⟨rfl, rfl, hlt⟩)) ?_
    rintro ⟨n₁, a₁⟩ ⟨n₂, a₂⟩ ⟨h1, h2⟩
    simp only at h1; subst h1
    exact fin _ _ _ _ hw h2
  have cpy : ∀ (p q : Pointer) (n : Nat), opWrites o = none →
      Ref (fun a b => (∀ s, P s ∨ opWrites o = some s → a.1 s = b.1 s) ∧ Res φ j m₁ a.2 b.2)
        (do let m' ← m₁.memcpy p q n
            return (r₁, m') : Interp (Regs × MemoryState))
        (do let m' ← m₂.memcpy p q n
            return (r₂, m')) := by
    intro p q n hw
    exact Ref.bind (h.memcpy (j := j) p q n) fun a b hab => keep _ _ hw hab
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
    · exact Ref.bind (h.store (j := j) _ _) fun a b hab => keep _ _ rfl hab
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
theorem scan_sim (hc : RespO c₁ c₂) (hφ : SMono φ) : ∀ (os : List MOp) {av av' : List String} {r₁ r₂ : Regs}
    {m₁ m₂ : MemoryState}, scanO av os = some av' → (∀ s ∈ av, r₁ s = r₂ s) → MR φ m₁ m₂ →
    Ref (fun a b => (∀ s ∈ av', a.1 s = b.1 s) ∧ Res φ m₁.depth m₁ a.2 b.2) (execOps T c₁ os (r₁, m₁))
      (execOps T c₂ os (r₂, m₂))
  | [], _, _, _, _, _, _, hs, hr, h => by
    cases hs; exact .ok ⟨hr, h.res⟩
  | o :: os, av, av', r₁, r₂, m₁, m₂, hs, hr, h => by
    simp only [scanO] at hs
    split at hs
    · rename_i hck
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hck
      rw [execOps_cons, execOps_cons]
      refine Ref.bind (execOp_sim hc hφ h (P := (· ∈ av)) hr o hck.1 (Nat.le_refl _)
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
theorem execOps_same (hc : RespO c₁ c₂) (hφ : SMono φ) {j : Nat} : ∀ (os : List MOp) {r : Regs}
    {m₁ m₂ : MemoryState}, MR φ m₁ m₂ → j < m₁.depth →
    Ref (fun a b => a.1 = b.1 ∧ Res φ j m₁ a.2 b.2) (execOps T c₁ os (r, m₁)) (execOps T c₂ os (r, m₂))
  | [], _, _, _, h, _ => .ok ⟨rfl, h.res⟩
  | o :: os, r, m₁, m₂, h, hj => by
    rw [execOps_cons, execOps_cons]
    refine Ref.bind (execOp_sim hc hφ h (P := fun _ => True) (fun _ _ => rfl) o (fun _ _ => trivial)
      (Nat.le_of_lt hj) (fun _ => hj)) ?_
    rintro ⟨r₁', n₁⟩ ⟨r₂', n₂⟩ ⟨h1, h2⟩
    obtain rfl : r₁' = r₂' := funext fun s => h1 s (.inl trivial)
    have hd : n₁.depth = m₁.depth := h2.dep
    exact (execOps_same hc hφ os h2.mr (by rw [hd]; exact hj)).mono fun a b hab => ⟨hab.1, h2.trans hab.2⟩

/-! ## Blocks -/

/-- A run of a block: its operations, then its terminator. -/
theorem runFrom_split (c : CallOracle) (bs : List MBlock) (n : Nat) (ops : List MOp) (term : MTerm) (r : Regs)
    (m : MemoryState) : runFrom T c bs (n + 1) ops term r m =
      (execOps T c ops (r, m) >>= fun s => runFrom T c bs (n + 1) [] term s.1 s.2) := by
  simp only [runFrom]
  cases execOps T c ops (r, m) with
  | ok s => rfl
  | fail e => rfl
  | ub e => rfl

/-- The jump of `runFrom`. -/
def jumpTo (T : MTy → TypeAttr) (c : CallOracle) (bs : List MBlock) (n : Nat) (r : Regs) (m : MemoryState)
    (l : String) (args : List MArg) : Interp (RuntimeValue × MemoryState) :=
  match blockOf bs l, args.mapM (fun a => r a.1) with
  | some b, some vs =>
    match bindInto r b.args vs with
    | some r' => runFrom T c bs n b.ops.toList b.term r' m
    | none => .fail none
  | _, _ => .fail none

/-- The terminators on two register files that agree on the names read, given the jumps. -/
theorem term_sim {R : RuntimeValue × MemoryState → RuntimeValue × MemoryState → Prop} {bs₁ bs₂ : List MBlock}
    {n₁ n₂ : Nat} {r₁ r₂ : Regs} {a₁ a₂ : MemoryState} (term : MTerm)
    (hr : ∀ s ∈ termReads term, r₁ s = r₂ s) (hret : ∀ v, R (v, a₁) (v, a₂))
    (hj : ∀ l ∈ termTargets term, ∀ args : List MArg, (∀ a ∈ args, a.1 ∈ termReads term) →
      Ref R (jumpTo T c₁ bs₁ n₁ r₁ a₁ l args) (jumpTo T c₂ bs₂ n₂ r₂ a₂ l args)) :
    Ref R (runFrom T c₁ bs₁ (n₁ + 1) [] term r₁ a₁) (runFrom T c₂ bs₂ (n₂ + 1) [] term r₂ a₂) := by
  cases term with
  | ret v =>
    obtain ⟨v, ty⟩ := v
    have h1 := hr v (by simp [termReads])
    show Ref R (match r₁ v with | some rv => .ok (rv, a₁) | none => .fail none)
      (match r₂ v with | some rv => .ok (rv, a₂) | none => .fail none)
    rw [h1]
    cases r₂ v with
    | some rv => exact .ok (hret rv)
    | none => exact .fail
  | br l args => exact hj l (by simp [termTargets]) args fun a ha => List.mem_map.2 ⟨a, ha, rfl⟩
  | condBr c t ta e ea =>
    have h1 := hr c (by simp [termReads])
    show Ref R (match r₁ c with
        | some (.int 1 (.val b)) => if b = 1 then jumpTo T c₁ bs₁ n₁ r₁ a₁ t ta else jumpTo T c₁ bs₁ n₁ r₁ a₁ e ea
        | some (.int 1 .poison) => .ub none
        | _ => .fail none)
      (match r₂ c with
        | some (.int 1 (.val b)) => if b = 1 then jumpTo T c₂ bs₂ n₂ r₂ a₂ t ta else jumpTo T c₂ bs₂ n₂ r₂ a₂ e ea
        | some (.int 1 .poison) => .ub none
        | _ => .fail none)
    rw [h1]
    split
    · split
      · exact hj t (by simp [termTargets]) ta fun a ha => by
          simp only [termReads, List.mem_cons, List.mem_append, List.mem_map]
          exact .inr (.inl ⟨a, ha, rfl⟩)
      · exact hj e (by simp [termTargets]) ea fun a ha => by
          simp only [termReads, List.mem_cons, List.mem_append, List.mem_map]
          exact .inr (.inr ⟨a, ha, rfl⟩)
    · exact .ub
    · exact .fail
  | switch v ty d cases =>
    cases ty with
    | ptr => exact .fail
    | i w =>
      have h1 := Regs.int_ag (hr v (by simp [termReads])) w
      show Ref R (match r₁.int v w with
          | some (.val x) => jumpTo T c₁ bs₁ n₁ r₁ a₁ (((cases.find? fun c => BitVec.ofNat w c.1 == x).map (·.2)).getD d) []
          | some .poison => .ub none
          | none => .fail none)
        (match r₂.int v w with
          | some (.val x) => jumpTo T c₂ bs₂ n₂ r₂ a₂ (((cases.find? fun c => BitVec.ofNat w c.1 == x).map (·.2)).getD d) []
          | some .poison => .ub none
          | none => .fail none)
      rw [h1]
      split
      · rename_i x _
        refine hj _ ?_ [] fun a ha => by cases ha
        cases hf : cases.find? fun c => BitVec.ofNat w c.1 == x with
        | none => simp [termTargets]
        | some c =>
          simp only [termTargets, Option.map_some, Option.getD_some, List.mem_cons, List.mem_map]
          exact .inr ⟨c, List.mem_of_find?_eq_some hf, rfl⟩
      · exact .ub
      · exact .fail
  | unreachable => exact .ub

/-- The same blocks over two oracles. -/
theorem runFrom_same (hc : RespO c₁ c₂) (hφ : SMono φ) (bs : List MBlock) {j : Nat} :
    ∀ (g g' : Nat), g ≤ g' → ∀ (ops : List MOp) (term : MTerm) (r : Regs) {m₁ m₂ : MemoryState}, MR φ m₁ m₂ →
      j < m₁.depth → Ref (fun a b => a.1 = b.1 ∧ Res φ j m₁ a.2 b.2) (runFrom T c₁ bs g ops term r m₁)
        (runFrom T c₂ bs g' ops term r m₂)
  | 0, _, _, _, _, _, _, _, _, _ => .fail
  | g + 1, 0, h, _, _, _, _, _, _, _ => absurd h (Nat.not_succ_le_zero g)
  | g + 1, g' + 1, hg, ops, term, r, m₁, m₂, h, hj => by
    rw [runFrom_split, runFrom_split]
    refine Ref.bind (execOps_same hc hφ ops h hj) ?_
    rintro ⟨r₁, n₁⟩ ⟨r₂, n₂⟩ ⟨h1, h2⟩
    simp only at h1; subst h1
    have hd : n₁.depth = m₁.depth := h2.dep
    refine term_sim term (fun _ _ => rfl) (fun v => ⟨rfl, h2⟩) fun l _ args _ => ?_
    unfold jumpTo
    dsimp only
    cases blockOf bs l with
    | none => exact .fail
    | some b =>
      cases args.mapM (fun a => r₁ a.1) with
      | none => exact .fail
      | some vs =>
        dsimp only
        cases bindInto r₁ b.args vs with
        | none => exact .fail
        | some r' =>
          exact (runFrom_same hc hφ bs g g' (Nat.le_of_succ_le_succ hg) _ _ r' h2.mr (by rw [hd]; exact hj)).mono
            fun a b hab => ⟨hab.1, h2.trans hab.2⟩

/-- From the run of the blocks to the call. -/
theorem call_resp (hφ : SMono φ) (h : MR φ m₁ m₂) {x y : Interp (RuntimeValue × MemoryState)}
    (hx : Ref (fun a b => a.1 = b.1 ∧
      Res (upφ φ m₁.depth) m₁.depth { m₁ with depth := m₁.depth + 1 } a.2 b.2) x y) :
    Ref (fun r₁ r₂ => r₁.2 = r₂.2 ∧ Res φ m₁.depth m₁ r₁.1 r₂.1)
      (do let (rv, m') ← x
          return (m'.popFrame m₁.depth, #[rv]) : Interp (MemoryState × Array RuntimeValue))
      (do let (rv, m') ← y
          return (m'.popFrame m₂.depth, #[rv])) := by
  refine Ref.bind hx ?_
  rintro ⟨v₁, n₁⟩ ⟨v₂, n₂⟩ ⟨h1, h2⟩
  simp only at h1 h2; subst h1
  have e1 : upφ φ m₁.depth m₁.depth = φ m₁.depth := by simp [upφ]
  have e2 : upφ φ m₁.depth (m₁.depth + 1) = φ m₁.depth + 1 := by
    unfold upφ; rw [ite_eq_right (by omega)]; omega
  have h3 := h2.mr.leave (upφ_mono hφ _) h2.dep (by rw [e1, e2])
  rw [e1, ← h.depth] at h3
  refine .ok ⟨rfl, h3.congr fun k hk => ?_, rfl, fun i o h4 h5 k h6 h7 => ?_⟩
  · have hk' : k ≤ m₁.depth := hk
    simp [upφ, hk']
  · obtain ⟨h8, -⟩ := popFrame_live h4 h5
    exact h2.kl i o h8 h5 k h6 h7

/-- **One function over two oracles that keep the relation.** -/
theorem runFunc_same (hc : RespO c₁ c₂) {g g' : Nat} (hg : g ≤ g') (f : MFunc) :
    Resp (runFuncCFG T c₁ g f) (runFuncCFG T c₂ g' f) := by
  intro φ hφ a m₁ m₂ h
  unfold runFuncCFG
  split
  · split
    · exact call_resp hφ h (runFrom_same hc (upφ_mono hφ _) _ _ _ hg _ _ _ h.enter (Nat.lt_succ_self _))
    · exact .fail
  · exact .fail

/-! ## Registers of a block's arguments -/

theorem bindInto_none (r : Regs) : ∀ (as : List MArg) (vs : List RuntimeValue),
    as.length ≠ vs.length → bindInto r as vs = none
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | (s, t) :: as, v :: vs, h => by
    simp only [bindInto]
    rw [bindInto_none r as vs (by simpa using h)]; rfl

theorem bindInto_some (r : Regs) : ∀ (as : List MArg) (vs : List RuntimeValue),
    as.length = vs.length → ∃ r', bindInto r as vs = some r'
  | [], [], _ => ⟨r, rfl⟩
  | (s, t) :: as, v :: vs, h => by
    obtain ⟨r', hr⟩ := bindInto_some r as vs (by simpa using h)
    exact ⟨r'.set s v, by simp only [bindInto, hr]; rfl⟩

theorem bindInto_length {r r' : Regs} {as : List MArg} {vs : List RuntimeValue} (h : bindInto r as vs = some r') :
    as.length = vs.length := by
  by_cases hl : as.length = vs.length
  · exact hl
  · rw [bindInto_none r as vs hl] at h; cases h

theorem bindArgs_eq : ∀ (as : List MArg) (vs : List RuntimeValue),
    bindArgs as vs = bindInto (fun _ => none) as vs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | (s, t) :: as, v :: vs => by simp only [bindArgs, bindInto, bindArgs_eq as vs]

/-- After the arguments are bound, the registers agree on them and where they agreed before. -/
theorem bindInto_agree {r₁ r₂ : Regs} : ∀ (as : List MArg) (vs : List RuntimeValue) {r₁' r₂' : Regs},
    bindInto r₁ as vs = some r₁' → bindInto r₂ as vs = some r₂' →
    ∀ s, (s ∈ as.map (·.1) ∨ r₁ s = r₂ s) → r₁' s = r₂' s
  | [], [], _, _, h1, h2, s, hs => by
    cases h1; cases h2
    rcases hs with hs | hs
    · cases hs
    · exact hs
  | (n, t) :: as, v :: vs, r₁', r₂', h1, h2, s, hs => by
    simp only [bindInto] at h1 h2
    obtain ⟨q₁, h3, rfl⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨q₂, h4, rfl⟩ := Option.map_eq_some_iff.1 h2
    simp only [Regs.set]
    split
    · rfl
    · rename_i hne
      refine bindInto_agree as vs h3 h4 s ?_
      rcases hs with hs | hs
      · simp only [List.map_cons, List.mem_cons] at hs
        rcases hs with hs | hs
        · exact absurd hs hne
        · exact .inl hs
      · exact .inr hs

/-- Distinct names hold the values bound to them. -/
theorem bindInto_read {r : Regs} : ∀ (as : List MArg) (vs : List RuntimeValue) {r' : Regs},
    (as.map (·.1)).Nodup → bindInto r as vs = some r' → as.mapM (fun a => r' a.1) = some vs
  | [], [], _, _, h => by cases h; rfl
  | (n, t) :: as, v :: vs, r', hn, h => by
    simp only [bindInto] at h
    obtain ⟨q, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h2, h3⟩ := List.nodup_cons.1 hn
    have ih := bindInto_read as vs h3 h1
    have e : as.mapM (fun a => (q.set n v) a.1) = as.mapM (fun a => q a.1) :=
      mapM_regs_congr as fun a ha => Regs.set_other _ _ fun he => h2 (he ▸ List.mem_map.2 ⟨a, ha, rfl⟩)
    simp only [List.mapM_cons, Regs.set_same]
    rw [e, ih]; rfl

/-! ## The tail call and the jump -/

/-- After `retsB` the function returns the value of the name. -/
theorem retsB_run (c : CallOracle) (bs : List MBlock) (m : MemoryState) (v : RuntimeValue) :
    ∀ (n g : Nat) (term : MTerm) (r : String) (R : Regs), retsB bs n term r = true → R r = some v → n < g →
      runFrom T c bs g [] term R m = .ok (v, m)
  | _, 0, _, _, _, _, _, hg => absurd hg (Nat.not_lt_zero _)
  | n, g + 1, term, r, R, h, hr, hg => by
    cases term with
    | ret w =>
      obtain ⟨w, ty⟩ := w
      have hw : w = r := by cases n <;> simpa [retsB] using h
      subst hw
      show (match R w with | some rv => Interp.ok (rv, m) | none => .fail none) = _
      rw [hr]
    | br l args =>
      cases n with
      | zero => simp [retsB] at h
      | succ n =>
        rcases args with _ | ⟨⟨a, t⟩, _ | ⟨x, xs⟩⟩
        · simp [retsB] at h
        · simp only [retsB, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, h⟩ := h
          show jumpTo T c bs g R m l [(a, t)] = _
          unfold jumpTo blockOf
          split at h
          · rename_i b hb
            split at h
            · rename_i p tp hp
              simp only [Bool.and_eq_true, List.isEmpty_iff, Array.isEmpty_iff] at h
              have e : [(a, t)].mapM (fun x : MArg => R x.1) = some [v] := by
                show (R a >>= fun x => _) = _
                rw [hr]; rfl
              rw [hb, e]
              dsimp only
              rw [hp, h.1]
              exact retsB_run c bs m v n g b.term p _ h.2 (Regs.set_same _ _ _) (by omega)
            · cases h
          · cases h
        · simp [retsB] at h
    | condBr _ _ _ _ _ => cases n <;> simp [retsB] at h
    | «switch» _ _ _ _ => cases n <;> simp [retsB] at h
    | unreachable => cases n <;> simp [retsB] at h

theorem tailArgs_some {self : String} {bs : List MBlock} {b : MBlock} {args : List MArg}
    (h : tailArgs self bs b = some args) : ∃ pre r ty, b.ops.toList = pre ++ [.call r ty self args] ∧
      b.ops.pop.toList = pre ∧ retsB bs bs.length b.term r = true := by
  unfold tailArgs at h
  split at h
  · rename_i r ty f as hl
    split at h
    · rename_i hc
      cases h
      obtain ⟨rfl, hr⟩ := hc
      obtain ⟨pre, hp⟩ := List.getLast?_eq_some_iff.1 hl
      exact ⟨pre, r, ty, hp, by rw [Array.toList_pop, hp, List.dropLast_concat], hr⟩
    · cases h
  · cases h

theorem loopBlock_label (self hd : String) (bs : List MBlock) (b : MBlock) :
    (loopBlock self hd bs b).label = b.label := by
  unfold loopBlock; split <;> rfl

theorem loopBlock_args (self hd : String) (bs : List MBlock) (b : MBlock) :
    (loopBlock self hd bs b).args = b.args := by
  unfold loopBlock; split <;> rfl

theorem scanO_concat {o : MOp} : ∀ (os : List MOp) {av av' : List String}, scanO av (os ++ [o]) = some av' →
    ∃ a, scanO av os = some a ∧ ∀ s ∈ opReads o, s ∈ a
  | [], av, av', h => by
    simp only [List.nil_append, scanO] at h
    split at h
    · rename_i hck
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hck
      exact ⟨av, rfl, hck.1⟩
    · cases h
  | x :: os, av, av', h => by
    simp only [List.cons_append, scanO] at h ⊢
    split at h
    · rename_i hck
      rw [if_pos hck]; exact scanO_concat os h
    · cases h

theorem execOps_concat (c : CallOracle) (o : MOp) : ∀ (os : List MOp) (s : Regs × MemoryState),
    execOps T c (os ++ [o]) s = execOps T c os s >>= fun s => execOp T c o s
  | [], s => by
    show (execOp T c o s >>= fun s => execOps T c [] s) = execOp T c o s
    cases execOp T c o s <;> rfl
  | x :: os, s => by
    rw [List.cons_append, execOps_cons, execOps_cons]
    cases execOp T c x s with
    | ok s' => exact execOps_concat c o os s'
    | fail e => rfl
    | ub e => rfl

/-- The blocks of the function with loops. -/
def loopBs (self : String) (b : MBlock) (bs : List MBlock) : List MBlock :=
  { label := loopStart, args := loopArgs b.args, ops := #[], term := .br b.label (loopArgs b.args) } ::
    (b :: bs).map (loopBlock self b.label (b :: bs))

theorem blockOf_loop {self : String} {b : MBlock} {bs : List MBlock} {l : String} (hl : l ≠ loopStart) :
    blockOf (loopBs self b bs) l = (blockOf (b :: bs) l).map (loopBlock self b.label (b :: bs)) := by
  unfold blockOf loopBs
  rw [List.find?_cons_of_neg (by simpa using fun h => hl h.symm), List.find?_map]
  congr 1
  apply congrArg (fun p => List.find? p (b :: bs))
  funext c
  simp [loopBlock_label]

/-- What the check says of a block. -/
theorem blockOK_iff {A : Avail} {b : MBlock} {av : List String} (h : blockOK A b = true)
    (ha : A.at b.label = some av) : ∃ av', scanO (b.args.map (·.1) ++ av) b.ops.toList = some av' ∧
      (∀ s ∈ termReads b.term, s ∈ av') ∧
      ∀ l ∈ termTargets b.term, ∃ al, A.at l = some al ∧ ∀ s ∈ al, s ∈ av' := by
  unfold blockOK at h
  rw [ha] at h
  dsimp only at h
  split at h
  · cases h
  · rename_i av' hs
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
    refine ⟨av', hs, h.1, fun l hl => ?_⟩
    have := h.2 l hl
    split at this
    · cases this
    · rename_i al hal
      simp only [List.all_eq_true, List.contains_iff_mem] at this
      exact ⟨al, hal, this⟩

variable {f : MFunc} {b₀ : MBlock} {bs : List MBlock} {A : Avail} {O : Nat → CallOracle} {lev fu : Nat}

/-- **The run with jumps and the run with calls**, from one block. The second run has the oracle `O L`, which
    answers a call of `f` by a run of `f` over `O (L - 1)`. -/
theorem runLoop_sim (hB : f.blocks = b₀ :: bs) (hA0 : A.at b₀.label = some [])
    (hA : ∀ b ∈ b₀ :: bs, blockOK A b = true)
    (hst : ∀ b ∈ b₀ :: bs, b.label ≠ loopStart ∧ loopStart ∉ termTargets b.term)
    (hO : ∀ L, lev ≤ L → RespO c₁ (O L))
    (hself : ∀ L, lev ≤ L → ∀ a m, O (L + 1) (sym f.name) a m = runFuncCFG T (O L) fu f a m) :
    ∀ (g : Nat), g + (b₀ :: bs).length + 1 ≤ fu → ∀ (L : Nat), lev + g ≤ L → ∀ (g' : Nat),
      g + (b₀ :: bs).length + 1 ≤ g' → ∀ b ∈ b₀ :: bs, ∀ av, A.at b.label = some av → ∀ (φ : Nat → Nat), SMono φ →
      ∀ (r₁ r₂ : Regs) (m₁ m₂ : MemoryState), MR φ m₁ m₂ → NF m₁ →
      (∀ s ∈ b.args.map (·.1) ++ av, r₁ s = r₂ s) →
      Ref (fun a b => a.1 = b.1 ∧ Res φ m₁.depth m₁ a.2 b.2)
        (runFrom T c₁ (loopBs f.name b₀ bs) g (loopBlock f.name b₀.label (b₀ :: bs) b).ops.toList
          (loopBlock f.name b₀.label (b₀ :: bs) b).term r₁ m₁)
        (runFrom T (O L) (b₀ :: bs) g' b.ops.toList b.term r₂ m₂)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => .fail
  | g + 1, _, _, _, 0, hg, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd hg (by omega)
  | g + 1, hfu, L, hL, g' + 1, hg, b, hb, av, hav, φ, hφ, r₁, r₂, m₁, m₂, h, hnf, hr => by
    have IH := runLoop_sim hB hA0 hA hst hO hself g (by omega)
    obtain ⟨av', hs, hrd, htg⟩ := blockOK_iff (hA b hb) hav
    have hcL : RespO c₁ (O L) := hO L (by omega)
    cases ht : tailArgs f.name (b₀ :: bs) b with
    | none =>
      have e : loopBlock f.name b₀.label (b₀ :: bs) b = b := by unfold loopBlock; rw [ht]
      rw [e, runFrom_split, runFrom_split]
      refine Ref.bind (scan_sim hcL hφ _ hs hr h) ?_
      rintro ⟨q₁, n₁⟩ ⟨q₂, n₂⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      have hd : n₁.depth = m₁.depth := h2.dep
      refine term_sim b.term (fun s hs => h1 s (hrd s hs)) (fun v => ⟨rfl, h2⟩) fun l hl args ha => ?_
      obtain ⟨al, hal, hsub⟩ := htg l hl
      have hls : l ≠ loopStart := fun he => (hst b hb).2 (he ▸ hl)
      unfold jumpTo
      rw [blockOf_loop hls, mapM_regs_congr args fun a h3 => h1 a.1 (hrd _ (ha a h3))]
      cases hbl : blockOf (b₀ :: bs) l with
      | none => exact .fail
      | some b' =>
        have hb' : b' ∈ b₀ :: bs := List.mem_of_find?_eq_some hbl
        have hlb : b'.label = l := by simpa using List.find?_some hbl
        cases args.mapM (fun a => q₂ a.1) with
        | none => exact .fail
        | some vs =>
          simp only [Option.map_some, loopBlock_args]
          by_cases hlen : b'.args.length = vs.length
          · obtain ⟨p₁, hp₁⟩ := bindInto_some q₁ b'.args vs hlen
            obtain ⟨p₂, hp₂⟩ := bindInto_some q₂ b'.args vs hlen
            rw [hp₁, hp₂]
            dsimp only
            refine (IH L (by omega) g' (by omega) b' hb' al (hlb ▸ hal) φ hφ p₁ p₂ n₁ n₂ h2.mr
              (hnf.res h2 (Nat.le_refl _)) fun s hs => bindInto_agree _ _ hp₁ hp₂ s ?_).mono fun a b hab => ?_
            · rcases List.mem_append.1 hs with hs | hs
              · exact .inl hs
              · exact .inr (h1 s (hsub s hs))
            · have h3 := hab.2
              rw [hd] at h3
              exact ⟨hab.1, h2.trans h3⟩
          · rw [bindInto_none _ _ _ hlen]; exact .fail
    | some args =>
      obtain ⟨pre, r, ty, hop, hpop, hret⟩ := tailArgs_some ht
      have e1 : (loopBlock f.name b₀.label (b₀ :: bs) b).ops.toList = pre := by unfold loopBlock; rw [ht]; exact hpop
      have e2 : (loopBlock f.name b₀.label (b₀ :: bs) b).term = .br b₀.label args := by unfold loopBlock; rw [ht]
      rw [hop] at hs
      obtain ⟨a1, hs1, hrd1⟩ := scanO_concat pre hs
      rw [e1, e2, hop, runFrom_split, runFrom_split, execOps_concat]
      have assoc : ∀ (x : Interp (Regs × MemoryState)) (k₁ : Regs × MemoryState → Interp (Regs × MemoryState))
          (k₂ : Regs × MemoryState → Interp (RuntimeValue × MemoryState)),
          (x >>= k₁) >>= k₂ = x >>= fun s => k₁ s >>= k₂ := by intro x k₁ k₂; cases x <;> rfl
      rw [assoc]
      refine Ref.bind (scan_sim hcL hφ _ hs1 hr h) ?_
      rintro ⟨q₁, n₁⟩ ⟨q₂, n₂⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      have hd : n₁.depth = m₁.depth := h2.dep
      have hnf' : NF n₁ := hnf.res h2 (Nat.le_refl _)
      show Ref _ (jumpTo T c₁ (loopBs f.name b₀ bs) g q₁ n₁ b₀.label args) _
      unfold jumpTo
      have hb0 : blockOf (b₀ :: bs) b₀.label = some b₀ := by simp [blockOf]
      rw [blockOf_loop (hst b₀ (by simp)).1, hb0,
        mapM_regs_congr args fun a h3 => h1 a.1 (hrd1 _ (List.mem_map.2 ⟨a, h3, rfl⟩))]
      simp only [execOp]
      cases args.mapM (fun a => q₂ a.1) with
      | none => exact .fail
      | some vs =>
        simp only [Option.map_some, loopBlock_args]
        by_cases hlen : b₀.args.length = vs.length
        · obtain ⟨p₁, hp₁⟩ := bindInto_some q₁ b₀.args vs hlen
          obtain ⟨p₂, hp₂⟩ := bindInto_some (fun _ => none) b₀.args vs hlen
          rw [hp₁]
          dsimp only
          obtain ⟨K, rfl⟩ : ∃ K, L = K + 1 := ⟨L - 1, by omega⟩
          have hcall : O (K + 1) (sym f.name) vs.toArray n₂ =
              (do let (rv, m') ← runFrom T (O K) (b₀ :: bs) fu b₀.ops.toList b₀.term p₂
                    { n₂ with depth := n₂.depth + 1 }
                  return (m'.popFrame n₂.depth, #[rv])) := by
            rw [hself K (by omega)]
            unfold runFuncCFG
            rw [hB]
            dsimp only
            rw [bindArgs_eq, hp₂]
          rw [hcall]
          have key := IH K (by omega) fu (by omega) b₀ (by simp) [] hA0 (jmpφ φ n₁.depth) (jmpφ_mono hφ _)
            p₁ p₂ n₁ _ (h2.mr.jump hnf') hnf' fun s hs => bindInto_agree _ _ hp₁ hp₂ s (.inl (by simpa using hs))
          rcases key with ⟨e, he⟩ | ⟨e, he⟩ | ⟨⟨v₁, k₁⟩, ⟨v₂, k₂⟩, he₁, he₂, h3, h4⟩
          · rw [he]; exact .fail
          · rw [he]; exact .ub
          · dsimp only at h3 h4; subst h3
            rw [he₁, he₂]
            show Ref _ _ (runFrom T (O (K + 1)) (b₀ :: bs) (g' + 1) [] b.term (q₂.set r v₁)
              (k₂.popFrame n₂.depth))
            rw [retsB_run _ _ _ v₁ _ _ _ r _ hret (Regs.set_same _ _ _) (by omega)]
            have hk : k₁.depth = n₁.depth := h4.dep
            have h5 := h4.mr
            rw [← hk] at h5
            have h6 := h5.back (hnf'.res h4 (Nat.le_refl _)) hφ
            rw [hk, ← h2.mr.depth] at h6
            have h7 : Res φ n₁.depth n₁ k₁ (k₂.popFrame n₂.depth) := ⟨h6, h4.dep, h4.kl⟩
            rw [hd] at h7
            exact .ok ⟨rfl, h2.trans h7⟩
        · rw [bindInto_none _ _ _ hlen]; exact .fail

theorem startOK_iff (h : startOK (b₀ :: bs) = true) : ((loopArgs b₀.args).map (·.1)).Nodup ∧
    ∀ b ∈ b₀ :: bs, b.label ≠ loopStart ∧ loopStart ∉ termTargets b.term := by
  simp only [startOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1, fun b hb => (h.2 b hb).1.1⟩

/-- **The function with loops over an oracle, and the function with calls over the oracle that answers the
    calls**: the second run has a level for each step of the first. -/
theorem loop_resp (hck : loopOK f = true) (hO : ∀ L, lev ≤ L → RespO c₁ (O L))
    (hself : f.name ∉ loopSkip → ∀ L, lev ≤ L → ∀ a m, O (L + 1) (sym f.name) a m = runFuncCFG T (O L) fu f a m)
    {g g' L : Nat} (hL : lev + g ≤ L) (hfu : g + f.blocks.length + 1 ≤ fu) (hg : g + f.blocks.length + 1 ≤ g') :
    Resp (runFuncCFG T c₁ g (loopFn f)) (runFuncCFG T (O L) g' f) := by
  by_cases he : loopFn f = f
  · rw [he]; exact runFunc_same (hO L (by omega)) (by omega) f
  simp only [loopOK, Bool.or_eq_true, decide_eq_true_eq, he, false_or, Bool.and_eq_true] at hck
  obtain ⟨hst, hav⟩ := hck
  cases hB : f.blocks with
  | nil => exact absurd (by unfold loopFn; rw [hB]) he
  | cons b₀ bs =>
    rw [hB] at hst hav hfu hg
    have hname : f.name ∉ loopSkip := fun hs => he (by unfold loopFn; rw [hB]; dsimp only; rw [if_pos hs])
    have hbl : (loopFn f).blocks = loopBs f.name b₀ bs := by
      unfold loopFn at he ⊢
      rw [hB] at he ⊢
      dsimp only at he ⊢
      rw [if_neg hname] at he ⊢
      split at he
      · rename_i h; rw [if_pos h]; rfl
      · exact absurd rfl he
    obtain ⟨hnd, hst⟩ := startOK_iff hst
    simp only [availB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hav
    intro φ hφ a m₁ m₂ h
    unfold runFuncCFG
    rw [hbl, hB]
    dsimp only [loopBs]
    rw [bindArgs_eq, bindArgs_eq]
    have hll : (loopArgs b₀.args).length = b₀.args.length := by simp [loopArgs]
    by_cases hlen : b₀.args.length = a.toList.length
    · obtain ⟨p₁, hp₁⟩ := bindInto_some (fun _ => none) (loopArgs b₀.args) a.toList (hll.trans hlen)
      obtain ⟨p₂, hp₂⟩ := bindInto_some (fun _ => none) b₀.args a.toList hlen
      obtain ⟨p₃, hp₃⟩ := bindInto_some p₁ b₀.args a.toList hlen
      rw [hp₁, hp₂]
      refine call_resp hφ h ?_
      cases g with
      | zero => exact .fail
      | succ g =>
        show Ref _ (jumpTo T c₁ (loopBs f.name b₀ bs) g p₁ _ b₀.label (loopArgs b₀.args)) _
        unfold jumpTo
        have hb0 : blockOf (b₀ :: bs) b₀.label = some b₀ := by simp [blockOf]
        rw [blockOf_loop (hst b₀ (by simp)).1, hb0, bindInto_read _ _ hnd hp₁]
        simp only [Option.map_some, loopBlock_args, hp₃]
        exact (runLoop_sim hB hav.1 hav.2 hst hO (hself hname) g (by omega) L (by omega) g' (by omega) b₀ (by simp)
          [] hav.1 _ (upφ_mono hφ _) p₃ p₂ _ _ h.enter (NF.enter h.nla)
          fun s hs => bindInto_agree _ _ hp₃ hp₂ s (.inl (by simpa using hs))).mono fun a b hab =>
            ⟨hab.1, hab.2.mr, hab.2.dep, hab.2.kl.le (Nat.le_succ _)⟩
    · rw [bindInto_none _ (loopArgs b₀.args) _ (by rw [hll]; exact hlen)]; exact .fail

end PureVeir.Proof.Loop
