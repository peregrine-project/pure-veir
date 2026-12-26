module

public import PureVeir.Proof.SimCfgCases.CompleteOps2
public import PureVeir.Proof.InlineDec.Basic
public import PureVeir.Proof.PapMemOK
import all Veir.Interpreter.Memory

/-!
# The model keeps the globals well formed

The model checks `GlobalsOK m` at the calls of emitted functions. Along VeIR's run the converse
link carries it as an invariant of the memory (`RegsRelI GlobalsOK`); at a call, the memory after
the call is the model's result memory (`ReachOk`), so it is enough that the model keeps
`GlobalsOK`. It does when its runtime entry points do: every step of the model keeps the symbol
table and the base and frame of every object (`GPres`): allocation pushes an object, a store and
`memcpy` change bytes only, the return of a function marks the objects of its frame dead.

* `GPres`, `globalsOK_of_gpres`: `GlobalsOK` depends on the symbol table and the bases and frames
  of the objects only;
* `execOp_gpres`, `execOps_gpres`, `runFrom_gpres`, `runFuncCFG_gpres`, `applyOneFn_gpres`;
* `knot_gpres`: the model keeps them at every fuel, if VeIR's allocator and the runtime entry
  points do.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- The symbol table and the base and frame of every object of `m` are kept in `m'`. -/
def GPres (m m' : MemoryState) : Prop :=
  m'.globals = m.globals ∧ ∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o →
    ∃ o' : MemoryObject, m'.objects[i]? = some o' ∧ o'.base = o.base ∧ o'.frame = o.frame

theorem GPres.refl (m : MemoryState) : GPres m m :=
  ⟨rfl, fun _ o h => ⟨o, h, rfl, rfl⟩⟩

theorem GPres.trans {m₁ m₂ m₃ : MemoryState} (h₁ : GPres m₁ m₂) (h₂ : GPres m₂ m₃) :
    GPres m₁ m₃ := by
  refine ⟨h₂.1.trans h₁.1, fun i o h => ?_⟩
  obtain ⟨o', h', hb, hf⟩ := h₁.2 i o h
  obtain ⟨o'', h'', hb', hf'⟩ := h₂.2 i o' h'
  exact ⟨o'', h'', hb'.trans hb, hf'.trans hf⟩

theorem gpres_of_objects {m m' : MemoryState} (ho : m'.objects = m.objects)
    (hg : m'.globals = m.globals) : GPres m m' :=
  ⟨hg, fun i o h => ⟨o, by rw [ho]; exact h, rfl, rfl⟩⟩

theorem gpres_depth (m : MemoryState) (d : Nat) : GPres m { m with depth := d } :=
  gpres_of_objects rfl rfl

theorem gpres_popFrame (m : MemoryState) (d : Nat) : GPres m (m.popFrame d) := by
  refine ⟨rfl, fun i o h => ?_⟩
  refine ⟨if o.frame = some (d + 1) then { o with live := false } else o, ?_, ?_, ?_⟩
  · simp only [MemoryState.popFrame, Array.getElem?_map, h, Option.map_some]
  · split <;> rfl
  · split <;> rfl

theorem gpres_alloc {m m' : MemoryState} {n : UInt64} {fr : Option Nat} {p : Pointer}
    (h : m.alloc n fr = .ok (m', p)) : GPres m m' := by
  obtain ⟨rfl, -⟩ := alloc_ok h
  refine ⟨rfl, fun i o hi => ⟨o, ?_, rfl, rfl⟩⟩
  have hlt : i < m.objects.size := by
    rcases Nat.lt_or_ge i m.objects.size with hh | hh
    · exact hh
    · rw [Array.getElem?_eq_none hh] at hi; cases hi
  simp only [Array.getElem?_push, show i ≠ m.objects.size by omega, if_false]
  exact hi

theorem gpres_store {m m' : MemoryState} {p : Pointer} {v : RuntimeValue}
    (h : m.llvmStore p v = .ok m') : GPres m m' := by
  obtain ⟨ho, hg, -⟩ := MemoryState.llvmStore_objects h
  exact gpres_of_objects ho hg

theorem copyLoop_globals (dst src : Pointer) : ∀ (l : List Nat) {m m' : MemoryState},
    copyLoop dst src l m = .ok m' → m'.globals = m.globals
  | [], m, m', h => by cases h; rfl
  | i :: is, m, m', h => by
    simp only [copyLoop] at h
    obtain ⟨v, -, h2⟩ := Interp.bind_eq_ok h
    obtain ⟨m1, h3, h4⟩ := Interp.bind_eq_ok h2
    obtain ⟨-, hg, -, -⟩ := MemoryState.llvmStore_objects h3
    exact (copyLoop_globals dst src is h4).trans hg

theorem gpres_memcpy {m m' : MemoryState} {dst src : Pointer} {len : Nat}
    (h : m.memcpy dst src len = .ok m') : GPres m m' := by
  refine gpres_of_objects (memcpy_objects h).1 ?_
  by_cases hov : dst.address.toNat ≠ src.address.toNat ∧ dst.address.toNat < src.address.toNat + len ∧
      src.address.toNat < dst.address.toNat + len
  · unfold MemoryState.memcpy at h
    simp [hov] at h
  · rw [memcpy_eq m dst src len hov] at h
    exact copyLoop_globals dst src _ h

/-- **`GlobalsOK` depends on the symbol table and the bases and frames of the objects.** -/
theorem globalsOK_of_gpres {m m' : MemoryState} (h : GlobalsOK m) (hp : GPres m m') :
    GlobalsOK m' := by
  obtain ⟨hg, ho⟩ := hp
  refine ⟨fun s i hi => ?_, fun s i o s' i' o' hi hoi hi' hoi' hb => ?_⟩
  · rw [hg] at hi
    obtain ⟨o, ho1, hf⟩ := h.1 s i hi
    obtain ⟨o', ho', -, hf'⟩ := ho i o ho1
    exact ⟨o', ho', hf'.trans hf⟩
  · rw [hg] at hi hi'
    obtain ⟨p, hp1, -⟩ := h.1 s i hi
    obtain ⟨p', hp1', -⟩ := h.1 s' i' hi'
    obtain ⟨q, hq, hqb, -⟩ := ho i p hp1
    obtain ⟨q', hq', hqb', -⟩ := ho i' p' hp1'
    rw [hq] at hoi; cases hoi
    rw [hq'] at hoi'; cases hoi'
    exact h.2 s i p s' i' p' hi hp1 hi' hp1' (by rw [← hqb, ← hqb', hb])

/-! ## The model's steps -/

variable {T : MTy → TypeAttr}

/-- The oracle `c` keeps the symbol table and the objects' bases and frames. -/
def OGPres (c : CallOracle) : Prop := ∀ s a m r, c s a m = .ok r → GPres m r.1

theorem execOp_gpres {c : CallOracle} (hc : OGPres c) :
    ∀ (mop : MOp) (regs : Regs) (m : MemoryState) (regs1 : Regs) (m1 : MemoryState),
      execOp T c mop (regs, m) = .ok (regs1, m1) → GPres m m1 := by
  intro mop regs m regs1 m1 h
  cases mop with
  | const r ty v =>
    cases ty with
    | i w => simp only [execOp, Interp.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact GPres.refl _
    | ptr => simp [execOp] at h
  | binop r op ty a b =>
    cases ty with
    | i w =>
      simp only [execOp] at h
      split at h
      · split at h
        · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact GPres.refl _
        · exact absurd h binopFail_ne_ok
      · cases h
    | ptr => simp [execOp] at h
  | cast r op src dst a =>
    simp only [execOp] at h
    split at h
    · split at h
      · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact GPres.refl _
      · cases h
    · cases h
  | gep r b off =>
    simp only [execOp] at h
    split at h
    · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact GPres.refl _
    · cases h
  | load r ty p =>
    simp only [execOp] at h
    split at h
    · obtain ⟨v, -, h⟩ := Interp.bind_eq_ok h
      simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact GPres.refl _
    · cases h
    · cases h
  | store v ty p =>
    simp only [execOp] at h
    split at h
    · obtain ⟨m2, hs, h⟩ := Interp.bind_eq_ok h
      simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact gpres_store hs
    · cases h
    · cases h
  | call r ty f args =>
    simp only [execOp] at h
    split at h
    · obtain ⟨⟨m2, rs⟩, hcl, h⟩ := Interp.bind_eq_ok h
      split at h
      · simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2]; exact hc _ _ _ _ hcl
      · cases h
    · cases h
  | addressof r s =>
    simp only [execOp] at h
    split at h
    · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact GPres.refl _
    · cases h
  | icmp r pred ty a b =>
    cases ty with
    | i w =>
      simp only [execOp] at h
      split at h
      · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact GPres.refl _
      · cases h
    | ptr => simp [execOp] at h
  | gepDyn r b i =>
    simp only [execOp] at h
    split at h
    · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact GPres.refl _
    · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact GPres.refl _
    · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact GPres.refl _
    · cases h
  | alloca r n =>
    simp only [execOp] at h
    split at h
    · obtain ⟨⟨m2, a⟩, ha, h⟩ := Interp.bind_eq_ok h
      simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact gpres_alloc ha
    · split at h
      · obtain ⟨⟨m2, a⟩, ha, h⟩ := Interp.bind_eq_ok h
        simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2]; exact gpres_alloc ha
      · cases h
    · cases h
  | memcpy d s n =>
    simp only [execOp] at h
    split at h
    · split at h
      · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact GPres.refl _
      · obtain ⟨m2, hm, h⟩ := Interp.bind_eq_ok h
        simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2]; exact gpres_memcpy hm
    · split at h
      · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact GPres.refl _
      · split at h
        · obtain ⟨m2, hm, h⟩ := Interp.bind_eq_ok h
          simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
          rw [← h.2]; exact gpres_memcpy hm
        · cases h
    · cases h
    · cases h
  | callInd r ty fp args =>
    simp only [execOp] at h
    split at h
    · split at h
      · obtain ⟨⟨m2, rs⟩, hcl, h⟩ := Interp.bind_eq_ok h
        split at h
        · simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
          rw [← h.2]; exact hc _ _ _ _ hcl
        · cases h
      · cases h
    all_goals cases h

theorem execOps_gpres {c : CallOracle} (hc : OGPres c) :
    ∀ (os : List MOp) (s s' : Regs × MemoryState), execOps T c os s = .ok s' → GPres s.2 s'.2
  | [], s, s', h => by cases h; exact GPres.refl _
  | o :: os, s, s', h => by
    rw [execOps_cons] at h
    obtain ⟨s1, h1, h2⟩ := Interp.bind_eq_ok h
    obtain ⟨regs, m⟩ := s
    obtain ⟨regs1, m1⟩ := s1
    exact (execOp_gpres hc o regs m regs1 m1 h1).trans (execOps_gpres hc os _ _ h2)

theorem runFrom_gpres {c : CallOracle} (hc : OGPres c) (bs : List MBlock) :
    ∀ (fuel : Nat) (ops : List MOp) (term : MTerm) (regs : Regs) (m : MemoryState)
      (r : RuntimeValue × MemoryState),
      runFrom T c bs fuel ops term regs m = .ok r → GPres m r.2
  | 0, _, _, _, _, _, h => by simp [runFrom] at h
  | fuel + 1, ops, term, regs, m, r, h => by
    rw [runFrom_succ] at h
    obtain ⟨⟨regs1, m1⟩, h1, h⟩ := Interp.bind_eq_ok h
    have g1 := execOps_gpres hc ops (regs, m) (regs1, m1) h1
    obtain ⟨e, -, h⟩ := Interp.bind_eq_ok h
    cases e with
    | inl rv => cases h; exact g1
    | inr p =>
      obtain ⟨l, args⟩ := p
      simp only at h
      split at h
      · split at h
        · exact g1.trans (runFrom_gpres hc bs fuel _ _ _ _ r h)
        · cases h
      · cases h

theorem runFuncCFG_gpres {c : CallOracle} (hc : OGPres c) (fuel : Nat) (fn : MFunc)
    (a : Array RuntimeValue) (m : MemoryState) (r : MemoryState × Array RuntimeValue)
    (h : runFuncCFG T c fuel fn a m = .ok r) : GPres m r.1 := by
  unfold runFuncCFG at h
  split at h
  · split at h
    · obtain ⟨⟨rv, m'⟩, h1, h2⟩ := Interp.bind_eq_ok h
      cases h2
      exact ((gpres_depth m _).trans (runFrom_gpres hc _ _ _ _ _ _ _ h1)).trans
        (gpres_popFrame _ _)
    · cases h
  · cases h

theorem applyOneFn_gpres {c : CallOracle} (hc : OGPres c) (ty16 tyPtr : TypeAttr)
    (a : Array RuntimeValue) (m : MemoryState) (r : MemoryState × Array RuntimeValue)
    (h : applyOneFn c ty16 tyPtr a m = .ok r) : GPres m r.1 := by
  unfold applyOneFn at h
  split at h
  · rename_i cp xp _
    obtain ⟨⟨m', rv⟩, h1, h2⟩ := Interp.bind_eq_ok h
    cases h2
    refine ((gpres_depth m (m.depth + 1)).trans ?_).trans (gpres_popFrame m' m.depth)
    unfold applyOneBody at h1
    obtain ⟨v1, -, h1⟩ := Interp.bind_eq_ok h1
    split at h1
    · obtain ⟨v2, -, h1⟩ := Interp.bind_eq_ok h1
      split at h1
      · split at h1
        · obtain ⟨⟨m1, d⟩, ha, h1⟩ := Interp.bind_eq_ok h1
          obtain ⟨m2, hm, h1⟩ := Interp.bind_eq_ok h1
          obtain ⟨m3, hs3, h1⟩ := Interp.bind_eq_ok h1
          obtain ⟨m4, hs4, h1⟩ := Interp.bind_eq_ok h1
          cases h1
          exact (((gpres_alloc ha).trans (gpres_memcpy hm)).trans (gpres_store hs3)).trans
            (gpres_store hs4)
        · obtain ⟨⟨m1, arr⟩, ha, h1⟩ := Interp.bind_eq_ok h1
          obtain ⟨m2, hm, h1⟩ := Interp.bind_eq_ok h1
          obtain ⟨m3, hs3, h1⟩ := Interp.bind_eq_ok h1
          obtain ⟨v3, -, h1⟩ := Interp.bind_eq_ok h1
          split at h1
          · split at h1
            · obtain ⟨⟨m4, rs⟩, hcl, h1⟩ := Interp.bind_eq_ok h1
              have hm4 : m' = m4 := by
                dsimp only at h1
                cases hl : rs.toList with
                | nil => rw [hl] at h1; cases h1
                | cons r t =>
                  cases t with
                  | nil =>
                    rw [hl] at h1
                    simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h1
                    exact h1.1.symm
                  | cons _ _ => rw [hl] at h1; cases h1
              subst hm4
              exact (((gpres_alloc ha).trans (gpres_memcpy hm)).trans (gpres_store hs3)).trans
                (hc _ _ _ _ hcl)
            · cases h1
          · cases h1
      · cases h1
    · cases h1
  · cases h

theorem applyOneFnP_gpres {c : CallOracle} (hc : OGPres c) (ty16 tyPtr : TypeAttr)
    (a : Array RuntimeValue) (m : MemoryState) (r : MemoryState × Array RuntimeValue)
    (h : RtHandlers.applyOneFnP c ty16 tyPtr a m = .ok r) : GPres m r.1 := by
  unfold RtHandlers.applyOneFnP at h
  split at h
  · rename_i cp xp _
    obtain ⟨⟨m', rv⟩, h1, h2⟩ := Interp.bind_eq_ok h
    cases h2
    refine ((gpres_depth m (m.depth + 1)).trans ?_).trans (gpres_popFrame m' m.depth)
    unfold RtHandlers.applyOneBodyP at h1
    obtain ⟨v1, -, h1⟩ := Interp.bind_eq_ok h1
    split at h1
    · obtain ⟨v2, -, h1⟩ := Interp.bind_eq_ok h1
      split at h1
      · split at h1
        · obtain ⟨⟨m1, d⟩, ha, h1⟩ := Interp.bind_eq_ok h1
          obtain ⟨m2, hm, h1⟩ := Interp.bind_eq_ok h1
          obtain ⟨m3, hs3, h1⟩ := Interp.bind_eq_ok h1
          obtain ⟨m4, hs4, h1⟩ := Interp.bind_eq_ok h1
          cases h1
          exact (((gpres_alloc ha).trans (gpres_memcpy hm)).trans (gpres_store hs3)).trans
            (gpres_store hs4)
        · obtain ⟨⟨m1, arr⟩, ha, h1⟩ := Interp.bind_eq_ok h1
          obtain ⟨m2, hm, h1⟩ := Interp.bind_eq_ok h1
          obtain ⟨m3, hs3, h1⟩ := Interp.bind_eq_ok h1
          obtain ⟨v3, -, h1⟩ := Interp.bind_eq_ok h1
          split at h1
          · split at h1
            · obtain ⟨⟨m4, rs⟩, hcl, h1⟩ := Interp.bind_eq_ok h1
              have hm4 : m' = m4 := by
                dsimp only at h1
                cases hl : rs.toList with
                | nil => rw [hl] at h1; cases h1
                | cons r t =>
                  cases t with
                  | nil =>
                    rw [hl] at h1
                    simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h1
                    exact h1.1.symm
                  | cons _ _ => rw [hl] at h1; cases h1
              subst hm4
              exact (((gpres_alloc ha).trans (gpres_memcpy hm)).trans (gpres_store hs3)).trans
                (hc _ _ _ _ hcl)
            · cases h1
          · cases h1
      · cases h1
    · cases h1
  all_goals cases h

/-- **The model keeps the symbol table and the objects' bases and frames** at every fuel, when
the runtime entry points do. -/
theorem knot_gpres {E : CallOracle} {fns : List MFunc}
    (hE : ∀ s t a m r, rtTy s = some t → E s a m = .ok r → GPres m r.1) :
    ∀ k, OGPres (knotCall2SE T E fns k)
  | 0 => by
    intro s a m r h
    simp only [knotCall2SE] at h
    split at h
    · unfold pgAlloc at h
      split at h
      · obtain ⟨⟨m1, p⟩, ha, h⟩ := Interp.bind_eq_ok h
        cases h; exact gpres_alloc ha
      · cases h
      · cases h
    · cases h
  | k + 1 => by
    intro s a m r h
    have ih := knot_gpres (fns := fns) hE k
    simp only [knotCall2SE] at h
    split at h
    · unfold pgAlloc at h
      split at h
      · obtain ⟨⟨m1, p⟩, ha, h⟩ := Interp.bind_eq_ok h
        cases h; exact gpres_alloc ha
      · cases h
      · cases h
    · split at h
      · cases hx : RtHandlers.applyOneFnP (knotCall2SE T E fns k) (T (.i 16)) (T .ptr) a m with
        | ok v =>
          rw [hx] at h
          obtain ⟨m', rs⟩ := v
          simp only at h
          split at h
          · cases h; exact applyOneFnP_gpres ih _ _ a m (m', rs) hx
          · cases h
        | fail e => rw [hx] at h; cases h
        | ub e => rw [hx] at h; cases h
      · split at h
        · rename_i fn hf
          split at h
          · cases hx : runFuncCFG T (knotCall2SE T E fns k) k fn a m with
            | ok v =>
              rw [hx] at h
              obtain ⟨m', rs⟩ := v
              simp only at h
              split at h
              · cases h; exact runFuncCFG_gpres ih k _ a m (m', rs) hx
              · cases h
            | fail e => rw [hx] at h; cases h
            | ub e => rw [hx] at h; cases h
          · cases h
        · unfold rtCall at h
          split at h
          · rename_i t ht
            cases hx : E s a m with
            | ok v =>
              rw [hx] at h
              obtain ⟨m', rs⟩ := v
              simp only at h
              split at h
              · cases h; exact hE s t a m (m', rs) ht hx
              · cases h
            | fail e => rw [hx] at h; cases h
            | ub e => rw [hx] at h; cases h
          · cases h

end PureVeir.Proof
