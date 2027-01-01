module

public import PureVeir.Proof.RcRet.Base
public import PureVeir.Proof.RcNumRt.LinkCnt
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# Rules for runs that return

The rules of `Mpn/Rules.lean` (`Safe`: block, call, loop) for runs that return, and **credits**:
`Room lim c m` says that `c` more bytes of addresses fit below `lim`, which the heap limit allows. An allocation of `n`
bytes takes `cell n` of the credit (`alloc_room`); no other operation takes any, because `nextBase` depends on the
objects only, and not on their liveness (`Room.congr`, `Room.shape`).
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof
open PureVeir.Proof.Mpn (argPtr argWord argBit enter hopBlock Writes)

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Runs of blocks -/

/-- The run from here returns with `Q`. -/
def Safe (T : MTy → TypeAttr) (call : CallOracle) (bs : List MBlock)
    (Q : RuntimeValue × MemoryState → Prop) (ops : List MOp) (term : MTerm) (regs : Regs)
    (m : MemoryState) : Prop :=
  ∀ F, OkOrFail (runFrom T call bs F ops term regs m) Q

variable {bs : List MBlock} {Q : RuntimeValue × MemoryState → Prop}

/-- A jump to the block `l` with the arguments `args` returns. -/
def Enters (T : MTy → TypeAttr) (call : CallOracle) (bs : List MBlock)
    (Q : RuntimeValue × MemoryState → Prop) (regs : Regs) (m : MemoryState) (l : String)
    (args : List MArg) : Prop :=
  match blockOf bs l, args.mapM (fun a => regs a.1) with
  | some b, some vs =>
    match bindInto regs b.args vs with
    | some regs' => Safe T call bs Q b.ops.toList b.term regs' m
    | none => False
  | _, _ => False

/-- The run from the terminator `term` returns. A condition is a truth value `argBit p`. -/
def Exits (T : MTy → TypeAttr) (call : CallOracle) (bs : List MBlock)
    (Q : RuntimeValue × MemoryState → Prop) (regs : Regs) (m : MemoryState) : MTerm → Prop
  | .ret (v, _) => ∃ rv, regs v = some rv ∧ Q (rv, m)
  | .br l args => Enters T call bs Q regs m l args
  | .condBr c t ta e ea => ∃ (p : Prop) (_ : Decidable p), regs c = some (argBit p) ∧
      (p → Enters T call bs Q regs m t ta) ∧ (¬ p → Enters T call bs Q regs m e ea)
  | .switch _ _ _ _ => False
  | .unreachable => False

theorem Enters.jump {regs : Regs} {m : MemoryState} {l : String} {args : List MArg}
    (h : Enters T call bs Q regs m l args) (F : Nat) :
    OkOrFail (match blockOf bs l, args.mapM (fun a => regs a.1) with
      | some b, some vs =>
        match bindInto regs b.args vs with
        | some regs' => runFrom T call bs F b.ops.toList b.term regs' m
        | none => .fail none
      | _, _ => .fail none) Q := by
  unfold Enters at h
  split at h
  · split at h
    · exact h F
    · exact h.elim
  · exact h.elim

/-- **One block**: its operations return a state from which the terminator returns. -/
theorem Safe.step {ops : List MOp} {term : MTerm} {regs : Regs} {m : MemoryState}
    (h : OkOrFail (execOps T call ops (regs, m)) fun s => Exits T call bs Q s.1 s.2 term) :
    Safe T call bs Q ops term regs m := by
  intro F
  rw [runFrom_succ T call bs F F]
  refine h.bind fun s hs => ?_
  obtain ⟨r, m'⟩ := s
  cases term with
  | ret v =>
    obtain ⟨v, t⟩ := v
    obtain ⟨rv, h1, h2⟩ := hs
    have h1 : r v = some rv := h1
    simp only [termExit, h1, Interp.bind_ok]
    exact .ok h2
  | br l args => exact Enters.jump hs F
  | condBr c t ta e ea =>
    obtain ⟨p, hd, h1, h2, h3⟩ := hs
    have h1 : r c = some (argBit p) := h1
    have he : termExit r (.condBr c t ta e ea) =
        .ok (.inr (if p then (t, ta) else (e, ea))) := by
      simp only [termExit, h1, argBit]
      by_cases hp : p <;> simp [hp]
    dsimp only
    rw [he, Interp.bind_ok]
    by_cases hp : p
    · rw [ite_eq_left hp]; exact Enters.jump (h2 hp) F
    · rw [ite_eq_right hp]; exact Enters.jump (h3 hp) F
  | switch v ty d cases => exact hs.elim
  | unreachable => exact hs.elim

theorem Enters.hop {regs : Regs} {m : MemoryState} {l t : String} {args : List MArg}
    (hb : blockOf bs l = some (hopBlock l t args)) (h : Enters T call bs Q regs m t args) :
    Enters T call bs Q regs m l [] := by
  simp only [Enters, hb, List.mapM_nil]
  exact Safe.step ⟨(regs, m), rfl, h⟩

/-- **A call**: the entry block returns one frame deeper. -/
theorem Safe.func {fn : MFunc} {b : MBlock} {rest : List MBlock} {args : Array RuntimeValue}
    {m : MemoryState} {regs : Regs} {P : MemoryState × Array RuntimeValue → Prop}
    (hb : fn.blocks = b :: rest) (hr : bindArgs b.args args.toList = some regs)
    (h : Safe T call fn.blocks (fun r => P (r.2.popFrame m.depth, #[r.1])) b.ops.toList b.term regs
      (enter m)) (F : Nat) : OkOrFail (runFuncCFG T call F fn args m) P := by
  unfold runFuncCFG
  rw [hb] at h ⊢
  simp only [hr]
  exact (h F).bind fun r hr => .ok hr

/-- **A call in a block**: from the specification `P` of the callee on the arguments. -/
theorem okOrFail_call {r : String} {t : MTy} {f : String} {args : List MArg} {os : List MOp}
    {regs : Regs} {m : MemoryState} {P : MemoryState × Array RuntimeValue → Prop}
    {R : Regs × MemoryState → Prop} (vs : List RuntimeValue)
    (hv : args.mapM (fun a => regs a.1) = some vs) (hc : OkOrFail (call (sym f) vs.toArray m) P)
    (h : ∀ m' rs, P (m', rs) → ∃ v, rs = #[v] ∧
      OkOrFail (execOps T call os (regs.set r v, m')) R) :
    OkOrFail (execOps T call (.call r t f args :: os) (regs, m)) R := by
  rw [execOps_cons]
  simp only [execOp, hv]
  rw [Interp.bind_assoc']
  refine hc.bind fun s hs => ?_
  obtain ⟨m', rs⟩ := s
  obtain ⟨v, rfl, h2⟩ := h m' rs hs
  exact h2

/-- **The loop rule.** `I k` is the invariant at the head with `k` iterations left. If each
    iteration returns when the next one does, the loop returns. -/
theorem Safe.loop {ops : List MOp} {term : MTerm} {I : Nat → Regs → MemoryState → Prop}
    (h0 : ∀ regs m, I 0 regs m → Safe T call bs Q ops term regs m)
    (hs : ∀ k, (∀ regs m, I k regs m → Safe T call bs Q ops term regs m) →
      ∀ regs m, I (k + 1) regs m → Safe T call bs Q ops term regs m) :
    ∀ k regs m, I k regs m → Safe T call bs Q ops term regs m
  | 0 => h0
  | k + 1 => hs k (Safe.loop h0 hs k)

/-! ## Credits -/

/-- The bytes of addresses that an object of `n` bytes takes. -/
def cell (n : Nat) : Nat := (n + 16) / 16 * 16

/-- **`c` more bytes fit below `lim`**, and `lim` is at most the heap limit. -/
structure Room (lim c : Nat) (m : MemoryState) : Prop where
  le : m.nextBase + c ≤ lim
  top : lim ≤ 2 ^ 64
  heap : lim ≤ m.heapLimit

section
variable {lim c c' n : Nat} {m m' : MemoryState}

theorem Room.sub (h : Room lim c m) (hc : c' ≤ c) : Room lim c' m := ⟨by have := h.le; omega, h.top, h.heap⟩

theorem Room.next (h : Room lim c m) : m.nextBase ≤ lim := by have := h.le; omega

theorem nextBase_congr (ho : m'.objects = m.objects) : m'.nextBase = m.nextBase := by
  unfold MemoryState.nextBase; rw [ho]

theorem Room.congr (h : Room lim c m) (ho : m'.objects = m.objects) (hl : m'.heapLimit = m.heapLimit) :
    Room lim c m' := ⟨by rw [nextBase_congr ho]; exact h.le, h.top, by rw [hl]; exact h.heap⟩

/-- `nextBase` depends on the bases and sizes of the objects only. -/
theorem nextBase_shape (hs : m'.objects.size = m.objects.size)
    (h : ∀ (i : Nat) (o o' : MemoryObject), m.objects[i]? = some o → m'.objects[i]? = some o' →
      o'.base = o.base ∧ o'.size = o.size) : m'.nextBase = m.nextBase := by
  have hl : m'.objects.toList.map (fun o => (o.base, o.size)) = m.objects.toList.map fun o => (o.base, o.size) := by
    refine List.ext_getElem (by simpa using hs) fun i h1 h2 => ?_
    simp only [List.length_map, Array.length_toList] at h1 h2
    have := h i _ _ (Array.getElem?_eq_getElem h2) (Array.getElem?_eq_getElem h1)
    simp only [List.getElem_map, Array.getElem_toList, this.1, this.2]
  have hf : ∀ (os : List MemoryObject) (a : Nat),
      os.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1)) a =
        (os.map fun o => (o.base, o.size)).foldl (fun past p => max past (p.1.toNat + p.2 + 1)) a := by
    intro os
    induction os with
    | nil => intro a; rfl
    | cons o os ih => intro a; simp only [List.foldl_cons, List.map_cons]; exact ih _
  rw [nextBase_eq, nextBase_eq, hf, hf, hl]

theorem Room.shape (h : Room lim c m) (hl : m'.heapLimit = m.heapLimit) (hs : m'.objects.size = m.objects.size)
    (ho : ∀ (i : Nat) (o o' : MemoryObject), m.objects[i]? = some o → m'.objects[i]? = some o' →
      o'.base = o.base ∧ o'.size = o.size) : Room lim c m' :=
  ⟨by rw [nextBase_shape hs ho]; exact h.le, h.top, by rw [hl]; exact h.heap⟩

theorem Room.enter (h : Room lim c m) : Room lim c (enter m) := h.congr rfl rfl

theorem Room.popFrame (h : Room lim c m) (d : Nat) : Room lim c (m.popFrame d) := by
  refine h.shape rfl (by simp [MemoryState.popFrame]) fun i o o' h1 h2 => ?_
  simp only [MemoryState.popFrame, Array.getElem?_map, h1, Option.map_some, Option.some.injEq] at h2
  subst h2
  split <;> exact ⟨rfl, rfl⟩

theorem Room.writes {a len : Nat} (h : Room lim c m) (hw : Writes m m' a len) : Room lim c m' :=
  h.congr hw.objects hw.heapLimit

theorem cell_pos (n : Nat) : 16 ≤ cell n := by unfold cell; omega

/-- **An allocation returns and takes `cell n` of the credit.** -/
theorem alloc_room {n : UInt64} (h : Room lim (cell n.toNat + c) m) :
    ∃ m' p, m.alloc n none = .ok (m', p) ∧ Room lim c m' := by
  have h1 := h.le
  have h2 := h.top
  have h3 := h.heap
  have hc : n.toNat + 1 ≤ cell n.toNat := by unfold cell; omega
  have ha : ¬ (m.nextBase + n.toNat + 1 > 2 ^ 64 ∨ m.nextBase + n.toNat + 1 > m.heapLimit) := by omega
  have hb : (UInt64.ofNat m.nextBase).toNat = m.nextBase := UInt64.toNat_ofNat_of_lt' (by
    show m.nextBase < 2 ^ 64; omega)
  refine ⟨{ m with objects := m.objects.push { base := UInt64.ofNat m.nextBase, size := n.toNat } },
    ⟨UInt64.ofNat m.nextBase⟩, by
      unfold MemoryState.alloc
      dsimp only
      rw [ite_eq_right ha]
      rfl, ?_, h2, h3⟩
  have hle : m.objects.toList.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1))
      MemoryState.arenaSize.toNat ≤ m.nextBase ∧ m.nextBase % 16 = 0 := by
    rw [nextBase_eq]
    generalize m.objects.toList.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1))
      MemoryState.arenaSize.toNat = x
    omega
  rw [nextBase_eq]
  simp only [Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize m.objects.toList.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1))
    MemoryState.arenaSize.toNat = x at hle
  rw [hb]
  unfold cell at h1
  omega

end

end PureVeir.Proof.RcRet
