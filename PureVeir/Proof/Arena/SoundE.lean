module

public import PureVeir.Proof.Arena.Copy
public import PureVeir.Proof.SimProg
public import PureVeir.RtHandlers.ApplyRevModel
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Soundness of the check: calls

`FunR`: a function of the table keeps the relation on memories and maps related arguments to related
results. `CompR`: the same for a companion function, whose arguments satisfy `CompArgs`. `Orc`: the
call oracles of the worlds and of the arena: the allocators, the free functions, `FunR` for the table.
`op_sound`, `ops_sound`: the operations of a block.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.RtHandlers

/-! ## Values by type, functions -/

/-- Related values of the type `t`. -/
def TyR (H : List Cell) : MTy → (W → RuntimeValue) → RuntimeValue → Prop
  | .ptr, v, u => HV H v u
  | .i w, v, u => CI w v u

/-- Related lists of arguments. -/
inductive ArgsR (H : List Cell) : List MTy → (W → List RuntimeValue) → List RuntimeValue → Prop
  | nil : ArgsR H [] (fun _ => []) []
  | cons {t : MTy} {ts : List MTy} {v : W → RuntimeValue} {u : RuntimeValue} {vs : W → List RuntimeValue}
      {us : List RuntimeValue} (h : TyR H t v u) (hs : ArgsR H ts vs us) :
      ArgsR H (t :: ts) (fun i => v i :: vs i) (u :: us)

variable [NumB]

/-- The relation between two calls: no cell is being initialised. -/
structure MS (lo hi : Nat) (Comp : ByteArray → Bool) (H L : List Cell) (M : W → MemoryState) (m : MemoryState) :
    Prop where
  mr : MR lo hi (fun s => Comp s = true) H L M m none
  gp : GP m

/-- The outcome of a call. -/
def Post (lo hi : Nat) (Comp : ByteArray → Bool) (H : List Cell) (m : MemoryState) (rt : MTy)
    (a : W → MemoryState × Array RuntimeValue) (b : MemoryState × Array RuntimeValue) : Prop :=
  ∃ H' L' M' m' v u, (∀ c ∈ H, c ∈ H') ∧ MS lo hi Comp H' L' M' m' ∧ SameG m m' ∧ m'.depth = m.depth ∧
    (∀ i, a i = (M' i, #[v i])) ∧ b = (m', #[u]) ∧ TyR H' rt v u

/-- **A function keeps the relation.** -/
def FunR (lo hi : Nat) (Comp : ByteArray → Bool) (ps : List MTy) (rt : MTy) (F : W → AllocFn) (G : AllocFn) : Prop :=
  ∀ H L M m, MS lo hi Comp H L M m → ∀ vs us, ArgsR H ps vs us →
    SimO (fun i => F i (vs i).toArray (M i)) (G us.toArray m) (Post lo hi Comp H m rt)

/-- The arguments of a companion function: the base of a stack cell, or a number of related addresses that is not 1. -/
def CompArgs (H : List Cell) (vs : W → List RuntimeValue) (us : List RuntimeValue) : Prop :=
  (∃ c ∈ H, c.fr ≠ none ∧ (∀ i, vs i = [.addr (.val (ptrAt (c.base i)))]) ∧ us = [.addr (.val (ptrAt c.y))]) ∨
  ∃ n, n ≠ 1 ∧ ArgsR H (List.replicate n .ptr) vs us

/-- A companion function keeps the relation. -/
def CompR (lo hi : Nat) (Comp : ByteArray → Bool) (F : W → AllocFn) (G : AllocFn) : Prop :=
  ∀ H L M m, MS lo hi Comp H L M m → ∀ vs us, CompArgs H vs us →
    SimO (fun i => F i (vs i).toArray (M i)) (G us.toArray m) (Post lo hi Comp H m .ptr)

/-- **The call oracles.** -/
structure Orc (lo hi : Nat) (Comp : ByteArray → Bool) (sig : Sig) (T : MTy → TypeAttr) (cM : W → CallOracle)
    (cA : CallOracle) : Prop where
  alloc0 : ∀ a m, cM none (sym "pg_alloc") a m = pgAlloc a m
  allocS : ∀ c a m, cM (some c) (sym "pg_alloc") a m = padAlloc c gapQ a m
  allocA : ∀ a m, cA (sym "pg_alloc") a m = raAlloc T slowFail a m
  free0 : ∀ a m, cM none (sym "pg_free") a m = wFree a m
  freeS : ∀ c a m, cM (some c) (sym "pg_free") a m = wFree a m
  freeA : ∀ a m, cA (sym "pg_free") a m = raFree T a m
  unk : ∀ f, sig f = none → f ≠ sym "pg_alloc" → f ≠ sym "pg_free" → ∀ a m, ∃ e, cA f a m = .fail e
  fn : ∀ f ps rt, sig f = some (ps, rt) → Comp f = false → f ≠ sym "pg_alloc" → f ≠ sym "pg_free" →
    FunR lo hi Comp ps rt (fun i => cM i f) (cA f)
  comp : ∀ f, Comp f = true → CompR lo hi Comp (fun i => cM i f) (cA f)

variable {X : Ctx} {s s' : ASt} {T : MTy → TypeAttr} {cM : W → CallOracle} {cA : CallOracle} {sig : Sig}

/-! ## The context after a call -/

theorem HV.mono {H H' : List Cell} (hH : ∀ c ∈ H, c ∈ H') {v : W → RuntimeValue} {u : RuntimeValue} (h : HV H v u) :
    HV H' v u := h.imp id fun ⟨c, h1, h2⟩ => ⟨c, hH c h1, h2⟩

theorem AVC.ext (X' : Ctx) (hH : ∀ c ∈ X.H, c ∈ X'.H) (hC : X'.Comp = X.Comp)
    (hG : ∀ s, X'.m.pointerToGlobal s = X.m.pointerToGlobal s) (hR : X'.R = X.R) (hρ : X'.ρ = X.ρ) {a : AV}
    (ht : ∀ r, ((∃ w, a = .tag w r) ∨ a = .istag r) → X.TagAt r → X'.TagAt r)
    {v : W → RuntimeValue} {u : RuntimeValue} (h : AVC X a v u) : AVC X' a v u := by
  have hRV : ∀ r v u, X.RV r v u → X'.RV r v u := fun r v u h => by
    unfold Ctx.RV; rw [hR, hρ]; exact h
  have hCA : ∀ r, X.CAr r → X'.CAr r := fun r ⟨v, u, h1, h2⟩ => ⟨v, u, hRV r v u h1, h2⟩
  cases a with
  | fn =>
    refine ⟨h.1, fun q hq => ?_⟩
    obtain ⟨g, h1, h2⟩ := h.2 q hq
    exact ⟨g, by rw [hC]; exact h1, by rw [hG]; exact h2⟩
  | hv => exact HV.mono hH h
  | sp => obtain ⟨c, h1, h2⟩ := h; exact ⟨c, hH c h1, h2⟩
  | gp r lo hi al =>
    refine h.imp id ?_
    rintro ⟨o, h1, h2, h3, v1, u1, h4, h5⟩
    exact ⟨o, h1, h2, h3, v1, u1, hRV _ _ _ h4, h5⟩
  | pint r =>
    obtain ⟨v1, u1, h4, h5, h6⟩ := h
    exact ⟨v1, u1, hRV _ _ _ h4, HV.mono hH h5, h6⟩
  | andp Ls =>
    obtain ⟨x, y, b, h1, h2, h3, h4, h5⟩ := h
    exact ⟨x, y, b, h1, h2, h3, h4, fun hb q hq => hCA _ (h5 hb q hq)⟩
  | bit Ls => exact ⟨h.1, fun hb q hq => hCA _ (h.2 hb q hq)⟩
  | tst Ls => exact ⟨h.1, fun hb q hq => hCA _ (h.2 hb q hq)⟩
  | tag w r => exact ⟨h.1, fun b hb hb' => ht r (.inl ⟨w, rfl⟩) (h.2 b hb hb')⟩
  | istag r => exact ⟨h.1, fun hb => ht r (.inr rfl) (h.2 hb)⟩
  | shz r => obtain ⟨h0, x, y, h1, h2⟩ := h; exact ⟨h0, x, y, hRV _ _ _ h1, h2⟩
  | hdrd k r => obtain ⟨h0, x, y, h1, h2⟩ := h; exact ⟨h0, x, y, hRV _ _ _ h1, h2⟩
  | _ => exact h

/-- The context after the cells and the memories change. -/
def Ctx.mem (X : Ctx) (H L : List Cell) (M : W → MemoryState) (m : MemoryState) (pd : Option Cell) : Ctx :=
  { X with H := H, L := L, M := M, m := m, pd := pd }

theorem noTag {s : ASt} {e : String × AV} (he : e ∈ s.env.filter fun e => match e.2 with
    | .tag .. | .istag _ => false
    | _ => true) : e ∈ s.env ∧ ∀ r, ¬ ((∃ w, e.2 = .tag w r) ∨ e.2 = .istag r) := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 he
  refine ⟨h1, fun r h => ?_⟩
  rcases h with ⟨w, h⟩ | h <;> rw [h] at h2 <;> cases h2

/-- **After a call.** -/
theorem Sim.after (h : Sim X s) {H' L' : List Cell} {M' : W → MemoryState} {m' : MemoryState}
    (hH : ∀ c ∈ X.H, c ∈ H') (hm : MS X.lo X.hi X.Comp H' L' M' m') (hg : SameG X.m m') :
    Sim (X.mem H' L' M' m' none) { s.killMem with armed := false, pend := none } := by
  refine ⟨hm.mr, hm.gp, fun e he => ?_, fun f hf => (by cases hf), rfl, fun h => (by cases h), fun q hq => ?hq⟩
  case hq =>
    obtain ⟨v, u, h1, c, h2, h3⟩ := h.hp q hq
    exact ⟨v, u, h1, c, hH c h2, h3⟩
  obtain ⟨h1, h2⟩ := noTag he
  obtain ⟨v, u, h3, h4⟩ := h.env e h1
  exact ⟨v, u, h3, h4.ext (X.mem H' L' M' m' none) hH rfl hg.1 rfl rfl fun r hr => absurd hr (h2 r)⟩

/-! ## Arguments -/

theorem fits_sound (h : Sim X s) {t : MTy} {r : String} (hf : s.fits t r = true) :
    ∃ v u, X.RV r v u ∧ TyR X.H t v u := by
  cases t with
  | ptr =>
    unfold ASt.fits ASt.regAd at hf
    simp only at hf
    cases hr : s.get r with
    | none => rw [hr] at hf; cases hf
    | some a =>
      rw [hr] at hf
      obtain ⟨v, u, h1, h2⟩ := h.get hr
      exact ⟨v, u, h1, h2.isAd hf⟩
  | i w =>
    unfold ASt.fits at hf
    simp only at hf
    cases hr : s.get r with
    | none => rw [hr] at hf; cases hf
    | some a =>
      rw [hr] at hf
      obtain ⟨v, u, h1, h2⟩ := h.get hr
      refine ⟨v, u, h1, ?_⟩
      cases a with
      | ci w' => obtain rfl : w' = w := by simpa using hf
                 exact h2
      | num lo hi al =>
        obtain rfl : w = 64 := by simpa using hf
        obtain ⟨x, y, h3, h4, h5⟩ := h2
        exact ⟨x, y, h3, h4, h5.imp (fun h => h.1) fun h => h.1⟩
      | bit L => obtain rfl : w = 64 := by simpa using hf
                 exact h2.1
      | tst L => obtain rfl : w = 1 := by simpa using hf
                 exact h2.1
      | istag q => obtain rfl : w = 1 := by simpa using hf
                   exact h2.1
      | tag w' q => obtain rfl : w' = w := by simpa using hf
                    exact h2.1
      | pint q =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hf
        obtain ⟨rfl, hf⟩ := hf
        have h3 : s.isCl (.pint q) = true := by
          unfold ASt.isCl; rw [Bool.or_eq_true]; exact .inr hf
        rcases h.isCl h3 h2 with ⟨w, x, y, h4, h5, h6⟩ | ⟨x, y, h4, h5, h6⟩
        · obtain ⟨v', u', -, h7, h8, -⟩ := h2
          have : ∃ p, v none = .int 64 p := by
            obtain ⟨p, q, h9, -⟩ := h7.ad
            exact ⟨(p none).toInt, by rw [h8, h9]; rfl⟩
          obtain ⟨p, hp⟩ := this
          rw [h4] at hp
          simp only [RuntimeValue.int.injEq] at hp
          obtain ⟨rfl, -⟩ := hp
          exact ⟨x, y, h4, h5, h6⟩
        · obtain ⟨v', u', -, h7, h8, -⟩ := h2
          obtain ⟨p, q, h9, -⟩ := h7.ad
          have := h8 none
          rw [h4, h9] at this; cases this
      | _ => cases hf

theorem args_sound (h : Sim X s) : ∀ (ps : List MTy) (args : List MArg), args.length = ps.length →
    ((ps.zip args).all fun q => s.fits q.1 q.2.1) = true →
    ∃ vs us, (∀ i, args.mapM (fun a => X.R i a.1) = some (vs i)) ∧ args.mapM (fun a => X.ρ a.1) = some us ∧
      ArgsR X.H ps vs us
  | [], [], _, _ => ⟨_, _, fun _ => rfl, rfl, .nil⟩
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | t :: ps, a :: args, hl, hf => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hf
    obtain ⟨v, u, h1, h2⟩ := fits_sound h hf.1
    obtain ⟨vs, us, h3, h4, h5⟩ := args_sound h ps args (Nat.succ.inj hl) hf.2
    exact ⟨_, _, fun i => by simp only [List.mapM_cons, h1.1 i, h3 i]; rfl,
      by simp only [List.mapM_cons, h1.2, h4]; rfl, .cons h2 h5⟩

/-! ## Calls of the table -/

/-- The step of a call from the outcome of the callee. -/
theorem call_step (h : Sim X s) (hp : s.pend = none) {rt : MTy} {a : W → Interp (MemoryState × Array RuntimeValue)}
    {b : Interp (MemoryState × Array RuntimeValue)} (hS : SimO a b (Post X.lo X.hi X.Comp X.H X.m rt)) {r : String}
    (hs : ASt.set { s.killMem with armed := false } r (ofTy rt) = some s')
    {x : W → Interp (Regs × MemoryState)} {y : Interp (Regs × MemoryState)}
    (hx : ∀ i, x i = (a i >>= fun q => match q.2.toList with
      | [rv] => .ok ((X.R i).set r rv, q.1)
      | _ => .fail none))
    (hy : y = (b >>= fun q => match q.2.toList with
      | [rv] => .ok (X.ρ.set r rv, q.1)
      | _ => .fail none)) : OpS X s' x y := by
  rcases hS with ⟨e, h1⟩ | ⟨e, h1⟩ | ⟨i, e, h1⟩ | ⟨a', b', h1, h2, H', L', M', m', v, u, h3, h4, h5, h6, h7, h8, h9⟩
  · exact .failA ⟨e, by rw [hy, h1]; rfl⟩
  · exact .inr (.inl ⟨e, by rw [hx, h1]; rfl⟩)
  · exact .ub ⟨i, e, by rw [hx, h1]; rfl⟩
  have hs1 := h.after h3 h4 h5
  have e0 : ({ s.killMem with armed := false } : ASt) = { s.killMem with armed := false, pend := none } := by
    unfold ASt.killMem; rw [← hp]
  rw [e0] at hs
  have hav : AVC (X.mem H' L' M' m' none) (ofTy rt) v u := by
    cases rt <;> exact h9
  have := hs1.set hs hav
  refine .inr (.inr (.inr ⟨fun i => ((X.R i).set r (v i), M' i), (X.ρ.set r u, m'), fun i => ?_, ?_, (X.mem H' L' M' m' none).setR r v u,
    ⟨rfl, rfl, rfl, h3, h5, h6, rfl⟩, this, fun _ => rfl, rfl⟩))
  · rw [hx, h1, h7]; rfl
  · rw [hy, h2, h8]; rfl

/-! ## The allocator -/

theorem env_go (henv : ∀ e ∈ s.env, ∃ v u, X.RV e.1 v u ∧ AVC X e.2 v u) {r : String} {a : AV} (hra : r ∉ a.refs)
    {v : W → RuntimeValue} {u : RuntimeValue} (hv : AVC X a v u) :
    ∀ e ∈ (ASt.set.go r a s).env, ∃ v' u', (X.setR r v u).RV e.1 v' u' ∧ AVC (X.setR r v u) e.2 v' u' := by
  intro e he
  simp only [ASt.set.go, List.mem_cons, List.mem_filter, Bool.and_eq_true, bne_iff_ne,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at he
  rcases he with rfl | ⟨he, h1, h2⟩
  · exact ⟨v, u, Ctx.RV.setR_same r v u, hv.setR hra v u⟩
  · obtain ⟨v1, u1, h3, h4⟩ := henv e he
    exact ⟨v1, u1, h3.setR_ne h1 v u, h4.setR h2 v u⟩

theorem set_none {a : AV} {r : String} (hp : s.pend = none) (h : s.set r a = some s') :
    r ∉ a.refs ∧ s' = ASt.set.go r a s := by
  unfold ASt.set at h
  split at h
  · cases h
  rename_i h1
  rw [hp] at h
  exact ⟨by simpa using h1, (Option.some.inj h).symm⟩

/-- The oracle of the allocator, in every world. -/
theorem Orc.alloc {lo hi : Nat} {Comp : ByteArray → Bool} (hO : Orc lo hi Comp sig T cM cA) (M : W → MemoryState)
    (i : W) (a : Array RuntimeValue) : cM i (sym "pg_alloc") a (M i) = pgAlloc a (padW M i) := by
  cases i with
  | none => exact hO.alloc0 a _
  | some c => exact hO.allocS c a _

theorem poisoned_ne : ∀ (b : MemoryByte), b = .poisoned → b ≠ ⟨245, 0⟩ := by
  rintro _ rfl h
  have := congrArg (fun b => b.poison.toNat) h
  simp [MemoryByte.poisoned] at this

/-- **The allocator is sound.** -/
theorem alloc_sound (hT : TyOK T) (hO : Orc X.lo X.hi X.Comp sig T cM cA) (h : Sim X s) {r n : String} {tn : MTy}
    (hp : s.pend = none) {l lh : Nat} (hn : s.get n = some (.num l lh true)) (hl : 8 ≤ l) (hrn : r ≠ n)
    (hs : ((({ s.killTag with armed := false } : ASt).set r .hv).map fun s' =>
      { s' with pend := some (r, .raw n), facts := (r, true) :: s'.facts }) = some s') :
    OpS X s' (fun i => execOp T (cM i) (.call r .ptr "pg_alloc" [(n, tn)]) (X.R i, X.M i))
      (execOp T cA (.call r .ptr "pg_alloc" [(n, tn)]) (X.ρ, X.m)) := by
  obtain ⟨s1, hs1, rfl⟩ := Option.map_eq_some_iff.1 hs
  obtain ⟨vn, un, rn, x, y, e1, e2, h3⟩ := h.get hn
  have hx : ∀ i, execOp T (cM i) (.call r .ptr "pg_alloc" [(n, tn)]) (X.R i, X.M i) =
      (pgAlloc #[.int 64 x] (padW X.M i) >>= fun q => match q.2.toList with
        | [rv] => .ok ((X.R i).set r rv, q.1)
        | _ => .fail none) := fun i => by
    rw [← hO.alloc]
    simp only [execOp, List.mapM_cons, List.mapM_nil, rn.1 i, e1]; rfl
  have hy : execOp T cA (.call r .ptr "pg_alloc" [(n, tn)]) (X.ρ, X.m) =
      (raAlloc T slowFail #[.int 64 y] X.m >>= fun q => match q.2.toList with
        | [rv] => .ok (X.ρ.set r rv, q.1)
        | _ => .fail none) := by
    rw [← hO.allocA]
    simp only [execOp, List.mapM_cons, List.mapM_nil, rn.2, e2]; rfl
  rcases h3 with ⟨rfl, -⟩ | ⟨rfl, b, rfl, h4, -, h6⟩
  · -- a poison size
    have : (∃ e, pgAlloc #[.int 64 .poison] (padW X.M none) = .fail e) ∨
        ∃ e, pgAlloc #[.int 64 .poison] (padW X.M none) = .ub e := by
      cases hq : pgAlloc #[.int 64 .poison] (padW X.M none) with
      | fail e => exact .inl ⟨e, rfl⟩
      | ub e => exact .inr ⟨e, rfl⟩
      | ok q => simp [pgAlloc] at hq
    rcases this with ⟨e, h5⟩ | ⟨e, h5⟩
    · exact .inr (.inl ⟨e, by show execOp _ _ _ _ = _; rw [hx, h5]; rfl⟩)
    · exact .ub ⟨none, e, by show execOp _ _ _ _ = _; rw [hx, h5]; rfl⟩
  have h6 := h6 rfl
  have hpd : X.pd = none := by have := h.pend; rw [hp] at this; exact this
  have hmr := h.mr
  rw [hpd] at hmr
  obtain ⟨hpad, harm⟩ := hmr.pad
  have hbn : (UInt64.ofBitVec b).toNat = b.toNat := rfl
  rcases hpad.st.alloc_cases (UInt64.ofBitVec b) none with h7 | ⟨h7, h8⟩
  · exact .inr (.inl ⟨none, by show execOp _ _ _ _ = _; rw [hx, pgAlloc_bv, h7]; rfl⟩)
  rcases raAlloc_spec hT.ptr hpad.ar b with h9 | ⟨q, y, ex, h9, h10⟩
  · exact .failA ⟨none, by rw [hy, h9]; rfl⟩
  rw [hbn] at h7 h8
  obtain ⟨hmr', hpo⟩ := hpad.allocHeap harm h7 h6 h10
  have hbase := newCell_base hpad.st b.toNat none y ex
  generalize hcdef : newCell (padW X.M) b.toNat none y ex = c at hmr' hpo hbase
  have hcf : c.fr = none := by rw [← hcdef]; rfl
  have hcy : c.y = y := by rw [← hcdef]; rfl
  have hcn : c.n = b.toNat := by rw [← hcdef]; rfl
  have hcnum : c.num = false := by rw [← hcdef]; exact Cell.num_false (MemoryState.nextBase_mod _)
  have hsg : SameG X.m q.1 := by
    obtain ⟨a, ha, -⟩ := h10.mem
    exact ⟨pointerToGlobal_congr ha.globals fun s i _ => by rw [ha.objects],
      globalAt?_congr' ha.globals fun s i _ => by rw [ha.objects]⟩
  obtain ⟨hra, rfl⟩ := set_none (s := { s.killTag with armed := false }) hp hs1
  have hcH : ∀ d ∈ X.H, d ∈ c :: X.H := fun d hd => List.mem_cons_of_mem _ hd
  have henv : ∀ e ∈ ({ s.killTag with armed := false } : ASt).env, ∃ v u,
      (X.mem (c :: X.H) (X.L ++ [c]) (pushW (padW X.M) b.toNat none) q.1 (some c)).RV e.1 v u ∧
      AVC (X.mem (c :: X.H) (X.L ++ [c]) (pushW (padW X.M) b.toNat none) q.1 (some c)) e.2 v u := by
    intro e he
    obtain ⟨h11, h12⟩ := noTag he
    obtain ⟨v, u, h13, h14⟩ := h.env e h11
    exact ⟨v, u, h13, h14.ext (X.mem (c :: X.H) (X.L ++ [c]) (pushW (padW X.M) b.toNat none) q.1 (some c))
      hcH rfl hsg.1 rfl rfl fun r hr => absurd hr (h12 r)⟩
  have hv : AVC (X.mem (c :: X.H) (X.L ++ [c]) (pushW (padW X.M) b.toNat none) q.1 (some c)) .hv
      (fun i => .addr (.val (ptrAt (c.base i)))) (.addr (.val (ptrAt c.y))) :=
    .inr ⟨c, List.mem_cons_self, hcf, fun _ => rfl, rfl⟩
  have hgo := env_go henv hra hv
  have hcL : c ∈ X.L ++ [c] := List.mem_append_right _ (List.mem_singleton.2 rfl)
  have hpo' : ∀ k, k < c.n → ∀ w, (pushW (padW X.M) b.toNat none w).byte (UInt64.ofNat (c.base w + k)) = .poisoned := by
    rw [hcn]; exact hpo
  have hsm := hmr'.small c hcL hcf
  have hclo : CloW (fun s => X.Comp s = true) (pushW (padW X.M) b.toNat none) q.1 c := by
    have hcl : ∀ j, 8 * j + 8 ≤ c.n → CleanW (pushW (padW X.M) b.toNat none) q.1 c j := fun j hj i hi =>
      ⟨.poisoned, fun w => hpo' _ (by omega) w, fun h => absurd h (by decide)⟩
    refine ⟨fun h => hcl 1 (by omega), fun h => hcl 2 (by omega), fun _ h => .inl ⟨0, by decide, fun w => ?_⟩⟩
    rw [hpo' _ (by omega)]; decide
  have hold : ∀ d ∈ X.L, ∀ k, k < d.n → SameB X.M (pushW (padW X.M) b.toNat none) X.m q.1 d k := by
    intro d hd k hk
    refine ⟨fun w => by show (padW X.M w).byte _ = _; exact padW_byte w _, ?_⟩
    obtain ⟨a, ha, ha1, ha2⟩ := h10.mem
    have h11 := (h.mr.acc hd).posy
    have h12 := h.mr.ar.cell_state hd
    exact ha.bytes _ (by omega) (by omega)
  refine .inr (.inr (.inr ⟨fun i => ((X.R i).set r (.addr (.val (ptrAt (c.base i)))), pushW (padW X.M) b.toNat none i),
    (X.ρ.set r (.addr (.val (ptrAt c.y))), q.1), fun i => ?_, ?_,
    (X.mem (c :: X.H) (X.L ++ [c]) (pushW (padW X.M) b.toNat none) q.1 (some c)).setR r
      (fun i => .addr (.val (ptrAt (c.base i)))) (.addr (.val (ptrAt c.y))),
    ⟨rfl, rfl, rfl, hcH, hsg, h10.depth, rfl⟩,⟨hmr', hsg.gp h.gp, hgo, ?_, ?_, fun h => (by cases h), fun q hq => ?hq⟩, fun _ => rfl, rfl⟩))
  case hq =>
    simp only [ASt.set.go, List.mem_filter, bne_iff_ne] at hq
    obtain ⟨v1, u1, h3, c1, h4, h5⟩ := h.hp q hq.1
    exact ⟨v1, u1, Ctx.RV.setR_ne hq.2 _ _ h3, c1, hcH c1 h4, h5⟩
  · show execOp _ _ _ _ = _
    rw [hx, pgAlloc_bv, h8]; simp only [hbase]; rfl
  · rw [hy, h9]
    show (match q.2.toList with
      | [rv] => Interp.ok (X.ρ.set r rv, q.1)
      | _ => .fail none) = _
    rw [h10.val, hcy]
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · intro c' hc' _ hB
      have hB0 : (Ctx.setR (X.mem (c :: X.H) (X.L ++ [c]) (pushW (padW X.M) b.toNat none) q.1 (some c)) r
        (fun i => .addr (.val (ptrAt (c.base i)))) (.addr (.val (ptrAt c.y)))).IsB r c := fun i => by
          simp only [Ctx.setR]; rw [Regs.set_same]
      obtain rfl := Ctx.IsB.uniq hmr' (hmr'.st.sub _ hc') (hmr'.st.sub _ hcL) hB hB0
      exact ⟨fun _ => hcnum, hclo⟩
    · obtain ⟨hf1, hf2⟩ := List.mem_filter.1 hf
      have hne : f.1 ≠ r := by simpa using hf2
      have h11 := h.facts f hf1
      have hcase : ∀ c' ∈ X.L ++ [c], c' ∈ X.L ∨ c' = c := fun c' hc' => by simpa using hc'
      split <;> rename_i hf3 <;> simp only [hf3, ite_true, ite_false, Bool.false_eq_true] at h11
      · intro c' hc' hf' hB
        rcases hcase c' hc' with hc' | rfl
        · exact (h11 c' hc' hf' ((Ctx.IsB.setR_ne (u := .addr (.val (ptrAt c.y))) hne).1 hB)).imp id
            (·.same (fun k _ hk _ => hold c' hc' k hk) hsg.1)
        · exact ⟨fun _ => hcnum, hclo⟩
      · intro c' hc' hf' hB
        rcases hcase c' hc' with hc' | rfl
        · refine (h11 c' hc' hf' ((Ctx.IsB.setR_ne (u := .addr (.val (ptrAt c.y))) hne).1 hB)).imp id fun h12 ht => h12 fun i => ?_
          have h8 := (h.mr.small c' hc' hf').1
          rw [← (hold c' hc' 7 (by omega)).1 i]; exact ht i
        · exact ⟨fun _ => hcnum, fun ht => poisoned_ne _ (hpo' 7 (by omega) none) (ht none)⟩
  · refine ⟨c, hcL, rfl, hcf, fun i => by simp only [Ctx.setR]; rw [Regs.set_same],
      by simp only [Ctx.setR]; rw [Regs.set_same], b, ?_, hcn.symm, hcnum⟩
    refine Ctx.RV.setR_ne (fun h => hrn h.symm) _ _ ⟨fun i => ?_, ?_⟩
    · show X.R i n = _; rw [rn.1, e1]
    · show X.ρ n = _; rw [rn.2, e2]

/-! ## The free function -/

/-- **The free function is sound.** -/
theorem free_rel (hT : TyOK T) (h : MS X.lo X.hi X.Comp X.H X.L X.M X.m) {F : W → AllocFn} {G : AllocFn}
    (h0 : ∀ a m, F none a m = wFree a m) (hS : ∀ c a m, F (some c) a m = wFree a m)
    (hG : ∀ a m, G a m = raFree T a m) {v : W → RuntimeValue} {u : RuntimeValue} (hv : VHeap X.H v u) :
    SimO (fun i => F i #[v i] (X.M i)) (G #[u] X.m) (Post X.lo X.hi X.Comp X.H X.m .ptr) := by
  obtain ⟨c, hc, hf, h1, h2⟩ := hv
  cases hN : c.num with
  | true =>
    -- the address of a number cell
    have hub : F none #[v none] (X.M none) = .ub none := by
      rw [h0, h1]
      unfold wFree
      cases hk : NumB.k with
      | none => have := h.mr.st.geo.old hk c hc; rw [hN] at this; cases this
      | some K =>
        have hlt := Cell.base_lt h.mr.st.geo hc none
        have := (Cell.base_num c none).2 hN
        simp [al16, ptrAt_toNat (show c.base none < 2 ^ 64 by omega), this]
    exact .inr (.inr (.inl ⟨none, none, hub⟩))
  | false =>
  have hfree : ∀ i m, wFree #[.addr (.val (ptrAt (c.base i)))] m = pgFreeModel #[.addr (.val (ptrAt (c.base i)))] m := by
    intro i m
    unfold wFree
    cases hk : NumB.k with
    | none => rfl
    | some K =>
      have hlt := Cell.base_lt h.mr.st.geo hc i
      have h3 : c.base i % 16 = 0 := by
        have h4 := Cell.base_mod h.mr.st.geo hc i
        have h5 : ¬ c.base i % 16 = 8 := fun h => by rw [(Cell.base_num c i).1 h] at hN; cases hN
        omega
      simp [al16, ptrAt_toNat (show c.base i < 2 ^ 64 by omega), h3]
  · by_cases hcL : c ∈ X.L
    · obtain ⟨L1, L2, hL⟩ := List.append_of_mem hcL
      obtain ⟨sg, hsg⟩ := hT.int 16 (.inr (.inl rfl))
      have hmr := h.mr
      rw [hL] at hmr
      obtain ⟨M', m', h3, h4, h5⟩ := hmr.free hT.ptr hsg hf hN
      have hF : ∀ i, F i #[v i] (X.M i) = .ok (M' i, #[.addr (.val (ptrAt (c.base i)))]) := fun i => by
        cases i with
        | none => rw [h0, h1, hfree]; exact h3 none
        | some k => rw [hS, h1, hfree]; exact h3 (some k)
      have hsg : SameG X.m m' := by
        have e1 := fun s => (h.mr.ptrG none s).symm
        have e2 := fun s => (h5.ptrG none s).symm
        have e3 := fun s => (h.mr.globAt none s).symm
        have e4 := fun s => (h5.globAt none s).symm
        have h6 := h3 none
        rw [pgFree_eq] at h6
        split at h6
        · rename_i j _
          simp only [Interp.ok.injEq, Prod.mk.injEq] at h6
          have h7 := h6.1
          refine ⟨fun s => ?_, fun s => ?_⟩
          · rw [e1, e2, ← h7]
            exact pointerToGlobal_congr (m := X.M none) (m' := killAt (X.M none) j) rfl (fun s i _ => killAt_base _ _ _) s
          · rw [e3, e4, ← h7]
            exact globalAt?_congr' (m := X.M none) (m' := killAt (X.M none) j) rfl (fun s i _ => killAt_base _ _ _) s
        · cases h6
      have hd : m'.depth = X.m.depth := by
        rw [← h5.dep none, ← h.mr.dep none]
        have h6 := h3 none
        rw [pgFree_eq] at h6
        split at h6
        · simp only [Interp.ok.injEq, Prod.mk.injEq] at h6
          rw [← h6.1]; rfl
        · cases h6
      exact .inr (.inr (.inr ⟨_, _, hF, by rw [hG, h2]; exact h4, X.H, L1 ++ L2, M', m', _, _, fun _ h => h,
        ⟨h5, hsg.gp h.gp⟩, hsg, hd, fun _ => rfl, rfl, .inr ⟨c, hc, hf, fun _ => rfl, rfl⟩⟩))
    · -- a dead cell
      cases hq : pgFreeModel #[.addr (.val (ptrAt (c.base none)))] (X.M none) with
      | fail e => exact .inr (.inl ⟨e, by simp only [h0, h1, hfree]; exact hq⟩)
      | ub e => exact .inr (.inr (.inl ⟨none, e, by simp only [h0, h1, hfree]; exact hq⟩))
      | ok r =>
        obtain ⟨c', h3, -, h4, h5⟩ := pgFree_hit h.mr.st hq
        have hb := Cell.base_lt h.mr.st.geo hc none
        rw [ptrAt_toNat (by omega)] at h5
        by_cases he : c' = c
        · exact absurd (he ▸ h3) hcL
        · have := base_disj h.mr.st.geo (h.mr.st.sub c' h3) hc he none
          omega

/-- **A request of `2^64 - 1` bytes fails**, so every state after it is sound. -/
theorem alloc_huge (hO : Orc X.lo X.hi X.Comp sig T cM cA) (h : Sim X s) {r n : String} {tn : MTy} {s' : ASt}
    {l lh : Nat} {al : Bool} (hn : s.get n = some (.num l lh al)) (hl : l = 18446744073709551615) :
    OpS X s' (fun i => execOp T (cM i) (.call r .ptr "pg_alloc" [(n, tn)]) (X.R i, X.M i))
      (execOp T cA (.call r .ptr "pg_alloc" [(n, tn)]) (X.ρ, X.m)) := by
  obtain ⟨vn, un, rn, x, y, e1, e2, h3⟩ := h.get hn
  have hy : execOp T cA (.call r .ptr "pg_alloc" [(n, tn)]) (X.ρ, X.m) =
      (raAlloc T slowFail #[.int 64 y] X.m >>= fun q => match q.2.toList with
        | [rv] => .ok (X.ρ.set r rv, q.1)
        | _ => .fail none) := by
    rw [← hO.allocA]
    simp only [execOp, List.mapM_cons, List.mapM_nil, rn.2, e2]; rfl
  rcases h3 with ⟨rfl, -⟩ | ⟨rfl, b, rfl, h4, -, -⟩
  · -- a poison size fails or is undefined in the concrete run
    have hx : ∀ i, execOp T (cM i) (.call r .ptr "pg_alloc" [(n, tn)]) (X.R i, X.M i) =
        (pgAlloc #[.int 64 .poison] (padW X.M i) >>= fun q => match q.2.toList with
          | [rv] => .ok ((X.R i).set r rv, q.1)
          | _ => .fail none) := fun i => by
      rw [← hO.alloc]
      simp only [execOp, List.mapM_cons, List.mapM_nil, rn.1 i, e1]; rfl
    have : (∃ e, pgAlloc #[.int 64 .poison] (padW X.M none) = .fail e) ∨
        ∃ e, pgAlloc #[.int 64 .poison] (padW X.M none) = .ub e := by
      cases hq : pgAlloc #[.int 64 .poison] (padW X.M none) with
      | fail e => exact .inl ⟨e, rfl⟩
      | ub e => exact .inr ⟨e, rfl⟩
      | ok q => simp [pgAlloc] at hq
    rcases this with ⟨e, h5⟩ | ⟨e, h5⟩
    · exact .inr (.inl ⟨e, by show execOp _ _ _ _ = _; rw [hx, h5]; rfl⟩)
    · exact .ub ⟨none, e, by show execOp _ _ _ _ = _; rw [hx, h5]; rfl⟩
  · have hb := b.isLt
    have hfail : raAlloc T slowFail #[.int 64 (.val b)] X.m = .fail none := by
      unfold raAlloc
      simp only
      rw [if_neg]
      · rfl
      · simp only [allocClasses]; omega
    exact .failA ⟨none, by rw [hy, hfail]; rfl⟩

/-! ## All calls -/

theorem Sim.ms (h : Sim X s) (hp : s.pend = none) : MS X.lo X.hi X.Comp X.H X.L X.M X.m := by
  have hpd : X.pd = none := by have := h.pend; rw [hp] at this; exact this
  have := h.mr; rw [hpd] at this
  exact ⟨this, h.gp⟩

theorem call_exec (call : CallOracle) (r f : String) (rty : MTy) (args : List MArg) (R : Regs) (mm : MemoryState)
    {vs : List RuntimeValue} (h : args.mapM (fun a => R a.1) = some vs) :
    execOp T call (.call r rty f args) (R, mm) = (call (sym f) vs.toArray mm >>= fun q => match q.2.toList with
      | [rv] => .ok (R.set r rv, q.1)
      | _ => .fail none) := by
  simp only [execOp, h]; rfl

/-- **Calls are sound.** -/
theorem call_sound (hT : TyOK T) (hO : Orc X.lo X.hi X.Comp sig T cM cA) (h : Sim X s) {r f : String} {rty : MTy}
    {args : List MArg} (hs : stOp sig X.Comp s (.call r rty f args) = some s') :
    OpS X s' (fun i => execOp T (cM i) (.call r rty f args) (X.R i, X.M i))
      (execOp T cA (.call r rty f args) (X.ρ, X.m)) := by
  simp only [stOp, stCall] at hs
  split at hs
  · cases hs
  rename_i hp
  have hp : s.pend = none := Classical.not_not.1 hp
  split at hs
  · rename_i hf; subst hf
    split at hs
    case h_2 => cases hs
    rename_i n tn
    split at hs
    case h_2 => cases hs
    rename_i l lh al hn
    split at hs
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hl, rfl⟩ := hc
      obtain rfl := Option.some.inj hs
      exact alloc_huge hO h hn hl
    split at hs
    case isFalse => cases hs
    rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc
    obtain ⟨⟨⟨rfl, hl⟩, rfl⟩, hrn⟩ := hc
    exact alloc_sound hT hO h hp hn hl hrn hs
  rename_i hna
  split at hs
  · rename_i hf; subst hf
    split at hs
    case h_2 => cases hs
    rename_i a ta
    split at hs
    case isFalse => cases hs
    rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨ha, rfl⟩ := hc
    obtain ⟨v, u, h1, h2⟩ := h.hp a (List.contains_iff_mem.1 ha)
    refine call_step h hp (rt := .ptr) (free_rel (F := fun i => cM i (sym "pg_free")) hT (h.ms hp) hO.free0 hO.freeS hO.freeA h2) hs
      (fun i => call_exec _ _ _ _ _ _ _ (vs := [v i]) ?_) (call_exec _ _ _ _ _ _ _ (vs := [u]) ?_)
    · simp only [List.mapM_cons, List.mapM_nil, h1.1 i]; rfl
    · simp only [List.mapM_cons, List.mapM_nil, h1.2]; rfl
  rename_i hnf
  have hna' : sym f ≠ sym "pg_alloc" := fun h => hna (sym_inj h)
  have hnf' : sym f ≠ sym "pg_free" := fun h => hnf (sym_inj h)
  split at hs
  · rename_i hsg
    cases hvs : args.mapM (fun a => X.ρ a.1) with
    | none => exact .failA ⟨none, by simp only [execOp, hvs]⟩
    | some us =>
      obtain ⟨e, he⟩ := hO.unk _ hsg hna' hnf' us.toArray X.m
      exact .failA ⟨e, by rw [call_exec _ _ _ _ _ _ _ hvs, he]; rfl⟩
  · rename_i ps rt hsg
    split at hs
    case isFalse => cases hs
    rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨rfl, hcm⟩, hlen⟩, hall⟩ := hc
    obtain ⟨vs, us, h1, h2, h3⟩ := args_sound h ps args hlen hall
    have hms := h.ms hp
    exact call_step h hp (hO.fn _ _ _ hsg hcm hna' hnf' _ _ _ _ hms vs us h3) hs
      (fun i => call_exec _ _ _ _ _ _ _ (h1 i)) (call_exec _ _ _ _ _ _ _ h2)

/-- The arguments that the check accepts for an indirect call. -/
theorem cArgs_sound (h : Sim X s) {args : List MArg} (ha : s.cArgs args = true) :
    ∃ vs us, (∀ i, args.mapM (fun a => X.R i a.1) = some (vs i)) ∧ args.mapM (fun a => X.ρ a.1) = some us ∧
      CompArgs X.H vs us := by
  unfold ASt.cArgs at ha
  split at ha
  · rename_i a ta
    simp only [decide_eq_true_eq] at ha
    obtain ⟨va, ua, ra, c, h5, h6, h7, h8⟩ := h.get ha
    refine ⟨fun i => [.addr (.val (ptrAt (c.base i)))], [.addr (.val (ptrAt c.y))], fun i => ?_, ?_,
      .inl ⟨c, h5, h6, fun _ => rfl, rfl⟩⟩
    · simp only [List.mapM_cons, List.mapM_nil, ra.1 i, h7]; rfl
    · simp only [List.mapM_cons, List.mapM_nil, ra.2, h8]; rfl
  · rename_i hne
    have hall : (((List.replicate args.length MTy.ptr).zip args).all fun q => s.fits q.1 q.2.1) = true := by
      refine List.all_eq_true.2 fun q hq => ?_
      obtain ⟨h1, h2⟩ := List.of_mem_zip hq
      rw [(List.mem_replicate.1 h1).2]
      exact List.all_eq_true.1 ha q.2 h2
    obtain ⟨vs, us, h1, h2, h3⟩ := args_sound h (List.replicate args.length .ptr) args (by simp) hall
    refine ⟨vs, us, h1, h2, .inr ⟨args.length, fun hl => ?_, h3⟩⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
    exact hne a.1 a.2 rfl

/-- **Indirect calls are sound.** -/
theorem callInd_sound (hO : Orc X.lo X.hi X.Comp sig T cM cA) (h : Sim X s) {r fp : String} {rty : MTy}
    {args : List MArg} (hs : stOp sig X.Comp s (.callInd r rty fp args) = some s') :
    OpS X s' (fun i => execOp T (cM i) (.callInd r rty fp args) (X.R i, X.M i))
      (execOp T cA (.callInd r rty fp args) (X.ρ, X.m)) := by
  simp only [stOp] at hs
  split at hs
  case h_2 => cases hs
  rename_i hp hfp
  split at hs
  case isFalse => cases hs
  rename_i hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨ha, rfl⟩ := hc
  obtain ⟨vf, uf, rf, ⟨x, y, e1, e2, h3⟩, h4⟩ := h.get hfp
  obtain ⟨vs, us, mM, mA, h5⟩ := cArgs_sound h ha
  cases x with
  | poison => exact .ub ⟨none, none, by simp only [execOp, rf.1, e1, mM]⟩
  | val q =>
    obtain rfl : y = .val q := h3.resolve_left (by intro h; cases h)
    obtain ⟨g, h9, h10⟩ := h4 q e1
    have h11 := h.gp g q h10
    have hms := h.ms hp
    refine call_step h hp (hO.comp g h9 _ _ _ _ hms vs us h5) hs (fun i => ?_) ?_
    · simp only [execOp, rf.1, e1, mM, h.mr.globAt i, h11]; rfl
    · simp only [execOp, rf.2, e2, mA, h11]; rfl

/-- **`alloca` is sound.** -/
theorem alloca_sound (h : Sim X s) {r n : String} (hs : stOp sig X.Comp s (.alloca r n) = some s') :
    OpS X s' (fun i => execOp T (cM i) (.alloca r n) (X.R i, X.M i))
      (execOp T cA (.alloca r n) (X.ρ, X.m)) := by
  simp only [stOp] at hs
  split at hs
  case h_2 => cases hs
  rename_i l lh hp harm hn
  obtain ⟨vn, un, rn, x, y, e1, e2, h3⟩ := h.get hn
  rcases h3 with ⟨rfl, -⟩ | ⟨rfl, b, rfl, h4, -, h6⟩
  · refine .inr (.inl ⟨none, ?_⟩)
    simp only [execOp, rn.1, e1]
  have h6 := h6 rfl
  have hpd : X.pd = none := by have := h.pend; rw [hp] at this; exact this
  have hmr := h.mr
  rw [hpd] at hmr
  have hx : ∀ i, execOp T (cM i) (.alloca r n) (X.R i, X.M i) =
      ((X.M i).alloc ⟨b⟩ (some X.m.depth) >>= fun q => .ok ((X.R i).set r (.addr (.val q.2)), q.1)) := fun i => by
    simp only [execOp, rn.1, e1, hmr.dep i]; rfl
  have hy : execOp T cA (.alloca r n) (X.ρ, X.m) =
      (X.m.alloc ⟨b⟩ (some X.m.depth) >>= fun q => .ok (X.ρ.set r (.addr (.val q.2)), q.1)) := by
    simp only [execOp, rn.2, e2]; rfl
  have hbn : (⟨b⟩ : UInt64).toNat = b.toNat := rfl
  rcases hmr.st.alloc_cases ⟨b⟩ (some X.m.depth) with h7 | ⟨h7, h8⟩
  · exact .inr (.inl ⟨none, by show execOp _ _ _ _ = _; rw [hx, h7]; rfl⟩)
  cases hq : X.m.alloc ⟨b⟩ (some X.m.depth) with
  | fail e => exact .failA ⟨e, by rw [hy, hq]; rfl⟩
  | ub e => unfold MemoryState.alloc at hq; dsimp only at hq; split at hq <;> cases hq
  | ok q =>
    obtain ⟨m', p⟩ := q
    have hmr' := hmr.allocStack (h.armed harm) h7 h6 hq
    obtain ⟨hm', -⟩ := alloc_ok hq
    have hbase := newCell_base hmr.st b.toNat (some X.m.depth) p.address.toNat 0
    have hbn' : (⟨b⟩ : UInt64).toNat = b.toNat := rfl
    rw [hbn'] at hmr' h8
    generalize hcdef : newCell X.M b.toNat (some X.m.depth) p.address.toNat 0 = c at hmr' hbase
    have hcf : c.fr = some X.m.depth := by rw [← hcdef]; rfl
    have hcy : c.y = p.address.toNat := by rw [← hcdef]; rfl
    have hsg : SameG X.m m' := by
      have hob : ∀ (s : ByteArray) (i : Nat), X.m.globals[s]? = some i →
          m'.objects[i]?.map (·.base) = X.m.objects[i]?.map (·.base) := fun s i hi => by
        have h1 := (hmr.gbase none s i hi).1
        rw [hm']; simp only [Array.getElem?_push_lt h1, Array.getElem?_eq_getElem h1]
      have hgl : m'.globals = X.m.globals := by rw [hm']
      exact ⟨pointerToGlobal_congr hgl hob, globalAt?_congr' hgl hob⟩
    have hcH : ∀ d ∈ X.H, d ∈ c :: X.H := fun d hd => List.mem_cons_of_mem _ hd
    have hL : ∀ d ∈ X.L ++ [c], d.fr = none → d ∈ X.L := fun d hd hf => by
      rcases List.mem_append.1 hd with h | h
      · exact h
      · rw [List.mem_singleton.1 h, hcf] at hf; cases hf
    have hsb : ∀ d k, SameB X.M (pushW X.M b.toNat (some X.m.depth)) X.m m' d k := fun d k =>
      ⟨fun w => rfl, by rw [hm']; rfl⟩
    have hS1 : Sim (X.mem (c :: X.H) (X.L ++ [c]) (pushW X.M b.toNat (some X.m.depth)) m' none)
        { s with armed := false } := by
      refine ⟨hmr', hsg.gp h.gp, fun e he => ?_, fun f hf => ?_, ?_, fun h => (by cases h), fun q hq => ?hq⟩
      case hq =>
        obtain ⟨v1, u1, h3, c1, h4, h5⟩ := h.hp q hq
        exact ⟨v1, u1, h3, c1, hcH c1 h4, h5⟩
      · obtain ⟨v, u, h13, h14⟩ := h.env e he
        exact ⟨v, u, h13, h14.ext (X.mem (c :: X.H) (X.L ++ [c]) (pushW X.M b.toNat (some X.m.depth)) m' none)
          hcH rfl hsg.1 rfl rfl fun r _ ht d hd hf hB => ht d (hL d hd hf) hf hB⟩
      · have h11 := h.facts f hf
        split <;> rename_i hf3 <;> simp only [hf3, ite_true, ite_false, Bool.false_eq_true] at h11
        · exact fun d hd hf hB => (h11 d (hL d hd hf) hf hB).imp id (·.same (fun k _ _ _ => hsb d k) hsg.1)
        · exact fun d hd hf hB => h11 d (hL d hd hf) hf hB
      · show PdC _ s.pend
        rw [hp]; rfl
    have hav : AVC (X.mem (c :: X.H) (X.L ++ [c]) (pushW X.M b.toNat (some X.m.depth)) m' none) .sp
        (fun i => .addr (.val (ptrAt (c.base i)))) (.addr (.val p)) :=
      ⟨c, List.mem_cons_self, by rw [hcf]; simp, fun _ => rfl, by rw [hcy]; congr 2; cases p; simp [ptrAt]⟩
    refine .inr (.inr (.inr ⟨fun i => ((X.R i).set r (.addr (.val (ptrAt (c.base i)))), pushW X.M b.toNat (some X.m.depth) i),
      (X.ρ.set r (.addr (.val p)), m'), fun i => ?_, by rw [hy, hq]; rfl,
      (X.mem (c :: X.H) (X.L ++ [c]) (pushW X.M b.toNat (some X.m.depth)) m' none).setR r _ _,
      ⟨rfl, rfl, rfl, hcH, hsg, by show m'.depth = _; rw [hm'], rfl⟩, hS1.set hs hav, fun _ => rfl, rfl⟩))
    show execOp _ _ _ _ = _
    rw [hx, h8]; simp only [hbase]; rfl

/-- **Operations are sound.** -/
theorem op_sound (hT : TyOK T) (hO : Orc X.lo X.hi X.Comp sig T cM cA) (h : Sim X s) (o : MOp)
    (hs : stOp sig X.Comp s o = some s') (hN : NOpt (opN X.ap s o)) :
    OpS X s' (fun i => execOp T (cM i) o (X.R i, X.M i)) (execOp T cA o (X.ρ, X.m)) := by
  cases o with
  | const r ty v => exact const_sound h hs
  | binop r op ty a b => exact binop_sound h hs
  | icmp r pred ty a b => exact icmp_sound h hs
  | cast r op src dst a => exact cast_sound h hs
  | gep r b off => exact gep_sound h hs
  | gepDyn r b i => exact gepDyn_sound h hs
  | load r ty p => exact load_sound hT h hs hN
  | store v ty p => exact store_sound h hs hN
  | call r rty f args => exact call_sound hT hO h hs
  | callInd r rty fp args => exact callInd_sound hO h hs
  | addressof r g => exact addressof_sound h hs
  | alloca r n => exact alloca_sound h hs
  | memcpy d q n => exact copy_sound h hs hN

theorem Orc.step {X' : Ctx} (hO : Orc X.lo X.hi X.Comp sig T cM cA) (hst : Step X X') :
    Orc X'.lo X'.hi X'.Comp sig T cM cA := by
  rw [hst.lo, hst.hi, hst.comp]; exact hO

/-- The second check holds behind an operation. -/
theorem NOpt.ops {ap : Bool} {Comp : ByteArray → Bool} {s s1 : ASt} {o : MOp} {os : List MOp} {term : MTerm}
    (h : NOpt (opsN ap sig Comp s (o :: os) term)) (h1 : stOp sig Comp s o = some s1) :
    NOpt (opN ap s o) ∧ NOpt (opsN ap sig Comp s1 os term) := by
  rcases h with h | h
  · exact ⟨.inl h, .inl h⟩
  · simp only [opsN, h1, Bool.and_eq_true] at h
    exact ⟨.inr h.1, .inr h.2⟩

/-- The second check gives the condition on the terminator. -/
theorem NOpt.term {ap : Bool} {Comp : ByteArray → Bool} {term : MTerm} : ∀ {os : List MOp} {s s' : ASt},
    NOpt (opsN ap sig Comp s os term) → stOps sig Comp s os = some s' → NOpt (termN ap s' term)
  | [], s, s', h, hs => by cases hs; exact h
  | o :: os, s, s', h, hs => by
    simp only [stOps, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨s1, h1, h2⟩ := hs
    exact NOpt.term (h.ops h1).2 h2

/-- **The operations of a block are sound.** -/
theorem ops_sound (hT : TyOK T) {term : MTerm} : ∀ (os : List MOp) {X : Ctx} {s s' : ASt},
    Orc X.lo X.hi X.Comp sig T cM cA →
    Sim X s → stOps sig X.Comp s os = some s' → NOpt (opsN X.ap sig X.Comp s os term) →
    OpS X s' (fun i => execOps T (cM i) os (X.R i, X.M i)) (execOps T cA os (X.ρ, X.m))
  | [], X, s, s', _, h, hs, _ => by
    cases hs
    exact .inr (.inr (.inr ⟨_, _, fun _ => rfl, rfl, X, .refl X, h, fun _ => rfl, rfl⟩))
  | o :: os, X, s, s', hO, h, hs, hN => by
    simp only [stOps, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨s1, h1, h2⟩ := hs
    simp only [execOps_cons]
    refine SimO.bind (op_sound hT hO h o h1 (hN.ops h1).1) (fun a b hab => ?_)
    obtain ⟨X', hst, hS, ha, rfl⟩ := hab
    obtain rfl : a = fun i => (X'.R i, X'.M i) := funext ha
    refine (ops_sound hT os (hO.step hst) hS (by rw [hst.comp]; exact h2)
      (by rw [hst.comp, hst.ap]; exact (hN.ops h1).2)).mono ?_
    rintro a b ⟨X2, hst2, h3⟩
    exact ⟨X2, hst.trans hst2, h3⟩

end PureVeir.Proof.Arena
