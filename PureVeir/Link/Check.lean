module

public import PureVeir.Link.Kernels
public import PureVeir.Link.Oracle
public import PureVeir.Proof.Prim.Stub

/-!
# The present statements follow from `OracleMeets`

* `addRun_of_meets`: `KernelRuns.add` from the contract `addC` (a length at run time).
* `permSpec_of_meets`: `KernelSpec` at `[arr n] -> arr n` from `permC n`; `keccakSpec_of_meets` is `n = 25`.
  `permTotal_of_returns`: `KernelTotal` for the same signature, from `OracleReturns`.
* `mulRun_of_meets`: `KernelRuns.mul` from `mulC`.
* `chainSpec_of_meets`, `sha256Spec_of_meets`: `KernelSpec` for the updates in place, from `chainC` and
  `sha256C`, on the domain of the contract.
-/

@[expose] public section

namespace PureVeir.Link

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.Prim
open PureVeir.Proof.Mpn hiding Apart

/-! ## From lists of numbers and of `UInt64` to words -/

/-- Numbers as words. -/
def ofNats (ls : List Nat) : List Word := ls.map (BitVec.ofNat 64)

theorem ofNats_toNat {ls : List Nat} (h : Limbs ls) : (ofNats ls).map BitVec.toNat = ls := by
  rw [ofNats, List.map_map]
  exact (List.map_congr_left (g := id) fun x hx => word_toNat (h x hx)).trans (List.map_id ls)

theorem value_eq : ∀ ws : List Word, value ws = lval (ws.map BitVec.toNat)
  | [] => rfl
  | w :: ws => by simp only [value, List.map_cons, lval_cons, value_eq ws]

theorem wordsIn_ofNats {m : MemoryState} {a : Nat} {ls : List Nat} (h : WordsAt m a ls) :
    WordsIn m a (ofNats ls) := by
  unfold WordsIn; rw [ofNats_toNat h.2.1]; exact h

theorem WritesIn.one {m m' : MemoryState} {a n : Nat} (h : WritesIn m m' [(a, n)]) : Writes m m' a n :=
  ⟨h.objects, h.globals, h.heapLimit, h.depth, fun b hb hd => h.bytes b hb fun q hq => by
    obtain rfl := List.mem_singleton.mp hq
    simp only [InPlace]; omega⟩

/-- `UInt64` words as words. -/
def ofU (ws : List UInt64) : List Word := ws.map UInt64.toBitVec

theorem ofU_nats (ws : List UInt64) : (ofU ws).map BitVec.toNat = nats ws := by
  simp [ofU, nats, Function.comp_def]

theorem ofU_length (ws : List UInt64) : (ofU ws).length = ws.length := by simp [ofU]

theorem wordsIn_ofU {m : MemoryState} {a : Nat} {ws : List UInt64} (hh : HeapHolds m a (8 * ws.length)) :
    FlatAt m a ws → WordsIn m a (ofU ws) := fun h => by
  unfold WordsIn; rw [ofU_nats]; exact ((flatAt_iff hh).mp h).words

theorem flatAt_of_wordsIn {m : MemoryState} {a : Nat} {ws : List UInt64} (hh : HeapHolds m a (8 * ws.length))
    (h : WordsIn m a (ofU ws)) : FlatAt m a ws := by
  unfold WordsIn at h; rw [ofU_nats] at h
  exact (flatAt_iff hh).mpr ⟨by simpa using hh, h.2⟩

/-- `StackRoom` of the stub gives `CallRoom`, if the frame of the stub covers the call. -/
theorem CallRoom.of_stackRoom {I : Isa} {k : I.Code} {c : Contract} {sp : Nat} {fr : KFrame} {m : MemoryState}
    (h : StackRoom sp fr m) (hok : I.spOk sp) (hlt : sp < 2 ^ 64) (h1 : c.stack + I.link ≤ fr.low)
    (h2 : I.opnds c.args.length ≤ fr.opnds) (h3 : ∀ q ∈ I.fixed k, q ∈ fr.fixed) : CallRoom I k c sp m := by
  obtain ⟨g1, g2, g3, g4⟩ := h
  refine ⟨⟨hok, hlt, by omega, by omega, fun q hq => ⟨(g3 q (h3 q hq)).1, ?_⟩⟩, fun o ho hl => ?_,
    fun o ho hl _ q hq => g4 q (List.mem_cons_of_mem _ (h3 q hq)) o ho hl⟩
  · have := (g3 q (h3 q hq)).2
    simp only [Isa.stack, Apart]; omega
  · have := g4 _ List.mem_cons_self o ho hl
    simp only [Isa.stack, Apart] at this ⊢; omega

/-! ## Addition at a length known at run time -/

/-- **`KernelRuns.add` from the contract**, for each number of bytes of stack. -/
theorem addRun_of_meets {f : Ext} {stack : Nat} (h : OracleMeets f (addC stack)) : LinRun kAdd f := by
  intro m rp ap bp as bs n hp
  have h1 := hp.r.lt
  have h2 := hp.a.1.lt
  have h3 := hp.b.1.lt
  have ela := hp.la
  have elb := hp.lb
  have e0 := word_toNat (show rp < 2 ^ 64 by omega)
  have e1 := word_toNat (show ap < 2 ^ 64 by omega)
  have e2 := word_toNat (show bp < 2 ^ 64 by omega)
  have e3 := word_toNat (show n < 2 ^ 64 by omega)
  let l : List Word := [BitVec.ofNat 64 rp, BitVec.ofNat 64 ap, BitVec.ofNat 64 bp, BitVec.ofNat 64 n]
  let b : Contents := fun i => if i = 1 then ofNats as else if i = 2 then ofNats bs else []
  have hx0 : Args.ofList l 0 = BitVec.ofNat 64 rp := rfl
  have hx1 : Args.ofList l 1 = BitVec.ofNat 64 ap := rfl
  have hx2 : Args.ofList l 2 = BitVec.ofNat 64 bp := rfl
  have hx3 : Args.ofList l 3 = BitVec.ofNat 64 n := rfl
  have hv : (addC stack).vals l = args3 rp ap bp n := by
    simp [Contract.vals, addC, l, ArgKind.val, args3, e0, e1, e2, e3]
  have hpre : OraclePre (addC stack) m l b := by
    refine ⟨hp.inv, rfl, ?_, ⟨?_, ?_⟩, ?_, trivial⟩
    · intro r hr
      simp only [addC, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp only [Contract.place, hx0, hx1, hx2, hx3, e0, e1, e2, e3]
      · exact hp.r
      · exact ela ▸ hp.a.1
      · exact elb ▸ hp.b.1
    · intro r hr
      simp only [addC, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp only [Contract.place, hx0, hx1, hx2, hx3, e0, e1, e2, e3] <;> omega
    · intro i j r q hij hi hj
      match i with
      | 0 =>
        simp only [addC, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        have ha := hp.oa
        have hb := hp.ob
        unfold BelowOrPast at ha hb
        match j with
        | 1 =>
          simp only [addC, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hj
          subst hj
          simp only [addC, ite_true, Overlap.below, Contract.place, hx0, hx1, hx3, e0, e1, e3]; omega
        | 2 =>
          simp only [addC, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hj
          subst hj
          simp only [addC, ite_true, Overlap.below, Contract.place, hx0, hx2, hx3, e0, e2, e3]; omega
        | j + 3 => simp [addC] at hj
      | i + 1 => simp [addC, Overlap.any]
    · intro i
      match i with
      | 0 => simp [addC, Access.reads, b]
      | 1 => simpa [addC, Access.reads, b, hx1, hx3, e1, e3, ofNats, ela] using wordsIn_ofNats hp.a
      | 2 => simpa [addC, Access.reads, b, hx2, hx3, e2, e3, ofNats, elb] using wordsIn_ofNats hp.b
      | i + 3 => simp [addC, b]
  have := h m l b hpre
  rw [hv] at this
  refine this.mono fun r hr => ?_
  obtain ⟨hw, u, d, w, hu, hres, hd, hpost⟩ := hr
  have hd0 : (d 0).length = n ∧ WordsIn r.1 rp (d 0) := by
    simpa [addC, Access.writes, hx0, hx3, e0, e3] using hd 0
  have hw' : Writes m r.1 rp (8 * n) := WritesIn.one (by
    simpa [Contract.out, addC, Access.writes, Contract.place, hx0, hx3, e0, e3] using hw)
  have hval : lval ((d 0).map BitVec.toNat) + BitVec.toNat w * 2 ^ (64 * as.length) = lval as + lval bs := by
    have hq : value (d 0) + 2 ^ (64 * n) * BitVec.toNat w = value (ofNats as) + value (ofNats bs) := by
      simpa [addC, hx3, e3, b] using hpost
    rw [value_eq, value_eq, value_eq, ofNats_toNat hp.a.2.1, ofNats_toNat hp.b.2.1] at hq
    rw [ela, Nat.mul_comm]; exact hq
  have huniq := kAdd_unique hd0.2.2.1 (by rw [List.length_map, hd0.1, ela]) hval
  rw [← huniq]
  exact ⟨by rw [hu, hres], hw', hd0.2⟩

/-! ## A permutation at a fixed length -/

/-- `[arr n] -> arr n`, the operands `(dst, src)`. -/
def permSig (nm : Lean.Name) (n : Nat) (rc : Bool) : StubSig := { args := [.arr nm n], res := .arr nm n, rc }

theorem wordsIn_unique {m : MemoryState} {a : Nat} {xs ys : List Word} (h : WordsIn m a xs) (h' : WordsIn m a ys)
    (hl : xs.length = ys.length) : xs = ys :=
  List.map_inj_right (fun _ _ => BitVec.eq_of_toNat_eq) |>.mp (h.unique h' (by simpa using hl))

/-- The precondition of the stub at `permSig` is the one of `permC`, with the operands in the form of `vals`. -/
theorem permPre {nm : Lean.Name} {n stack : Nat} {rc : Bool} {F : List Word → List Word} {m : MemoryState}
    {dst : Nat} {x : StubArgs (permSig nm n rc).args} {vs : List RuntimeValue} (hi : HeapInv m)
    (hp : (permSig nm n rc).KernelPre m dst x vs) :
    HeapHolds m dst (8 * n) ∧ ∃ a, a < 2 ^ 64 ∧
      ((permSig nm n rc).dstArg dst ++ vs).toArray =
        (permC n stack F).vals [BitVec.ofNat 64 dst, BitVec.ofNat 64 a] ∧
      OraclePre (permC n stack F) m [BitVec.ofNat 64 dst, BitVec.ofNat 64 a]
        (fun i => if i = 1 then ofU (Vector.toList x.1) else []) := by
  obtain ⟨h1, h2, -, -⟩ := hp
  have h1 : HeapHolds m dst (8 * n) := h1 rfl
  match vs, h2 with
  | [v], h2 =>
    obtain ⟨⟨a, hv, h3, h4, h5⟩, -⟩ := h2
    have hl : (Vector.toList x.1).length = n := Vector.length_toList (xs := x.1)
    have h6 := wordsIn_ofU h3 h4
    rw [hl] at h3 h5
    have g1 := h1.lt
    have g2 := h3.lt
    have e0 := word_toNat (show dst < 2 ^ 64 by omega)
    have e1 := word_toNat (show a < 2 ^ 64 by omega)
    refine ⟨h1, a, by omega, ?_, hi, rfl, ?_, ⟨?_, ?_⟩, ?_, trivial⟩
    · subst hv
      simp [Contract.vals, permC, ArgKind.val, e0, e1, StubSig.dstArg, permSig, WTy.isArr]
    · intro r hr
      simp only [permC, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp only [Contract.place, Args.ofList, List.getD_cons_zero, List.getD_cons_succ, e0, e1]
      · exact .of_heapHolds h1
      · exact .of_heapHolds h3
    · intro r hr
      simp only [permC, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;>
        simp only [Contract.place, Args.ofList, List.getD_cons_zero, List.getD_cons_succ, e0, e1] <;> omega
    · intro i j r q hij hi hj
      match i, j with
      | 0, 1 =>
        simp only [permC, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hi hj
        subst hi hj
        have h5 : Mpn.Apart a (8 * n) dst (8 * n) := h5
        unfold Mpn.Apart at h5
        simp only [permC, Overlap.apart, Apart, Contract.place, Args.ofList, List.getD_cons_zero, List.getD_cons_succ, e0, e1]
        omega
      | 0, j + 2 => simp [permC] at hj
      | 1, j + 2 => simp [permC] at hj
      | i + 2, _ => simp [permC] at hi
    · intro i
      match i with
      | 0 => simp [permC, Access.reads]
      | 1 => simpa [permC, Access.reads, Args.ofList, e1, ofU_length] using And.intro hl h6
      | i + 2 => simp [permC]

/-- **`KernelSpec` at `[arr n] -> arr n` from the contract**: `F` is `f` on words. -/
theorem permSpec_of_meets {nm : Lean.Name} {n stack : Nat} {rc : Bool} {F : List Word → List Word} {k : String}
    {E : CallOracle} {f : StubArgs (permSig nm n rc).args → (permSig nm n rc).res.repr.α}
    (hF : ∀ x, F (ofU (Vector.toList x.1)) = ofU (Vector.toList (f x)))
    (h : OracleMeets (E (sym k)) (permC n stack F)) : (permSig nm n rc).KernelSpec k (fun _ => True) f E := by
  intro m hi dst x vs _ hp
  obtain ⟨h1, a, ha, hv, hpre⟩ := permPre (stack := stack) (F := F) hi hp
  have g1 := h1.lt
  have e0 := word_toNat (show dst < 2 ^ 64 by omega)
  rw [hv]
  refine (h _ _ _ hpre).mono fun r hr => ?_
  obtain ⟨hw, u, d, w, hu, -, hd, hpost⟩ := hr
  have hw' : Writes m r.1 dst (8 * n) := WritesIn.one (by
    simpa [Contract.out, permC, Access.writes, Contract.place, Args.ofList, e0] using hw)
  have hd0 : (d 0).length = n ∧ WordsIn r.1 dst (d 0) := by
    simpa [permC, Access.writes, Args.ofList, e0] using hd 0
  have hpost : d 0 = F (ofU (Vector.toList x.1)) := by simpa [permC] using hpost
  rw [hpost, hF] at hd0
  refine ⟨hw', u, hu, flatAt_of_wordsIn ?_ hd0.2⟩
  have hl : (Vector.toList (f x)).length = n := Vector.length_toList (xs := f x)
  rw [hl]; exact hw'.heapHolds h1

/-- **`KernelTotal`** at the same signature, if the frame of the stub covers the call and every stack pointer is
    as the convention requires. -/
theorem permTotal_of_returns {nm : Lean.Name} {n stack : Nat} {rc : Bool} {F : List Word → List Word} {k : String}
    {E : CallOracle} {sp : Nat → Nat} {fr : KFrame} {I : Isa} {code : I.Code}
    (hsp : ∀ d, I.spOk (sp d) ∧ sp d < 2 ^ 64) (h1 : stack + I.link ≤ fr.low) (h2 : I.opnds 2 ≤ fr.opnds)
    (h3 : ∀ q ∈ I.fixed code, q ∈ fr.fixed)
    (h : OracleReturns I code (permC n stack F) (fun m => sp m.depth) (E (sym k))) :
    (permSig nm n rc).KernelTotal k (fun _ => True) sp fr E := by
  intro m hi _ hr dst x vs _ hp
  obtain ⟨-, a, -, hv, hpre⟩ := permPre (stack := stack) (F := F) hi hp
  rw [hv]
  exact h _ _ _ hpre (.of_stackRoom hr (hsp _).1 (hsp _).2 h1 h2 h3)

/-- **Keccak-f** `(dst, src)` on 25 words. -/
theorem keccakSpec_of_meets {nm : Lean.Name} {stack : Nat} {rc : Bool} {F : List Word → List Word} {k : String}
    {E : CallOracle} {f : Vector UInt64 25 → Vector UInt64 25} (hF : ∀ x, F (ofU x.toList) = ofU (f x).toList)
    (h : OracleMeets (E (sym k)) (keccakC stack F)) :
    (permSig nm 25 rc).KernelSpec k (fun _ => True) (fun x => f x.1) E :=
  permSpec_of_meets (fun x => hF x.1) h

/-! ## The product -/

/-- **`KernelRuns.mul` from the contract.** -/
theorem mulRun_of_meets {f : Ext} {stack : Nat} (h : OracleMeets f (mulC stack)) : MulRun f := by
  intro m rp up vp us vs hp
  have hr0 := hp.r.1
  rw [List.length_replicate] at hr0
  have h1 := hr0.lt
  have h2 := hp.u.1.lt
  have h3 := hp.v.1.lt
  have e0 := word_toNat (show rp < 2 ^ 64 by omega)
  have e1 := word_toNat (show up < 2 ^ 64 by omega)
  have e2 := word_toNat (show vp < 2 ^ 64 by omega)
  have e3 := word_toNat (show us.length < 2 ^ 64 by omega)
  have e4 := word_toNat (show vs.length < 2 ^ 64 by omega)
  let l : List Word := [BitVec.ofNat 64 rp, BitVec.ofNat 64 up, BitVec.ofNat 64 vp, BitVec.ofNat 64 us.length,
    BitVec.ofNat 64 vs.length]
  let b : Contents := fun i => if i = 0 then List.replicate (us.length + vs.length + 1) 0 else
    if i = 1 then ofNats us else if i = 2 then ofNats vs else []
  have hx0 : Args.ofList l 0 = BitVec.ofNat 64 rp := rfl
  have hx1 : Args.ofList l 1 = BitVec.ofNat 64 up := rfl
  have hx2 : Args.ofList l 2 = BitVec.ofNat 64 vp := rfl
  have hx3 : Args.ofList l 3 = BitVec.ofNat 64 us.length := rfl
  have hx4 : Args.ofList l 4 = BitVec.ofNat 64 vs.length := rfl
  have hv : (mulC stack).vals l = mulArgs rp up vp us.length vs.length := by
    simp [Contract.vals, mulC, l, ArgKind.val, mulArgs, e0, e1, e2, e3, e4]
  have hpre : OraclePre (mulC stack) m l b := by
    refine ⟨hp.inv, rfl, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro r hr
      simp only [mulC, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp only [Contract.place, hx0, hx1, hx2, hx3, hx4, e0, e1, e2, e3, e4]
      · exact hr0
      · exact hp.u.1
      · exact hp.v.1
    · intro r hr
      simp only [mulC, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;>
        simp only [Contract.place, hx0, hx1, hx2, hx3, hx4, e0, e1, e2, e3, e4] <;> omega
    · intro i j r q hij hi hj
      match i with
      | 0 =>
        simp only [mulC, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        have ha := hp.ou
        have hb := hp.ov
        unfold Mpn.Apart at ha hb
        match j with
        | 1 =>
          simp only [mulC, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hj
          subst hj
          simp only [mulC, ite_true, Overlap.apart, Apart, Contract.place, hx0, hx1, hx3, hx4, e0, e1, e3, e4]; omega
        | 2 =>
          simp only [mulC, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hj
          subst hj
          simp only [mulC, ite_true, Overlap.apart, Apart, Contract.place, hx0, hx2, hx3, hx4, e0, e2, e3, e4]; omega
        | j + 3 => simp [mulC] at hj
      | i + 1 => simp [mulC, Overlap.any]
    · intro i
      match i with
      | 0 => simpa [mulC, Access.reads, b, hx0, hx3, hx4, e0, e3, e4, WordsIn] using hp.r
      | 1 => simpa [mulC, Access.reads, b, hx1, hx3, e1, e3, ofNats] using wordsIn_ofNats hp.u
      | 2 => simpa [mulC, Access.reads, b, hx2, hx4, e2, e4, ofNats] using wordsIn_ofNats hp.v
      | i + 3 => simp [mulC, b]
    · intro w hw
      exact List.eq_of_mem_replicate hw
  have := h m l b hpre
  rw [hv] at this
  refine this.mono fun r hr => ?_
  obtain ⟨hw, u, d, w, hu, -, hd, hpost⟩ := hr
  have hd0 : (d 0).length = us.length + vs.length + 1 ∧ WordsIn r.1 rp (d 0) := by
    simpa [mulC, Access.writes, hx0, hx3, hx4, e0, e3, e4] using hd 0
  have hw' : Writes m r.1 rp (8 * (us.length + vs.length + 1)) := WritesIn.one (by
    simpa [Contract.out, mulC, Access.writes, Contract.place, hx0, hx3, hx4, e0, e3, e4] using hw)
  have hq : value (d 0) = value (ofNats us) * value (ofNats vs) := by simpa [mulC, b] using hpost
  rw [value_eq, value_eq, value_eq, ofNats_toNat hp.u.2.1, ofNats_toNat hp.v.2.1] at hq
  have e : (d 0).map BitVec.toNat = kMul us vs := by
    refine lval_inj hd0.2.2.1 (limbs_toWords _ _) (by simp [kMul, hd0.1]) ?_
    rw [lval_kMul hp.u.2.1 hp.v.2.1, hq]
  exact ⟨u, hu, hw', e ▸ hd0.2⟩

/-! ## The chain and the block step: updates in place -/

/-- The node of a chain, `(st, t, d)`, with a count of at most `bd`. -/
def chainSig (nm nd : Lean.Name) (n k : Nat) (bd : UInt64) (rc : Bool) : StubSig :=
  { args := [.arr nm n, .count bd, .arr nd k], res := .arr nm n, mode := .inPlace 0, rc }

/-- `[arr n, arr k] -> arr n`, the first argument in place. -/
def blockSig (nm nd : Lean.Name) (n k : Nat) (rc : Bool) : StubSig :=
  { args := [.arr nm n, .arr nd k], res := .arr nm n, mode := .inPlace 0, rc }

/-- **`KernelSpec` at the signature of the chain from the contract**, on the counts up to the bound. -/
theorem chainSpec_of_meets {nm nd : Lean.Name} {n k stack : Nat} {bd : UInt64} {rc : Bool}
    {G : List Word → Nat → List Word → List Word} {s : String} {E : CallOracle}
    {f : Vector UInt64 n → UInt64 → Vector UInt64 k → Vector UInt64 n}
    (hG : ∀ x t d, t.toNat ≤ bd.toNat → iter (G (ofU d.toList)) t.toNat 0 (ofU x.toList) = ofU (f x t d).toList)
    (h : OracleMeets (E (sym s)) (chainC n k bd.toNat stack G)) :
    (chainSig nm nd n k bd rc).KernelSpec s (fun x => UInt64.toNat x.2.1 ≤ bd.toNat)
      (fun x => f x.1 x.2.1 x.2.2.1) E := by
  rintro m hi dst ⟨x, t, y, ⟨⟩⟩ vs hdom ⟨h1, h2, h0, -⟩
  have h1 : HeapHolds m dst (8 * n) := h1 rfl
  have h0 : FlatAt m dst (Vector.toList x) := h0
  match vs, h2 with
  | [v, v'], h2 =>
    obtain ⟨hv, ⟨a, hv', h3, h4, h5⟩, -⟩ := h2
    have hlx : (Vector.toList x).length = n := Vector.length_toList (xs := x)
    have hly : (Vector.toList y).length = k := Vector.length_toList (xs := y)
    have h6 := wordsIn_ofU h3 h4
    have h7 := wordsIn_ofU (by rw [hlx]; exact h1) h0
    rw [hly] at h3 h5
    have h5 : Mpn.Apart a (8 * k) dst (8 * n) := h5
    unfold Mpn.Apart at h5
    have g1 := h1.lt
    have g2 := h3.lt
    have e0 := word_toNat (show dst < 2 ^ 64 by omega)
    have e1 := word_toNat (show a < 2 ^ 64 by omega)
    let l : List Word := [BitVec.ofNat 64 dst, UInt64.toBitVec t, BitVec.ofNat 64 a]
    have hx0 : Args.ofList l 0 = BitVec.ofNat 64 dst := rfl
    have hx1 : Args.ofList l 1 = UInt64.toBitVec t := rfl
    have hx2 : Args.ofList l 2 = BitVec.ofNat 64 a := rfl
    have hpre : OraclePre (chainC n k bd.toNat stack G) m l
        (fun i => if i = 0 then ofU (Vector.toList x) else if i = 1 then ofU (Vector.toList y) else []) := by
      refine ⟨hi, rfl, ?_, ⟨?_, ?_⟩, ?_, hdom⟩
      · intro r hr
        simp only [chainC, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> simp only [Contract.place, hx0, hx2, e0, e1]
        · exact .of_heapHolds h1
        · exact .of_heapHolds h3
      · intro r hr
        simp only [chainC, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> simp only [Contract.place, hx0, hx2, e0, e1] <;> omega
      · intro i j r q hij hi hj
        match i, j with
        | 0, 1 =>
          simp only [chainC, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hi hj
          subst hi hj
          simp only [chainC, Overlap.apart, Apart, Contract.place, hx0, hx2, e0, e1]
          omega
        | 0, j + 2 => simp [chainC] at hj
        | 1, j + 2 => simp [chainC] at hj
        | i + 2, _ => simp [chainC] at hi
      · intro i
        match i with
        | 0 => simpa [chainC, Access.reads, hx0, e0, ofU_length] using And.intro hlx h7
        | 1 => simpa [chainC, Access.reads, hx2, e1, ofU_length] using And.intro hly h6
        | i + 2 => simp [chainC]
    have hvals : ((chainSig nm nd n k bd rc).dstArg dst ++ [v, v']).toArray =
        (chainC n k bd.toNat stack G).vals l := by
      subst hv hv'
      simp [Contract.vals, chainC, ArgKind.val, e0, e1, StubSig.dstArg, chainSig, WTy.isArr, l]
      rfl
    rw [hvals]
    refine (h _ _ _ hpre).mono fun r hr => ?_
    obtain ⟨hw, u, d, w, hu, -, hd, hpost⟩ := hr
    have hw' : Writes m r.1 dst (8 * n) := WritesIn.one (by
      simpa [Contract.out, chainC, Access.writes, Contract.place, hx0, e0] using hw)
    have hd0 : (d 0).length = n ∧ WordsIn r.1 dst (d 0) := by
      simpa [chainC, Access.writes, hx0, e0] using hd 0
    have hpost : d 0 = iter (G (ofU (Vector.toList y))) (UInt64.toNat t) 0 (ofU (Vector.toList x)) := hpost
    rw [hpost, hG x t y hdom] at hd0
    refine ⟨hw', u, hu, flatAt_of_wordsIn ?_ hd0.2⟩
    have hl : (Vector.toList (f x t y)).length = n := Vector.length_toList (xs := f x t y)
    rw [hl]; exact hw'.heapHolds h1

/-- **`KernelSpec` at `[arr n, arr k] -> arr n` in place from the contract**, on the words below `lim`. -/
theorem blockSpec_of_meets {nm nd : Lean.Name} {n k lim stack : Nat} {rc : Bool}
    {F : List Word → List Word → List Word} {s : String} {E : CallOracle}
    {f : Vector UInt64 n → Vector UInt64 k → Vector UInt64 n}
    (hF : ∀ x y, (∀ w ∈ x.toList, w.toNat < lim) → (∀ w ∈ y.toList, w.toNat < lim) →
      F (ofU x.toList) (ofU y.toList) = ofU (f x y).toList)
    (h : OracleMeets (E (sym s)) (blockC n k lim stack F)) :
    (blockSig nm nd n k rc).KernelSpec s
      (fun x => (∀ w ∈ Vector.toList x.1, UInt64.toNat w < lim) ∧ ∀ w ∈ Vector.toList x.2.1, UInt64.toNat w < lim)
      (fun x => f x.1 x.2.1) E := by
  rintro m hi dst ⟨x, y, ⟨⟩⟩ vs hdom ⟨h1, h2, h0, -⟩
  have h1 : HeapHolds m dst (8 * n) := h1 rfl
  have h0 : FlatAt m dst (Vector.toList x) := h0
  match vs, h2 with
  | [v], h2 =>
    obtain ⟨⟨a, hv, h3, h4, h5⟩, -⟩ := h2
    have hlx : (Vector.toList x).length = n := Vector.length_toList (xs := x)
    have hly : (Vector.toList y).length = k := Vector.length_toList (xs := y)
    have h6 := wordsIn_ofU h3 h4
    have h7 := wordsIn_ofU (by rw [hlx]; exact h1) h0
    rw [hly] at h3 h5
    have h5 : Mpn.Apart a (8 * k) dst (8 * n) := h5
    unfold Mpn.Apart at h5
    have g1 := h1.lt
    have g2 := h3.lt
    have e0 := word_toNat (show dst < 2 ^ 64 by omega)
    have e1 := word_toNat (show a < 2 ^ 64 by omega)
    let l : List Word := [BitVec.ofNat 64 dst, BitVec.ofNat 64 a]
    have hx0 : Args.ofList l 0 = BitVec.ofNat 64 dst := rfl
    have hx1 : Args.ofList l 1 = BitVec.ofNat 64 a := rfl
    have hpre : OraclePre (blockC n k lim stack F) m l
        (fun i => if i = 0 then ofU (Vector.toList x) else if i = 1 then ofU (Vector.toList y) else []) := by
      refine ⟨hi, rfl, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro r hr
        simp only [blockC, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> simp only [Contract.place, hx0, hx1, e0, e1]
        · exact .of_heapHolds h1
        · exact .of_heapHolds h3
      · intro r hr
        simp only [blockC, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> simp only [Contract.place, hx0, hx1, e0, e1] <;> omega
      · intro i j r q hij hi hj
        match i, j with
        | 0, 1 =>
          simp only [blockC, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hi hj
          subst hi hj
          simp only [blockC, Overlap.apart, Apart, Contract.place, hx0, hx1, e0, e1]
          omega
        | 0, j + 2 => simp [blockC] at hj
        | 1, j + 2 => simp [blockC] at hj
        | i + 2, _ => simp [blockC] at hi
      · intro i
        match i with
        | 0 => simpa [blockC, Access.reads, hx0, e0, ofU_length] using And.intro hlx h7
        | 1 => simpa [blockC, Access.reads, hx1, e1, ofU_length] using And.intro hly h6
        | i + 2 => simp [blockC]
      · refine ⟨fun w hw => ?_, fun w hw => ?_⟩
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw; exact hdom.1 z hz
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw; exact hdom.2 z hz
    have hvals : ((blockSig nm nd n k rc).dstArg dst ++ [v]).toArray = (blockC n k lim stack F).vals l := by
      subst hv
      simp [Contract.vals, blockC, ArgKind.val, e0, e1, StubSig.dstArg, blockSig, WTy.isArr, l]
    rw [hvals]
    refine (h _ _ _ hpre).mono fun r hr => ?_
    obtain ⟨hw, u, d, w, hu, -, hd, hpost⟩ := hr
    have hw' : Writes m r.1 dst (8 * n) := WritesIn.one (by
      simpa [Contract.out, blockC, Access.writes, Contract.place, hx0, e0] using hw)
    have hd0 : (d 0).length = n ∧ WordsIn r.1 dst (d 0) := by
      simpa [blockC, Access.writes, hx0, e0] using hd 0
    have hpost : d 0 = F (ofU (Vector.toList x)) (ofU (Vector.toList y)) := hpost.1
    rw [hpost, hF x y hdom.1 hdom.2] at hd0
    refine ⟨hw', u, hu, flatAt_of_wordsIn ?_ hd0.2⟩
    have hl : (Vector.toList (f x y)).length = n := Vector.length_toList (xs := f x y)
    rw [hl]; exact hw'.heapHolds h1

/-- **The block step of SHA-256**, `[arr 8, arr 16] -> arr 8` in place. -/
theorem sha256Spec_of_meets {nm nd : Lean.Name} {stack : Nat} {rc : Bool} {F : List Word → List Word → List Word}
    {s : String} {E : CallOracle} {f : Vector UInt64 8 → Vector UInt64 16 → Vector UInt64 8}
    (hF : ∀ x y, (∀ w ∈ x.toList, w.toNat < 2 ^ 32) → (∀ w ∈ y.toList, w.toNat < 2 ^ 32) →
      F (ofU x.toList) (ofU y.toList) = ofU (f x y).toList)
    (h : OracleMeets (E (sym s)) (sha256C stack F)) :
    (blockSig nm nd 8 16 rc).KernelSpec s
      (fun x => (∀ w ∈ Vector.toList x.1, UInt64.toNat w < 2 ^ 32) ∧
        ∀ w ∈ Vector.toList x.2.1, UInt64.toNat w < 2 ^ 32) (fun x => f x.1 x.2.1) E :=
  blockSpec_of_meets hF h

end PureVeir.Link
