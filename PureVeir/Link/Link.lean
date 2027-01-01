module

public import PureVeir.Link.Exists
public import PureVeir.Proof.Mpn.LinkOracle

/-!
# The link theorem

`link_holds : LinkStatement`: for every instruction set, contract and linked code, `Meets` and `Linked` give
`OracleMeets`, `OracleReturns` and `Agrees`. The proof is adapted to
this form of the statement.

Two calls in a row:

* `oraclePre_next`, `oraclePre_again`: after a call that met the contract, a second list of arguments (or the
  same one) has the precondition, in the words that are then in memory. A domain that restricts the words is
  shown by the caller of the lemma, for the words that the second call reads.
* `two_calls_args`, `two_calls`: both calls return. The domain of the second call is shown from the
  postcondition of the first. `WordsIn.inj` and `WordsIn.writes` identify the words that the second call reads.
* `hsp_of_frame`: both calls have one stack pointer if it depends on the objects and the depth only.
-/

@[expose] public section

namespace PureVeir.Link

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.Mpn (Ext WordsAt storeLimbs argPtr argWord Limbs)
open PureVeir.Proof.Mpn.X86 (Represents memOf)

theorem read64_eq (m : Mem) (a : Word) : read64 m a = PureVeir.Proof.Mpn.X86.read64 m a := rfl

/-- Words that VeIR has at an address are on the machine too. -/
theorem holds_of_words {m : MemoryState} {am : Mem} (h : Represents m am) {a : Nat} {ws : List Word}
    (hw : WordsIn m a ws) : am.Holds a ws := by
  intro k hk
  have hlt := hw.1.lt
  simp only [List.length_map] at hlt
  have := h.word hw (i := k) (by simpa using hk)
  rw [PureVeir.Proof.Mpn.X86.wordsOf, PureVeir.Proof.Mpn.X86.ix_ofNat _ _ (by omega)] at this
  rw [read64_eq, this]; simp

/-- After `storeBack`, a byte in one of the regions is the byte of the machine; the other bytes are as before. -/
theorem storeBack_inv {am : Mem} {x : Args} : ∀ {rs : List Region} {m m' : MemoryState}, HeapInv m →
    (∀ r ∈ rs, LiveHolds m (Contract.place x r).1 (Contract.place x r).2) → storeBack am x rs m = .ok m' →
    WritesIn m m' (rs.map (Contract.place x)) ∧
    ∀ a, (∃ q ∈ rs.map (Contract.place x), InPlace a q) →
      m'.byte (UInt64.ofNat a) = ⟨UInt8.ofBitVec (am (BitVec.ofNat 64 a)), 0⟩
  | [], m, m', _, _, h => by
    cases h; exact ⟨⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩, fun a ⟨q, hq, _⟩ => by simp at hq⟩
  | r :: rs, m, m', hi, hl, h => by
    obtain ⟨m1, h1, h2⟩ := Interp.bind_eq_ok h
    have h0 : LiveHolds m (x r.arg).toNat (8 * (readBack am (x r.arg).toNat (r.len x)).length) := by
      rw [readBack_length]; exact hl r List.mem_cons_self
    obtain ⟨mm, g1, g2, g3⟩ := Mpn.storeRet_ok (argWord 0) hi (readBack_limbs _ _ _) h0
    obtain ⟨m2, k1, k2⟩ := Interp.bind_eq_ok g1
    rw [h1] at k1; cases k1; cases k2
    obtain ⟨w, b⟩ := storeBack_inv (rs := rs) (g2.heapInv hi) (fun q hq =>
      (hl q (List.mem_cons_of_mem _ hq)).congr g2.objects) h2
    rw [readBack_length] at g2 h0
    refine ⟨⟨w.objects.trans g2.objects, w.globals.trans g2.globals, w.heapLimit.trans g2.heapLimit,
      w.depth.trans g2.depth, fun a ha hq => ?_⟩, fun a ha => ?_⟩
    · rw [w.bytes a ha fun q hq' => hq q (List.mem_cons_of_mem _ hq')]
      refine g2.bytes a ha ?_
      have := hq _ List.mem_cons_self
      simp only [InPlace, Contract.place] at this; omega
    · by_cases hin : ∃ q ∈ rs.map (Contract.place x), InPlace a q
      · exact b a hin
      · obtain ⟨q, hq, hp⟩ := ha
        have hq : q = Contract.place x r := by
          rcases List.mem_cons.mp hq with e | e
          · exact e
          · exact absurd ⟨q, e, hp⟩ hin
        subst hq
        simp only [InPlace, Contract.place] at hp
        have hlt := h0.lt
        rw [w.bytes a (by omega) fun q hq hp => hin ⟨q, hq, hp⟩]
        have e : a = (x r.arg).toNat + 8 * ((a - (x r.arg).toNat) / 8) + (a - (x r.arg).toNat) % 8 := by omega
        have hb := g3.2.2 ((a - (x r.arg).toNat) / 8) (by rw [readBack_length]; omega)
          ((a - (x r.arg).toNat) % 8) (by omega)
        rw [← e] at hb
        rw [hb]
        simp only [readBack, List.getElem_map, List.getElem_range]
        have := Mpn.X86.byte_of_read64 am ((x r.arg).toNat + 8 * ((a - (x r.arg).toNat) / 8))
          ((a - (x r.arg).toNat) % 8) (by omega)
        rw [← e] at this
        rw [← this]
        rfl

/-- **The link theorem.** -/
theorem link_holds : LinkStatement := by
  intro I k c sp f L hM
  have pre : ∀ m l b, OraclePre c m l b → CallRoom I k c (sp m) m → I.Pre k c (L.start m l) l b := by
    intro m l b hp hr
    obtain ⟨s1, s2, s3, s4⟩ := L.start_ok m l hp.len hr
    refine ⟨s1, hp.len, s2, s3 ▸ hr.fits, hp.pairs, fun r hr' => ?_, fun r hr' hne q hq => ?_,
      fun i => ?_, hp.dom⟩
    · rw [s3]
      obtain ⟨o, ho, hl, o1, o2, -⟩ := hp.live r hr'
      have := hr.clear o ho hl
      unfold Apart at *; omega
    · obtain ⟨o, ho, hl, o1, o2, -⟩ := hp.live r hr'
      have := hr.code o ho hl (by omega) q hq
      unfold Apart at *; omega
    · have := hp.before i
      cases hc : c.regions[i]? with
      | none => simpa [hc] using this
      | some r =>
        simp only [hc] at this ⊢
        split
        · rename_i ha; rw [ite_eq_left ha] at this; exact ⟨this.1, holds_of_words s4 this.2⟩
        · rename_i ha; rw [ite_eq_right ha] at this; exact this
  have after : ∀ m l b r, OraclePre c m l b → f (c.vals l) m = .ok r →
      WritesIn m r.1 (c.out (.ofList l)) ∧ ∃ s', I.run k (L.start m l) s' ∧ I.Post c (L.start m l) l b s' ∧
        r.2 = #[argWord (I.res s').toNat] ∧ Represents r.1 (I.mem s') ∧
        ∀ a, (∃ q ∈ c.out (.ofList l), InPlace a q) →
          r.1.byte (UInt64.ofNat a) = ⟨UInt8.ofBitVec (I.mem s' (BitVec.ofNat 64 a)), 0⟩ := by
    intro m l b r hp hf
    obtain ⟨hr, s', h1, h2, h3⟩ := L.call m l r hp.len hf
    obtain ⟨-, -, s3, s4⟩ := L.start_ok m l hp.len hr
    have post := (hM _ l b (pre m l b hp hr)).2 s' h1
    obtain ⟨w, hb⟩ := storeBack_inv hp.inv (fun q hq => hp.live q (List.mem_filter.mp hq).1) h2
    refine ⟨w, s', h1, post, h3, fun a ha hq => ?_, hb⟩
    by_cases hin : ∃ q ∈ c.out (.ofList l), InPlace a q
    · rw [hb a hin]
    · have ha' : LiveHolds m a 1 := ha.congr w.objects.symm
      have halt := ha'.lt
      have hx : (BitVec.ofNat 64 a).toNat = a := Mpn.word_toNat (by omega)
      have e := w.bytes a (by omega) fun q hq hp => hin ⟨q, hq, hp⟩
      rw [e] at hq ⊢
      rw [← s4 a ha' hq]
      refine post.frame _ (fun q hq hp => hin ⟨q, hq, hx ▸ hp⟩) ?_
      rw [hx, s3]
      obtain ⟨o, ho, hl, o1, o2, -⟩ := ha'
      have := hr.clear o ho hl
      unfold Apart at this; unfold InPlace; omega
  refine ⟨fun m l b hp => ?_, fun m l b hp hr => ?_, fun m l b r hp hf => ?_⟩
  · cases hf : f (c.vals l) m with
    | ub e => exact absurd hf (L.noUB _ _ e)
    | fail e => exact .inl ⟨e, rfl⟩
    | ok r =>
      obtain ⟨w, s', -, post, h3, -, hb⟩ := after m l b r hp hf
      obtain ⟨d, hd, hpost⟩ := post.words
      refine .inr ⟨r, rfl, w, _, d, c.res.of (I.res s'), h3, ?_, fun i => ?_, hpost⟩
      · cases c.res <;> simp [Res.Is, Res.of]
      · have hdi := hd i
        cases hc : c.regions[i]? with
        | none => simpa [hc] using hdi
        | some q =>
          simp only [hc] at hdi ⊢
          split
          · rename_i ha
            rw [ite_eq_left ha] at hdi
            obtain ⟨hl, hh⟩ := hdi
            have hq : q ∈ c.regions := List.mem_of_getElem? hc
            have hlive := (hp.live q hq).congr w.objects
            have hlt := hlive.lt
            simp only [Contract.place] at hlive hlt
            refine ⟨hl, by simpa [hl] using hlive, ?_, fun j hj t ht => ?_⟩
            · intro y hy; obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy; exact z.isLt
            · simp only [List.length_map, hl] at hj
              rw [hb _ ⟨Contract.place (.ofList l) q, List.mem_map_of_mem (List.mem_filter.mpr ⟨hq, ha⟩), by
                simp only [InPlace, Contract.place]; omega⟩]
              rw [List.getElem_map, ← hh j (hl ▸ hj), read64_eq,
                ← Mpn.X86.byte_of_read64 (I.mem s') ((Args.ofList l q.arg).toNat + 8 * j) t ht]
              rfl
          · rename_i ha; rw [ite_eq_right ha] at hdi; exact hdi
  · refine L.returns m l hp.len hp.inv hr (fun q hq => ?_) (hM _ l b (pre m l b hp hr)).1
    obtain ⟨r, h1, rfl⟩ := List.mem_map.mp hq
    exact hp.live r (List.mem_filter.mp h1).1
  · obtain ⟨-, s', h1, -, -, h4, -⟩ := after m l b r hp hf
    exact ⟨s', h1, h4⟩

/-! ## The words at an address -/

/-- The words at an address are determined by the memory and their number. -/
theorem WordsIn.inj {m : MemoryState} {a : Nat} {ws ws' : List Word} (h : WordsIn m a ws)
    (h' : WordsIn m a ws') (hl : ws.length = ws'.length) : ws = ws' := by
  refine List.ext_getElem hl fun i h1 h2 => ?_
  have e := (holds_of_words (PureVeir.Proof.Mpn.X86.represents_memOf m) h) i h1
  have e' := (holds_of_words (PureVeir.Proof.Mpn.X86.represents_memOf m) h') i h2
  exact e.symm.trans e'

/-- Words apart from the written ranges stay. -/
theorem WordsIn.writes {m m' : MemoryState} {out : List (Nat × Nat)} {a : Nat} {ws : List Word}
    (h : WordsIn m a ws) (hw : WritesIn m m' out) (hd : ∀ q ∈ out, Apart a (8 * ws.length) q.1 q.2) :
    WordsIn m' a ws := by
  obtain ⟨hlive, hlim, hb⟩ := h
  have hlt := hlive.lt
  simp only [List.length_map] at hlive hlt
  refine ⟨by simpa using hlive.congr hw.objects, hlim, fun j hj t ht => ?_⟩
  simp only [List.length_map] at hj
  rw [hw.bytes _ (by omega) fun q hq hi => ?_]
  · exact hb j (by simpa using hj) t ht
  · have := hd q hq
    unfold Apart at this; unfold InPlace at hi; omega

/-! ## Two calls in a row -/

/-- **After a call that met the contract, a second list of arguments has the precondition**, with the words that
    are then in memory. `l₀`: the arguments of the first call. `hp`: the precondition of the second list `l` in
    the memory before that call. `hdom`: the words that are then in memory are in the domain. The regions of the
    two lists may overlap in any way. -/
theorem oraclePre_next {c : Contract} {m m' : MemoryState} {l₀ l : List Word} {b d : Contents}
    (hp : OraclePre c m l b) (hw : WritesIn m m' (c.out (.ofList l₀)))
    (hd : c.After (WordsIn m') (.ofList l₀) d)
    (hdom : ∀ b', c.Before (WordsIn m') (.ofList l) b' → c.dom (.ofList l) b') :
    ∃ b', OraclePre c m' l b' := by
  have init : ∀ (i : Nat) (r : Region), c.regions[i]? = some r → r.access.reads = true →
      ∀ a, (Args.ofList l r.arg).toNat ≤ a → a < (Args.ofList l r.arg).toNat + 8 * r.len (.ofList l) →
      (m'.byte (UInt64.ofNat a)).poison = 0 := by
    intro i r hr ha a h1 h2
    by_cases hin : ∃ q ∈ c.out (.ofList l₀), InPlace a q
    · obtain ⟨q, hq, hi⟩ := hin
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hq
      obtain ⟨g1, g2⟩ := List.mem_filter.mp hg
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp g1
      have := hd j
      simp only [hj] at this
      rw [ite_eq_left g2] at this
      obtain ⟨e, -, -, hb⟩ := this
      simp only [InPlace, Contract.place] at hi
      have := hb ((a - (Args.ofList l₀ g.arg).toNat) / 8) (by rw [List.length_map, e]; omega)
        ((a - (Args.ofList l₀ g.arg).toNat) % 8) (by omega)
      rw [show (Args.ofList l₀ g.arg).toNat + 8 * ((a - (Args.ofList l₀ g.arg).toNat) / 8) +
        (a - (Args.ofList l₀ g.arg).toNat) % 8 = a by omega] at this
      rw [this]
    · have := hp.before i
      simp only [hr] at this
      rw [ite_eq_left ha] at this
      obtain ⟨e, hlive, -, hb⟩ := this
      have hlt := hlive.lt
      rw [List.length_map, e] at hlt
      rw [hw.bytes a (by omega) fun q hq hi => hin ⟨q, hq, hi⟩]
      have := hb ((a - (Args.ofList l r.arg).toNat) / 8) (by rw [List.length_map, e]; omega)
        ((a - (Args.ofList l r.arg).toNat) % 8) (by omega)
      rw [show (Args.ofList l r.arg).toNat + 8 * ((a - (Args.ofList l r.arg).toNat) / 8) +
        (a - (Args.ofList l r.arg).toNat) % 8 = a by omega] at this
      rw [this]
  let w (r : Region) : List Word :=
    if r.access.reads then (List.range (r.len (.ofList l))).map fun k =>
      read64 (memOf m') (BitVec.ofNat 64 ((Args.ofList l r.arg).toNat + 8 * k)) else []
  have before : c.Before (WordsIn m') (.ofList l) (fun i => (c.regions[i]?.map w).getD []) := by
    intro i
    cases hr : c.regions[i]? with
    | none => simp [hr]
    | some r =>
      simp only [hr, Option.map_some, Option.getD_some, w]
      split
      · rename_i ha
        have hlive := (hp.live r (List.mem_of_getElem? hr)).congr hw.objects
        have hlt := hlive.lt
        simp only [Contract.place] at hlive hlt
        refine ⟨by simp, by simpa using hlive, ?_, fun j hj t ht => ?_⟩
        · intro y hy; obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy; exact z.isLt
        · simp only [List.length_map, List.length_range] at hj
          have hz := init i r hr ha ((Args.ofList l r.arg).toNat + 8 * j + t) (by omega) (by omega)
          have hv := PureVeir.Proof.Mpn.X86.byte_of_read64 (memOf m') ((Args.ofList l r.arg).toNat + 8 * j) t ht
          simp only [List.getElem_map, List.getElem_range]
          change BitVec.ofNat 8 ((read64 (memOf m') _).toNat / _) = _ at hv
          have e : ∀ q : MemoryByte, q.poison = 0 → ∀ n : Nat, BitVec.ofNat 8 n = q.value.toBitVec →
              q = ⟨UInt8.ofNat n, 0⟩ := by
            rintro ⟨v, p⟩ rfl n h
            have : v = UInt8.ofNat n := UInt8.toBitVec_inj.mp h.symm
            rw [this]
          exact e _ hz _ hv
      · rfl
  refine ⟨_, ?_, hp.len, fun r hr => (hp.live r hr).congr hw.objects, hp.pairs, before, hdom _ before⟩
  have := hp.inv
  unfold HeapInv GlobalsInRange at *; rw [hw.objects, hw.globals]; exact this

/-- **After a call that met the contract, the same arguments have the precondition again**: `oraclePre_next`
    with one list. -/
theorem oraclePre_again {c : Contract} {m m' : MemoryState} {l : List Word} {b d : Contents}
    (hp : OraclePre c m l b) (hw : WritesIn m m' (c.out (.ofList l)))
    (hd : c.After (WordsIn m') (.ofList l) d)
    (hdom : ∀ b', c.Before (WordsIn m') (.ofList l) b' → c.dom (.ofList l) b') :
    ∃ b', OraclePre c m' l b' :=
  oraclePre_next hp hw hd hdom

/-- Room for a call depends on the objects only. -/
theorem CallRoom.congr {I : Isa} {k : I.Code} {c : Contract} {sp : Nat} {m m' : MemoryState}
    (h : CallRoom I k c sp m) (e : m'.objects = m.objects) : CallRoom I k c sp m' :=
  ⟨h.fits, e ▸ h.clear, e ▸ h.code⟩

/-- A linked call does not move a stack pointer that depends on the objects and the depth only: `hsp` of
    `two_calls` for such an `sp`, for example `sp' m.depth`. -/
theorem hsp_of_frame {I : Isa} {k : I.Code} {c : Contract} {sp : MemoryState → Nat} {f : Ext}
    (L : Linked I k c sp f) (h : ∀ m m' : MemoryState, m'.objects = m.objects → m'.depth = m.depth → sp m' = sp m)
    {m : MemoryState} {l : List Word} (hl : l.length = c.args.length) :
    ∀ r, f (c.vals l) m = .ok r → sp r.1 = sp m := fun r hr => by
  obtain ⟨-, s', -, h1, -⟩ := L.call m l r hl hr
  exact h _ _ (storeBack_keeps h1).1 (storeBack_keeps h1).2

/-- **Two calls in a row with two lists of arguments return**, for example two blocks of a message at two
    addresses.

    * `hq`: the precondition of the second list in the memory before the first call.
    * `hsp`: the second call has the stack pointer of the first: both are from the same frame.
    * `hdom`: the words that the second call reads are in the domain, shown from what the first call gives: the
      words after it (`d`), its postcondition and the frame. -/
theorem two_calls_args {I : Isa} {k : I.Code} {c : Contract} {sp : MemoryState → Nat} {f : Ext}
    (L : Linked I k c sp f) (hM : Meets I k c) {m : MemoryState} {l l₂ : List Word} {b b₂ : Contents}
    (hp : OraclePre c m l b) (hq : OraclePre c m l₂ b₂) (hr : CallRoom I k c (sp m) m)
    (hsp : ∀ r, f (c.vals l) m = .ok r → sp r.1 = sp m)
    (hdom : ∀ m' d w b', WritesIn m m' (c.out (.ofList l)) → c.After (WordsIn m') (.ofList l) d →
      c.post (.ofList l) b d w → c.Before (WordsIn m') (.ofList l₂) b' → c.dom (.ofList l₂) b') :
    ∃ r₁ r₂ b', f (c.vals l) m = .ok r₁ ∧ OraclePre c r₁.1 l₂ b' ∧ f (c.vals l₂) r₁.1 = .ok r₂ := by
  obtain ⟨meets, returns, -⟩ := link_holds I k c sp f L hM
  obtain ⟨r₁, h1⟩ := returns m l b hp hr
  rcases meets m l b hp with ⟨e, he⟩ | ⟨r, hr', hw, u, d, w, -, -, hd, hpost⟩
  · rw [h1] at he; cases he
  · rw [h1] at hr'; cases hr'
    obtain ⟨b', hp'⟩ := oraclePre_next hq hw hd fun b' hb => hdom _ d w b' hw hd hpost hb
    obtain ⟨r₂, h2⟩ := returns _ l₂ b' hp' (hsp _ h1 ▸ hr.congr hw.objects)
    exact ⟨r₁, r₂, b', h1, hp', h2⟩

/-- **Two calls in a row return**: `two_calls_args` with one list of arguments.

    * `hsp`: the second call has the stack pointer of the first: both are from the same frame.
    * `hdom`: the words that the second call reads are in the domain, shown from what the first call gives: the
      words after it (`d`), its postcondition and the frame. -/
theorem two_calls {I : Isa} {k : I.Code} {c : Contract} {sp : MemoryState → Nat} {f : Ext}
    (L : Linked I k c sp f) (hM : Meets I k c) {m : MemoryState} {l : List Word} {b : Contents}
    (hp : OraclePre c m l b) (hr : CallRoom I k c (sp m) m)
    (hsp : ∀ r, f (c.vals l) m = .ok r → sp r.1 = sp m)
    (hdom : ∀ m' d w b', WritesIn m m' (c.out (.ofList l)) → c.After (WordsIn m') (.ofList l) d →
      c.post (.ofList l) b d w → c.Before (WordsIn m') (.ofList l) b' → c.dom (.ofList l) b') :
    ∃ r₁ r₂ b', f (c.vals l) m = .ok r₁ ∧ OraclePre c r₁.1 l b' ∧ f (c.vals l) r₁.1 = .ok r₂ :=
  two_calls_args L hM hp hp hr hsp hdom

end PureVeir.Link
