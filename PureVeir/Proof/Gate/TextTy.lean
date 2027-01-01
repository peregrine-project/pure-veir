module

public import PureVeir.Proof.Gate.TextFn
public import PureVeir.Proof.RcLink.KnotLink

/-!
# The checks of the finished text, from one typing predicate

`TyF S f`: equal names of `f` have equal types, a call has the types of the signature `S`, a jump the types of the block.
`InlF f`: the conditions of the inline path of `pg_dec` on the names of `f`. `TyF.tyB`: `fnTyB` accepts a function with
`TyF`. `InlF.ok`: `inlOK` accepts. `TyF.inl`: the inline path keeps `TyF`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcLink (opDef gam Sigs fnTyB blockTyB opTyB opCallB argsTyB jumpTyB termTyB)

variable {S : String → Option (List MTy × MTy)}

/-! ## The predicate -/

/-- Equal names have equal types. -/
def Cons (A : Av) : Prop := ∀ s t t', (s, t) ∈ A → (s, t') ∈ A → t = t'

/-- The call has the types of the signature. -/
def OpT (S : String → Option (List MTy × MTy)) (A : Av) : MOp → Prop
  | .call _ t f args => ∃ ps, S f = some (ps, t) ∧ ArgsG A args ps
  | .callInd .. => False
  | _ => True

/-- The jump has the types of every block with its label. -/
def JmpT (bs : List MBlock) (A : Av) (l : String) (args : List MArg) : Prop :=
  ∀ b ∈ bs, b.label = l → ArgsG A args (b.args.map (·.2))

/-- A terminator whose jumps satisfy `J` and whose result has the type `rt`. -/
def TermT (J : String → List MArg → Prop) (A : Av) (rt : MTy) : MTerm → Prop
  | .ret (v, _) => (v, rt) ∈ A
  | .br l args => J l args
  | .condBr _ t ta e ea => J t ta ∧ J e ea
  | .switch _ _ d cs => J d [] ∧ ∀ c ∈ cs, J c.2 []
  | .unreachable => True

/-- **A typed function.** -/
structure TyF (S : String → Option (List MTy × MTy)) (f : MFunc) : Prop where
  cons : Cons (gam f)
  ops : ∀ b ∈ f.blocks, ∀ o ∈ b.ops.toList, OpT S (gam f) o
  term : ∀ b ∈ f.blocks, TermT (JmpT f.blocks (gam f)) (gam f) f.ret b.term
  entry : ∃ b bs, f.blocks = b :: bs ∧ b.args.map (·.2) = f.params

theorem gam_eq (f : MFunc) : gam f = f.blocks.flatMap bDef := rfl

theorem OpG.opT {A : Av} {o : MOp} (h : OpG S A o) : OpT S A o := by
  obtain ⟨-, -, h⟩ := h
  cases o <;> exact h

theorem OpT.mono {A A' : Av} (h : A ⊆ A') {o : MOp} (ho : OpT S A o) : OpT S A' o := by
  cases o <;> first | exact ho | (obtain ⟨ps, h4, h5⟩ := ho; exact ⟨ps, h4, h5.mono h⟩)

theorem TermT.imp {J J' : String → List MArg → Prop} {A A' : Av} {rt : MTy} (hA : A ⊆ A') {t : MTerm}
    (h : TermT J A rt t) (hJ : ∀ l ∈ termTargets t, ∀ args, J l args → J' l args) : TermT J' A' rt t := by
  cases t with
  | ret v => exact hA h
  | br l args => exact hJ l (by simp [termTargets]) _ h
  | condBr c t ta e ea => exact ⟨hJ t (by simp [termTargets]) _ h.1, hJ e (by simp [termTargets]) _ h.2⟩
  | switch v ty d cs =>
    exact ⟨hJ d (by simp [termTargets]) _ h.1, fun c hc =>
      hJ c.2 (by simp only [termTargets, List.mem_cons, List.mem_map]; exact .inr ⟨c, hc, rfl⟩) _ (h.2 c hc)⟩
  | unreachable => trivial

theorem TermG.termT {J : String → List MArg → Prop} {A : Av} {rt : MTy} {t : MTerm} (h : TermG J A rt t) :
    TermT J A rt t := by
  cases t with
  | condBr c t ta e ea => exact h.2
  | switch v ty d cs => exact h.2
  | _ => exact h

/-! ## The typing check -/

theorem lookup_cons {A : Av} (h : Cons A) {s : String} {t : MTy} (hm : (s, t) ∈ A) : A.lookup s = some t := by
  cases h1 : A.lookup s with
  | none =>
    rw [List.lookup_eq_none_iff] at h1
    exact absurd (h1 _ hm) (by simp)
  | some t' =>
    obtain ⟨l1, l2, h2, -⟩ := List.lookup_eq_some_iff.1 h1
    rw [h s t t' hm (by rw [h2]; simp)]

theorem argsTyB_of {A : Av} (h : Cons A) {args : List MArg} {ts : List MTy} (ha : ArgsG A args ts) :
    RcLink.argsTyB (fun s => A.lookup s) args ts = true := by
  unfold RcLink.argsTyB
  rw [decide_eq_true_eq]
  induction ha with
  | nil => rfl
  | cons h1 _ ih => rw [List.map_cons, List.map_cons, ih]; exact congrArg (· :: _) (lookup_cons h h1)

theorem args_self {A : Av} : ∀ {as : List MArg}, as ⊆ A → ArgsG A as (as.map (·.2))
  | [], _ => .nil
  | _ :: _, h => .cons (h List.mem_cons_self) (args_self fun _ h1 => h (List.mem_cons_of_mem _ h1))

theorem mem_gam {f : MFunc} {b : MBlock} (hb : b ∈ f.blocks) {p : String × MTy} (hp : p ∈ bDef b) : p ∈ gam f :=
  List.mem_flatMap.2 ⟨b, hb, hp⟩

theorem jumpTyB_of {A : Av} (h : Cons A) {bs : List MBlock} {l : String} {args : List MArg} (hj : JmpT bs A l args) :
    jumpTyB (fun s => A.lookup s) bs l args = true := by
  unfold jumpTyB
  split
  · rename_i b hb
    obtain ⟨h1, h2⟩ := blockOf_mem hb
    exact argsTyB_of h (hj b h1 h2)
  · rfl

/-- **The typing check accepts a typed function.** -/
theorem TyF.tyB {f : MFunc} (h : TyF S f) {sg : Sigs} (hS : ∀ s v, S s = some v → sg.ty (sym s) = some v) :
    fnTyB sg f = true := by
  unfold fnTyB
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun b hb => ?_, ?_⟩
  · unfold blockTyB
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨argsTyB_of h.cons (args_self fun p hp => mem_gam hb (List.mem_append_left _ hp)), fun o ho => ?_⟩, ?_⟩
    · unfold opTyB
      rw [Bool.and_eq_true]
      constructor
      · split
        · rename_i r t he
          rw [decide_eq_true_eq]
          exact lookup_cons h.cons (mem_gam hb (List.mem_append_right _ (List.mem_filterMap.2 ⟨o, ho, he⟩)))
        · rfl
      · have h1 := h.ops b hb o ho
        cases o <;> first | rfl | exact h1.elim | skip
        obtain ⟨ps, h2, h3⟩ := h1
        simp only [opCallB, hS _ _ h2, argsTyB_of h.cons h3, decide_true, Bool.and_self]
    · have h1 := h.term b hb
      cases ht : b.term with
      | ret v => rw [ht] at h1; simpa [termTyB] using lookup_cons h.cons h1
      | br l args => rw [ht] at h1; exact jumpTyB_of h.cons h1
      | condBr c t ta e ea =>
        rw [ht] at h1; simp only [termTyB, jumpTyB_of h.cons h1.1, jumpTyB_of h.cons h1.2, Bool.and_self]
      | switch v ty d cs =>
        rw [ht] at h1
        simp only [termTyB, jumpTyB_of h.cons h1.1, Bool.true_and, List.all_eq_true]
        exact fun c hc => jumpTyB_of h.cons (h1.2 c hc)
      | unreachable => rfl
  · obtain ⟨b, bs, h1, h2⟩ := h.entry
    rw [h1]; simpa using h2

/-! ## The names of the inline path -/

/-- The index of a name of the inline path. -/
def idxC (s : String) : List Char := (s.toList.drop 3).takeWhile (· != '_')

/-- The part of a name of the inline path after the index. -/
def sfxC (s : String) : List Char := ((s.toList.drop 3).dropWhile (· != '_')).drop 1

theorem decPre_toList (k : Nat) (t : String) : ((decPre k ++ t).toList.drop 3) = Nat.toDigits 10 k ++ '_' :: t.toList := by
  have : decPre k ++ t = "rcd" ++ toString k ++ ("_" ++ t) := by
    unfold decPre; rw [String.append_assoc]; rfl
  rw [this, String.toList_append, toList_name, String.toList_append]
  rfl

theorem digits_ne (k : Nat) : ∀ c ∈ Nat.toDigits 10 k, (c != '_') = true := by
  intro c hc
  have h1 := Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) hc
  rw [bne_iff_ne]
  rintro rfl
  exact absurd h1 (by decide)

theorem idxC_pre (k : Nat) (t : String) : idxC (decPre k ++ t) = Nat.toDigits 10 k := by
  unfold idxC
  rw [decPre_toList, List.takeWhile_append_of_pos (digits_ne k)]
  simp

theorem sfxC_pre (k : Nat) (t : String) : sfxC (decPre k ++ t) = t.toList := by
  unfold sfxC
  rw [decPre_toList, List.dropWhile_append_of_pos (digits_ne k)]
  simp

theorem decPre_inj {k j : Nat} {t u : String} (h : decPre k ++ t = decPre j ++ u) : k = j := by
  have h1 := congrArg (fun s => Nat.ofDigitChars 10 (idxC s) 0) h
  simpa [idxC_pre] using h1

/-- The types of the names of the inline path. -/
def pathTy : List (String × MTy) :=
  [("i", .i 64), ("c1", .i 64), ("lo", .i 64), ("s", .i 1), ("rc", .i 32), ("o32", .i 32), ("gt", .i 1), ("rc1", .i 32),
    ("one", .i 1)]

/-- The types of `f` and of the names of the inline path. -/
def inlG (A : Av) (s : String) : Option MTy := if freshB s then pathTy.lookup (String.ofList (sfxC s)) else A.lookup s

theorem inlG_pre (A : Av) (k : Nat) (t : String) : inlG A (decPre k ++ t) = pathTy.lookup t := by
  unfold inlG
  rw [ite_eq_left (freshB_of (freshS_pre k t)), sfxC_pre, String.ofList_toList]

/-! ## The blocks of a split -/

section
variable {A : Av} {rt : MTy} {J : String → List MArg → Prop} {G : String → Option MTy}

/-- A block whose names have the types `G`. -/
structure BT (S : String → Option (List MTy × MTy)) (G : String → Option MTy) (J : String → List MArg → Prop) (A : Av)
    (rt : MTy) (q : MBlock) : Prop where
  defs : ∀ p ∈ bDef q, G p.1 = some p.2
  ops : ∀ o ∈ q.ops.toList, OpT S A o
  term : TermT J A rt q.term

theorem splitDec_BT (hG : ∀ k t, G (decPre k ++ t) = pathTy.lookup t) (hJ : ∀ k t, J (decPre k ++ t) []) {term : MTerm}
    (ht : TermT J A rt term) : ∀ (ops : List MOp) (k : Nat) (lbl : String) (args : List MArg) (acc : List MOp),
    (∀ p ∈ args ++ (acc ++ ops).filterMap opDef, G p.1 = some p.2) → (∀ o ∈ acc ++ ops, OpT S A o) →
    ∀ q ∈ (splitDec term k lbl args acc ops).2, BT S G J A rt q
  | [], k, lbl, args, acc, h1, h2, q, hq => by
    rw [splitDec_nil] at hq
    rw [List.mem_singleton] at hq; subst hq
    refine ⟨fun p hp => h1 p ?_, fun o ho => h2 o (by simpa [mkBlock] using ho), ht⟩
    simpa [bDef, mkBlock] using hp
  | o :: rest, k, lbl, args, acc, h1, h2, q, hq => by
    cases ho : isDecCall o with
    | false =>
      rw [splitDec_cons_other term k lbl args acc ho] at hq
      refine splitDec_BT hG hJ ht rest k lbl args (o :: acc) (fun p hp => h1 p ?_) (fun x hx => h2 x ?_) q hq
      · simp only [List.mem_append, List.mem_filterMap, List.mem_cons] at hp ⊢; grind
      · simp only [List.mem_append, List.mem_cons] at hx ⊢; grind
    | true =>
      obtain ⟨r, p, rfl⟩ := isDecCall_eq ho
      rw [splitDec_cons_dec] at hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | hq
      · refine ⟨fun x hx => ?_, fun o ho => ?_, ⟨hJ _ _, hJ _ _⟩⟩
        · simp only [bDef, mkBlock, List.filterMap_append, List.mem_append, List.mem_filterMap, List.mem_reverse, decTest,
            List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with hx | ⟨o, ho, hx⟩ | ⟨o, ho, hx⟩
          · exact h1 x (List.mem_append_left _ hx)
          · exact h1 x (List.mem_append_right _ (List.mem_filterMap.2 ⟨o, List.mem_append_left _ ho, hx⟩))
          · rcases ho with rfl | rfl | rfl | rfl <;> (cases hx; rw [hG]; rfl)
        · simp only [mkBlock, List.mem_append, List.mem_reverse, decTest, List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with ho | rfl | rfl | rfl | rfl
          · exact h2 o (List.mem_append_left _ ho)
          all_goals trivial
      · refine ⟨fun x hx => ?_, fun o ho => ?_, ⟨hJ _ _, hJ _ _⟩⟩
        · simp only [bDef, decObjB, mkBlock, List.nil_append, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at hx
          obtain ⟨o, rfl | rfl | rfl, hx⟩ := hx <;> (cases hx; rw [hG]; rfl)
        · simp only [decObjB, mkBlock, List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl | rfl <;> trivial
      · refine ⟨fun x hx => ?_, fun o ho => ?_, hJ _ _⟩
        · simp only [bDef, decDecrB, mkBlock, List.nil_append, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at hx
          obtain ⟨o, rfl | rfl, hx⟩ := hx <;> cases hx; rw [hG]; rfl
        · simp only [decDecrB, mkBlock, List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl <;> trivial
      · refine ⟨fun x hx => ?_, fun o ho => ?_, ⟨hJ _ _, hJ _ _⟩⟩
        · simp only [bDef, decLowB, mkBlock, List.nil_append, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at hx
          obtain ⟨o, rfl, hx⟩ := hx; cases hx; rw [hG]; rfl
        · simp only [decLowB, mkBlock, List.mem_cons, List.not_mem_nil, or_false] at ho
          subst ho; trivial
      · refine ⟨fun x hx => h1 x ?_, fun o ho => h2 o ?_, hJ _ _⟩
        · simp only [bDef, decSlowB, mkBlock, List.nil_append, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at hx
          obtain ⟨o, rfl, hx⟩ := hx
          exact List.mem_append_right _ (List.mem_filterMap.2 ⟨_, by simp, hx⟩)
        · simp only [decSlowB, mkBlock, List.mem_cons, List.not_mem_nil, or_false] at ho
          subst ho; simp
      · refine splitDec_BT hG hJ ht rest (k + 1) _ [] [] (fun p hp => h1 p ?_) (fun x hx => h2 x ?_) q hq
        · simp only [List.nil_append, List.mem_append, List.mem_filterMap, List.mem_cons] at hp ⊢
          obtain ⟨o, h3, h4⟩ := hp
          exact .inr ⟨o, .inr (.inr h3), h4⟩
        · simp only [List.nil_append] at hx
          simp [hx]

/-- The names of the block stay. -/
theorem splitDec_defs {term : MTerm} : ∀ (ops : List MOp) (k : Nat) (lbl : String) (args : List MArg) (acc : List MOp),
    args ++ (acc ++ ops).filterMap opDef ⊆ (splitDec term k lbl args acc ops).2.flatMap bDef
  | [], k, lbl, args, acc => by
    rw [splitDec_nil]
    intro p hp
    simpa [bDef, mkBlock] using hp
  | o :: rest, k, lbl, args, acc => by
    cases ho : isDecCall o with
    | false =>
      rw [splitDec_cons_other term k lbl args acc ho]
      refine fun p hp => splitDec_defs rest k lbl args (o :: acc) ?_
      simp only [List.mem_append, List.mem_filterMap, List.mem_cons] at hp ⊢; grind
    | true =>
      obtain ⟨r, p, rfl⟩ := isDecCall_eq ho
      rw [splitDec_cons_dec]
      intro x hx
      simp only [List.mem_append, List.mem_filterMap, List.mem_cons] at hx
      simp only [List.flatMap_cons, List.mem_append]
      rcases hx with hx | ⟨o, ho | rfl | ho, hx⟩
      · exact .inl (List.mem_append_left _ hx)
      · refine .inl (List.mem_append_right _ (List.mem_filterMap.2 ⟨o, ?_, hx⟩))
        simp [mkBlock, ho]
      · refine .inr (.inr (.inr (.inr (.inl ?_))))
        exact List.mem_append_right _ (List.mem_filterMap.2 ⟨_, by simp [decSlowB, mkBlock], hx⟩)
      · exact .inr (.inr (.inr (.inr (.inr (splitDec_defs rest (k + 1) _ [] [] (List.mem_append_right _
          (List.mem_filterMap.2 ⟨o, by simpa using ho, hx⟩)))))))

/-- The label of a split at an index in `[k, k')`. -/
def Rg (k k' : Nat) (s : String) : Prop := ∃ j t, k ≤ j ∧ j < k' ∧ s = decPre j ++ t

theorem Rg.fresh {k k' : Nat} {s : String} (h : Rg k k' s) : FreshS s := by
  obtain ⟨j, t, -, -, h⟩ := h; exact ⟨j, t, h⟩

theorem Rg.mono {k k' i i' : Nat} {s : String} (h : Rg k k' s) (h1 : i ≤ k) (h2 : k' ≤ i') : Rg i i' s := by
  obtain ⟨j, t, h3, h4, h⟩ := h; exact ⟨j, t, by omega, by omega, h⟩

theorem Rg.ne {k k' i i' : Nat} {s s' : String} (h : Rg k k' s) (h' : Rg i i' s') (h1 : k' ≤ i) : s ≠ s' := by
  obtain ⟨j, t, h3, h4, rfl⟩ := h
  obtain ⟨j', t', h5, h6, rfl⟩ := h'
  intro h; have := decPre_inj h; omega

/-- **The labels of a split**: one block has the label and the arguments of the block, the others are new, without
    arguments and distinct. -/
theorem splitDec_shape {term : MTerm} : ∀ (ops : List MOp) (k : Nat) (lbl : String) (args : List MArg) (acc : List MOp),
    k ≤ (splitDec term k lbl args acc ops).1 ∧
    ∃ q qs, (splitDec term k lbl args acc ops).2 = q :: qs ∧ q.label = lbl ∧ q.args = args ∧
      (∀ c ∈ qs, Rg k (splitDec term k lbl args acc ops).1 c.label ∧ c.args = []) ∧ (qs.map (·.label)).Nodup
  | [], k, lbl, args, acc => by
    rw [splitDec_nil]; exact ⟨Nat.le_refl _, _, _, rfl, rfl, rfl, by simp, by simp⟩
  | o :: rest, k, lbl, args, acc => by
    cases ho : isDecCall o with
    | false => rw [splitDec_cons_other term k lbl args acc ho]; exact splitDec_shape rest k lbl args (o :: acc)
    | true =>
      obtain ⟨r, p, rfl⟩ := isDecCall_eq ho
      rw [splitDec_cons_dec]
      obtain ⟨h1, q, qs, h2, h3, h4, h5, h6⟩ := splitDec_shape (term := term) rest (k + 1) (decPre k ++ "done") [] []
      dsimp only
      rw [h2]
      refine ⟨by omega, _, _, rfl, rfl, rfl, fun c hc => ?_, ?_⟩
      · have hR : ∀ t, Rg k (splitDec term (k + 1) (decPre k ++ "done") [] [] rest).1 (decPre k ++ t) := fun t =>
          ⟨k, t, Nat.le_refl _, by omega, rfl⟩
        simp only [List.mem_cons] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | hc
        · exact ⟨hR _, rfl⟩
        · exact ⟨hR _, rfl⟩
        · exact ⟨hR _, rfl⟩
        · exact ⟨hR _, rfl⟩
        · exact ⟨h3 ▸ hR _, h4⟩
        · exact ⟨(h5 c hc).1.mono (by omega) (Nat.le_refl _), (h5 c hc).2⟩
      · have hN : ∀ t, decPre k ++ t ∉ qs.map (·.label) := fun t ht => by
          obtain ⟨c, h7, h8⟩ := List.mem_map.1 ht
          exact Rg.ne (k := k) (k' := k + 1) ⟨k, t, Nat.le_refl _, by omega, rfl⟩ (h5 c h7).1 (Nat.le_refl _) h8.symm
        have hd : ∀ {t u : String}, t ≠ u → decPre k ++ t ≠ decPre k ++ u := decPre_append_ne
        simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or, h3, decObjB, decDecrB, decLowB, decSlowB, mkBlock]
        exact ⟨⟨hd (by decide), hd (by decide), hd (by decide), hd (by decide), hN _⟩,
          ⟨hd (by decide), hd (by decide), hd (by decide), hN _⟩, ⟨hd (by decide), hd (by decide), hN _⟩,
          ⟨hd (by decide), hN _⟩, hN _, h6⟩

end

/-! ## The blocks of `inlineDec` -/

theorem foldl_inl_from : ∀ (bs : List MBlock) (st : Nat × List MBlock), ∀ q ∈ (bs.foldl inlStep st).2,
    q ∈ st.2 ∨ ∃ b ∈ bs, ∃ k, q ∈ (splitDec b.term k b.label b.args [] b.ops.toList).2
  | [], _, q, hq => .inl hq
  | b :: bs, st, q, hq => by
    rcases foldl_inl_from bs (inlStep st b) q hq with h | ⟨c, hc, k, h⟩
    · simp only [inlStep, List.mem_append] at h
      exact h.imp id fun h => ⟨b, List.mem_cons_self, _, h⟩
    · exact .inr ⟨c, List.mem_cons_of_mem _ hc, k, h⟩

theorem inlineDec_from {f : MFunc} {q : MBlock} (hq : q ∈ (inlineDec f).blocks) :
    ∃ b ∈ f.blocks, ∃ k, q ∈ (splitDec b.term k b.label b.args [] b.ops.toList).2 :=
  (foldl_inl_from f.blocks (0, []) q hq).resolve_left (by simp)

theorem gam_inl {f : MFunc} (hn : f.name ≠ "pg_dec") : gam f ⊆ gam (inlineDec f) := by
  intro p hp
  obtain ⟨b, hb, h1⟩ := List.mem_flatMap.1 hp
  obtain ⟨k, h2⟩ := inlineDec_mem f hn b hb
  obtain ⟨q, h3, h4⟩ := List.mem_flatMap.1 (splitDec_defs (term := b.term) b.ops.toList k b.label b.args [] h1)
  exact mem_gam (h2 q h3) h4

/-! ## The conditions on names -/

/-- **The conditions of the inline path** on the names of a function. -/
structure InlF (f : MFunc) : Prop where
  name : f.name ≠ "pg_dec"
  names : ∀ p ∈ gam f, freshB p.1 = false
  reads : ∀ s ∈ fnReads f, freshB s = false ∧ s ∉ fnDecRes f
  tgts : ∀ l ∈ fnTargets f, freshB l = false
  labN : ∀ b ∈ f.blocks, freshB b.label = false
  labs : (f.blocks.map (·.label)).Nodup

theorem foldl_inl_nodup : ∀ (bs : List MBlock) (st : Nat × List MBlock), (st.2.map (·.label)).Nodup →
    (∀ q ∈ st.2, freshB q.label = true → Rg 0 st.1 q.label) → (bs.map (·.label)).Nodup →
    (∀ b ∈ bs, freshB b.label = false ∧ b.label ∉ st.2.map (·.label)) → ((bs.foldl inlStep st).2.map (·.label)).Nodup
  | [], _, h, _, _, _ => h
  | b :: bs, st, h1, h2, h3, h4 => by
    rw [List.map_cons, List.nodup_cons] at h3
    obtain ⟨h5, h6⟩ := h4 b List.mem_cons_self
    obtain ⟨a1, q, qs, a2, a3, a4, a5, a6⟩ := splitDec_shape (term := b.term) b.ops.toList st.1 b.label b.args []
    have h7 : ∀ s, s ∈ (inlStep st b).2.map (·.label) → s ∈ st.2.map (·.label) ∨ s = b.label ∨
        Rg st.1 (inlStep st b).1 s := fun s hs => by
      simp only [inlStep, a2, List.map_append, List.map_cons, List.mem_append, List.mem_cons, a3] at hs
      rcases hs with hs | hs | hs
      · exact .inl hs
      · exact .inr (.inl hs)
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hs
        exact .inr (.inr (a5 c hc).1)
    refine foldl_inl_nodup bs (inlStep st b) ?_ (fun c hc hf => ?_) h3.2 fun c hc => ⟨(h4 c (List.mem_cons_of_mem _ hc)).1, fun h => ?_⟩
    · simp only [inlStep, a2, List.map_append, List.map_cons, a3]
      rw [List.nodup_append]
      refine ⟨h1, List.nodup_cons.2 ⟨fun h => ?_, a6⟩, fun s hs s' hs' he => ?_⟩
      · obtain ⟨c, hc, h8⟩ := List.mem_map.1 h
        rw [← h8, freshB_of (a5 c hc).1.fresh] at h5; cases h5
      · subst he
        rcases List.mem_cons.1 hs' with rfl | hs'
        · exact h6 hs
        · obtain ⟨c, hc, h8⟩ := List.mem_map.1 hs'
          obtain ⟨d, hd, h9⟩ := List.mem_map.1 hs
          have h10 := (a5 c hc).1
          rw [h8, ← h9] at h10
          exact (h2 d hd (freshB_of h10.fresh)).ne h10 (Nat.le_refl _) rfl
    · rcases h7 _ (List.mem_map_of_mem hc) with h | h | h
      · obtain ⟨d, hd, h9⟩ := List.mem_map.1 h
        rw [← h9] at hf ⊢
        exact (h2 d hd hf).mono (Nat.le_refl _) a1
      · rw [h, h5] at hf; cases hf
      · exact h.mono (Nat.zero_le _) (Nat.le_refl _)
    · have h8 := h4 c (List.mem_cons_of_mem _ hc)
      rcases h7 _ h with h | h | h
      · exact h8.2 h
      · exact h3.1 (h ▸ List.mem_map_of_mem hc)
      · rw [freshB_of h.fresh] at h8; cases h8.1

/-- **The check of the inline path accepts.** -/
theorem InlF.ok {f : MFunc} (h : InlF f) : inlOK f = true := by
  unfold inlOK
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  refine ⟨⟨⟨⟨h.name, fun s hs => ⟨(h.reads s hs).1, ?_⟩⟩, h.tgts⟩, h.labN⟩, ?_⟩
  · simpa using (h.reads s hs).2
  · rw [inlineDec_blocks_eq f h.name]
    exact foldl_inl_nodup f.blocks (0, []) (by simp) (by simp) h.labs fun b hb => ⟨h.labN b hb, by simp⟩

/-- **The inline path keeps the types.** -/
theorem TyF.inl {f : MFunc} (h : TyF S f) (hi : InlF f) : TyF S (inlineDec f) := by
  have hsub := gam_inl hi.name
  have hB : ∀ q ∈ (inlineDec f).blocks, BT S (inlG (gam f)) (JmpT (inlineDec f).blocks (gam (inlineDec f)))
      (gam (inlineDec f)) f.ret q := by
    intro q hq
    obtain ⟨b, hb, k, h1⟩ := inlineDec_from hq
    have hA : ∀ c ∈ (inlineDec f).blocks, (∃ b ∈ f.blocks, c.label = b.label ∧ c.args = b.args) ∨
        (FreshS c.label ∧ c.args = []) := by
      intro c hc
      obtain ⟨b, hb, k, h1⟩ := inlineDec_from hc
      obtain ⟨-, d, ds, a2, a3, a4, a5, -⟩ := splitDec_shape (term := b.term) b.ops.toList k b.label b.args []
      rw [a2] at h1
      rcases List.mem_cons.1 h1 with rfl | h1
      · exact .inl ⟨b, hb, a3, a4⟩
      · exact .inr ⟨(a5 c h1).1.fresh, (a5 c h1).2⟩
    refine splitDec_BT (fun k t => inlG_pre _ k t) (fun k t c hc hl => ?_) ((h.term b hb).imp hsub fun l hl args hj c hc h2 => ?_)
      b.ops.toList k b.label b.args [] (fun p hp => ?_) (fun o ho => (h.ops b hb o ho).mono hsub) q h1
    · rcases hA c hc with ⟨d, hd, h2, -⟩ | ⟨-, h2⟩
      · have := hi.labN d hd
        rw [← h2, hl, freshB_of (freshS_pre k t)] at this; cases this
      · rw [h2]; exact .nil
    · have h3 := hi.tgts l (List.mem_flatMap.2 ⟨b, hb, hl⟩)
      rcases hA c hc with ⟨d, hd, h4, h5⟩ | ⟨h4, -⟩
      · rw [h5]; exact (hj d hd (h4.symm.trans h2)).mono hsub
      · rw [h2] at h4; rw [freshB_of h4] at h3; cases h3
    · have h3 : p ∈ gam f := mem_gam hb hp
      unfold inlG
      rw [hi.names p h3]
      exact lookup_cons h.cons h3
  refine ⟨fun s t t' h1 h2 => ?_, fun b hb => (hB b hb).ops, fun b hb => (hB b hb).term, ?_⟩
  · obtain ⟨b, hb, h1⟩ := List.mem_flatMap.1 h1
    obtain ⟨c, hc, h2⟩ := List.mem_flatMap.1 h2
    exact Option.some.inj (((hB b hb).defs _ h1).symm.trans ((hB c hc).defs _ h2))
  · obtain ⟨b, bs, h1, h2⟩ := h.entry
    obtain ⟨rest, h3⟩ := inlineDec_head f hi.name h1
    obtain ⟨q, qs, h4, -, h5⟩ := splitDec_head b.term 0 b.label b.args [] b.ops.toList
    exact ⟨q, qs ++ rest, by rw [h3, h4]; rfl, by rw [h5]; exact h2⟩

end PureVeir.Proof.RcMain.Gate
