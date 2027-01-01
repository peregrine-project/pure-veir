module

public import PureVeir.Proof.StrFront.Sim
public import PureVeir.Proof.StrFront.Ops
import all PureVeir.Compiler.StrSrc
import all PureVeir.Compiler.ArrUSize
import all PureVeir.Semantics.Builtins
import all Lean.Compiler.LCNF.Basic

/-!
# The builtins on the values of the new program

`sV π` makes a string the byte array of its UTF-8 bytes. A builtin that keeps its name gives the same result on such values:
`prim_sV`. The builtins that take a string have another name after the pass; `opTab_ok` and `cmpTab_ok` are about these.
-/

@[expose] public section

namespace PureVeir.Proof.StrFront

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain

variable [BRep] {π : LitMap}

/-! ## The builtins that keep their name -/

theorem listOfI?_sV : ∀ {v : IVal} {xs : List IVal}, listOfI? v = some xs → listOfI? (sV π v) = some (xs.map (sV π))
  | .ctor i [] sc, xs, h => by
    simp only [sV_ctor, List.map_nil, listOfI?] at h ⊢
    split at h <;> cases h
    rw [ite_eq_left ‹_›]; rfl
  | .ctor i [x, l] sc, xs, h => by
    simp only [sV_ctor, List.map_cons, List.map_nil, listOfI?] at h ⊢
    split at h
    · rw [ite_eq_left ‹_›]
      obtain ⟨ys, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [listOfI?_sV h1]; rfl
    · cases h
  | .ctor _ [_] _, _, h => by simp [listOfI?] at h
  | .ctor _ (_ :: _ :: _ :: _) _, _, h => by simp [listOfI?] at h
  | .num _, _, h => by simp [listOfI?] at h
  | .str _, _, h => by simp [listOfI?] at h
  | .erased, _, h => by simp [listOfI?] at h
  | .pap _ _, _, h => by simp [listOfI?] at h
  | .jp _ _ _, _, h => by simp [listOfI?] at h

theorem arrOfI?_sV {v : IVal} {xs : List IVal} (h : arrOfI? v = some xs) : arrOfI? (sV π v) = some (xs.map (sV π)) := by
  unfold arrOfI? at h
  split at h
  · split at h
    · simp only [sV_ctor, List.map_cons, List.map_nil, arrOfI?]
      rw [ite_eq_left ‹_›, listOfI?_sV h]
    · cases h
  · cases h

theorem sV_listI (xs : List IVal) : sV π (listI xs) = listI (xs.map (sV π)) := by
  induction xs with
  | nil => simp [listI]
  | cons x xs ih => simp [listI, ih]
theorem sV_arrI (xs : List IVal) : sV π (arrI xs) = arrI (xs.map (sV π)) := by simp [arrI, sV_listI]
theorem sV_bytesI (bs : List Nat) : sV π (bytesI bs) = bytesI bs := by simp [bytesI, Function.comp_def]
theorem sV_boolI (b : Bool) : sV π (boolI b) = boolI b := by simp [boolI]

theorem numOfI?_sV {v : IVal} {n : Nat} (h : numOfI? v = some n) : numOfI? (sV π v) = some n := by
  cases v <;> first | (cases h; done) | (rw [sV_num]; exact h)
theorem mapM_numOfI?_sV : ∀ {vs : List IVal} {ns : List Nat}, vs.mapM numOfI? = some ns → (vs.map (sV π)).mapM numOfI? = some ns
  | [], _, h => h
  | v :: vs, ns, h => by
    rw [List.mapM_cons] at h
    obtain ⟨n, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ms, h2, h⟩ := Option.bind_eq_some_iff.1 h
    rw [List.map_cons, List.mapM_cons, numOfI?_sV h1, Option.bind_eq_bind, Option.bind_some, mapM_numOfI?_sV h2]; exact h
theorem bytesOfI?_sV {v : IVal} {bs : List Nat} (h : bytesOfI? v = some bs) : bytesOfI? (sV π v) = some bs := by
  unfold bytesOfI? at h
  split at h
  · split at h
    · simp only [sV_ctor, bytesOfI?]; rw [ite_eq_left ‹_›, mapM_numOfI?_sV h]
    · cases h
  · cases h

theorem array_sV {f : Name} {ar : Nat} {g : List IVal → Option IVal} (hp : arrayPrimsI f = some (ar, g)) {vs : List IVal}
    {w : IVal} (h : g vs = some w) : g (vs.map (sV π)) = some (sV π w) := by
  unfold arrayPrimsI at hp
  split at hp <;> first | (cases hp; done) | skip
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    simp only at h ⊢
  all_goals first
    | (cases h; simp [sV_arrI]; done)
    | (split at h <;> first
        | (cases h; done)
        | (obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
           first
            | (simp [arrOfI?_sV hx, sV_arrI, sV_listI, List.map_set]; done)
            | (simp [listOfI?_sV hx, sV_arrI]; done))
        | (cases h; simp [sV_arrI]; done)
        | (obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.1 h
           simp only [List.map_cons, List.map_nil, sV_num, arrOfI?_sV hx, Option.bind_some, List.getElem?_map, h, Option.map_some]
           done)
        | (obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.1 h
           obtain ⟨x, h1, h⟩ := Option.bind_eq_some_iff.1 h
           obtain ⟨y, h2, h⟩ := Option.bind_eq_some_iff.1 h
           cases h
           simp [arrOfI?_sV hx, h1, h2, sV_arrI, List.map_set]))

theorem bytes_sV {f : Name} {ar : Nat} {g : List IVal → Option IVal} (hp : bytePrimsI f = some (ar, g)) {vs : List IVal}
    {w : IVal} (h : g vs = some w) : g (vs.map (sV π)) = some (sV π w) := by
  unfold bytePrimsI bytSem at hp
  split at hp <;> first | (cases hp; done) | skip
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    simp only at h ⊢
    split at h <;> first | (cases h; done) | skip
  all_goals first
    | (cases h; simp [sV_bytesI]; done)
    | (obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
       simp [bytesOfI?_sV hx, sV_bytesI]; done)
    | (obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.1 h
       obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
       simp [bytesOfI?_sV hx, bytesOfI?_sV hy, sV_bytesI, boolI])

theorem misc_sV {f : Name} (hf : f ≠ ``String.decEq) {ar : Nat} {g : List IVal → Option IVal} (hp : miscPrimsI f = some (ar, g))
    {vs : List IVal} {w : IVal} (h : g vs = some w) : g (vs.map (sV π)) = some (sV π w) := by
  unfold miscPrimsI at hp
  split at hp <;> first | (cases hp; done) | (exact absurd rfl hf) | (exact bytes_sV hp h) | skip
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    simp only at h ⊢
    split at h <;> first | (cases h; done) | skip
    cases h
    simp [intI]

/-- A value of the mono phase without a string. -/
def NoStr : Val → Prop
  | .str _ => False
  | _ => True

theorem toMono?_sV {v : IVal} {x : Val} (h : toMono? v = some x) (hx : NoStr x) : toMono? (sV π v) = some x := by
  cases v with
  | ctor i os sc =>
    match os with
    | [] => simp [toMono?] at h
    | [x] => cases x <;> simp [toMono?] at h ⊢ <;> exact h
    | _ :: _ :: _ => simp [toMono?] at h
  | str s => cases h; exact hx.elim
  | pap _ _ => simp [toMono?] at h
  | jp _ _ _ => simp [toMono?] at h
  | erased => simpa [toMono?] using h
  | num _ => simpa [toMono?] using h

theorem mapM_toMono?_sV : ∀ {vs : List IVal} {us : List Val}, vs.mapM toMono? = some us → (∀ u ∈ us, NoStr u) →
    (vs.map (sV π)).mapM toMono? = some us
  | [], _, h, _ => h
  | v :: vs, us, h, hn => by
    rw [List.mapM_cons] at h
    obtain ⟨n, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ms, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [List.map_cons, List.mapM_cons, toMono?_sV h1 (hn _ (by simp)), Option.bind_eq_bind, Option.bind_some,
      mapM_toMono?_sV h2 fun u hu => hn u (by simp [hu])]; rfl

theorem ofMono?_sV {x : Val} {w : IVal} (h : ofMono? x = some w) (hx : NoStr x) : sV π w = w := by
  unfold ofMono? at h
  split at h <;> (try split at h) <;> (try split at h) <;> first
    | (cases h; done) | exact hx.elim | (cases h; simp [intI])

/-- A builtin that takes no string and gives none. -/
def Plain (g : List Val → Option Val) : Prop := ∀ us x, g us = some x → (∀ u ∈ us, NoStr u) ∧ NoStr x

theorem noStr_boolV (b : Bool) : NoStr (boolV b) := trivial
theorem noStr_intV (i : Int) : NoStr (Mono.intV i) := by cases i <;> trivial
theorem intOf_noStr {v : Val} {i : Int} (h : Mono.intOf? v = some i) : NoStr v := by
  cases v <;> first | trivial | cases h

theorem plain_u2 (w : Nat) (f : Nat → Nat → Nat) : Plain (Mono.u2 w f).2 := by
  intro us x h; simp only [Mono.u2] at h; split at h <;> cases h; simp [NoStr]
theorem plain_u1 (w : Nat) (f : Nat → Nat) : Plain (Mono.u1 w f).2 := by
  intro us x h; simp only [Mono.u1] at h; split at h <;> cases h; simp [NoStr]
theorem plain_ub (f : Nat → Nat → Bool) : Plain (Mono.ub f).2 := by
  intro us x h; simp only [Mono.ub] at h; split at h <;> cases h; simp [NoStr, boolV]
theorem plain_i2 {f : Int → Int → Val} (hf : ∀ a b, NoStr (f a b)) : Plain (Mono.i2 f).2 := by
  intro us x h; simp only [Mono.i2] at h
  split at h
  · obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    simp [intOf_noStr h1, intOf_noStr h2, hf]
  · cases h
theorem plain_i1 {f : Int → Val} (hf : ∀ a, NoStr (f a)) : Plain (Mono.i1 f).2 := by
  intro us x h; simp only [Mono.i1] at h
  split at h
  · obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    simp [intOf_noStr h1, hf]
  · cases h

theorem val_nat? : ∀ {us : List Val} {ns : List Nat}, us.mapM Val.nat? = some ns → ∀ u ∈ us, NoStr u
  | [], _, _, _, hu => by cases hu
  | v :: us, ns, h, u, hu => by
    rw [List.mapM_cons] at h
    obtain ⟨n, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ms, h2, h⟩ := Option.bind_eq_some_iff.1 h
    rcases List.mem_cons.1 hu with rfl | hu
    · cases u <;> first | trivial | cases h1
    · exact val_nat? h2 u hu

/-- The builtins on numbers take numbers and give a number, a `Bool` or a `Decidable`. -/
theorem nat_prims {f : Name} {p : Nat × (List Val → Option Val)} (h : natPrims false f = some p) : ∀ us x, p.2 us = some x →
    (∀ u ∈ us, NoStr u) ∧ ((∃ n, x = .nat n) ∨ (∃ b, x = boolV b) ∨ ∃ b, x = decV b) := by
  have h2 : ∀ (g : Nat → Nat → Val), (∀ a b, (∃ n, g a b = .nat n) ∨ (∃ c, g a b = boolV c) ∨ ∃ c, g a b = decV c) → ∀ us x,
      (nat2 g).2 us = some x → (∀ u ∈ us, NoStr u) ∧ ((∃ n, x = .nat n) ∨ (∃ b, x = boolV b) ∨ ∃ b, x = decV b) := by
    intro g hg us x h
    simp only [nat2] at h
    split at h <;> cases h
    exact ⟨by simp [NoStr], hg _ _⟩
  unfold natPrims at h
  split at h
  case h_17 =>
    obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.1 h
    intro us x h
    simp only [natN] at h
    split at h
    · obtain ⟨ns, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨val_nat? h1, .inl ⟨_, rfl⟩⟩
    · cases h
  all_goals cases h
  all_goals first
    | exact h2 _ fun a b => .inl ⟨_, rfl⟩
    | exact h2 _ fun a b => .inr (.inl ⟨_, rfl⟩)
    | exact h2 _ fun a b => .inr (.inr ⟨_, rfl⟩)
    | (intro us x h
       simp only [nat1] at h
       split at h <;> cases h
       exact ⟨by simp [NoStr], .inl ⟨_, rfl⟩⟩)

theorem plain_nat {f : Name} {p : Nat × (List Val → Option Val)} (h : Mono.monoNatPrims false f = some p) : Plain p.2 := by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
  intro us x hx
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨h1, h2⟩ := nat_prims hq us y hy
  refine ⟨h1, ?_⟩
  rcases h2 with ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
  · trivial
  · cases b <;> simp [boolV, NoStr]
  · simp [decV, boolV, NoStr]

theorem plain_uint {f : Name} {p : Nat × (List Val → Option Val)} (h : Mono.uintPrims f = some p) : Plain p.2 := by
  unfold Mono.uintPrims at h
  split at h
  · obtain ⟨e, -, he⟩ := List.exists_of_findSome?_eq_some h
    simp only at he
    split at he <;> cases he
    exact plain_u1 _ _
  · obtain ⟨e, -, h⟩ := Option.bind_eq_some_iff.1 h
    simp only [Mono.uintOp] at h
    split at h <;> cases h <;> first | exact plain_u2 _ _ | exact plain_u1 _ _ | exact plain_ub _
  · cases h

theorem plain_int {f : Name} {p : Nat × (List Val → Option Val)} (h : Mono.intPrims f = some p) : Plain p.2 := by
  unfold Mono.intPrims at h
  split at h <;> cases h <;> first
    | exact plain_i2 fun _ _ => noStr_intV _
    | exact plain_i1 fun _ => noStr_intV _
    | exact plain_i1 fun _ => trivial
    | exact plain_i2 fun _ _ => trivial

theorem plain_char {f : Name} (hf : f ≠ ``Char.ofNatAux) {p : Nat × (List Val → Option Val)} (h : Mono.charPrims f = some p) :
    Plain p.2 := by
  unfold Mono.charPrims at h
  split at h <;> cases h <;> first
    | exact absurd rfl hf
    | (intro us x h; simp only at h; split at h <;> cases h; simp [NoStr])

/-- The arrays of the mono phase are not reached: `arrayPrimsI` has their names. -/
theorem array_mono {f : Name} (h : arrayPrimsI f = none) : Mono.arrayPrims f = none := by
  unfold Mono.arrayPrims
  split <;> first | rfl | (exfalso; cases h)

/-- **A builtin that keeps its name** gives the same on the values of the new program. -/
theorem prim_sV {f : Name} (h1 : f ≠ ``String.decEq) (h2 : f ≠ ``Char.ofNatAux) {ar : Nat} {g : List IVal → Option IVal}
    (hp : impurePrims false f = some (ar, g)) {vs : List IVal} {w : IVal} (h : g vs = some w) :
    g (vs.map (sV π)) = some (sV π w) := by
  unfold impurePrims at hp
  cases ha : arrayPrimsI f with
  | some p => rw [ha] at hp; cases hp; exact array_sV ha h
  | none =>
    rw [ha] at hp
    simp only [Option.orElse] at hp
    cases hm : miscPrimsI f with
    | some p => rw [hm] at hp; cases hp; exact misc_sV h1 hm h
    | none =>
      rw [hm] at hp
      simp only at hp
      cases h3 : v436PrimsI f with
      | some p =>
        rw [h3] at hp; cases hp
        unfold v436PrimsI at h3
        split at h3
        · cases h3
          simp only at h
          split at h
          · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
            simp [tagOf_sV ht]
          · cases h
        · cases h3
      | none =>
        rw [h3] at hp
        simp only at hp
        obtain ⟨b, hb, hb'⟩ := Option.map_eq_some_iff.1 hp
        cases hb'
        have hP : Plain b.2 := by
          unfold Mono.monoPrims at hb
          rw [array_mono ha] at hb
          cases k1 : Mono.monoNatPrims false f with
          | some p => rw [k1] at hb; cases hb; exact plain_nat k1
          | none =>
            rw [k1] at hb
            simp only [Option.orElse] at hb
            cases k2 : Mono.uintPrims f with
            | some p => rw [k2] at hb; cases hb; exact plain_uint k2
            | none =>
              rw [k2] at hb
              simp only at hb
              cases k3 : Mono.intPrims f with
              | some p => rw [k3] at hb; cases hb; exact plain_int k3
              | none => rw [k3] at hb; exact plain_char h2 hb
        obtain ⟨us, x, hu, hx, hw⟩ := ArrFront.USz.mono_inv h
        obtain ⟨n1, n2⟩ := hP _ _ hx
        simp only
        rw [mapM_toMono?_sV hu n1, ofMono?_sV hw n2]
        exact Option.bind_eq_some_iff.2 ⟨_, rfl, Option.bind_eq_some_iff.2 ⟨_, hx, hw⟩⟩

end PureVeir.Proof.StrFront
