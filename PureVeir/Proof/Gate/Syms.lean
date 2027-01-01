module

public import PureVeir.Proof.Gate.Keep
public import PureVeir.Proof.RcRlink.LinkR
import all Init.Prelude
import all Init.Core
import all Init.Meta.Defs
import all Init.Data.Repr
import all Init.Data.Char.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all PureVeir.Compiler.Mlir
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The symbols of the reserved names

The symbols of the functions of reset and reuse are `_rcb_reset.n`, `_rcb_resetm.n.M`, `_rcb_reuse.t.n`. They
begin with `_rcb_re`, different functions have different symbols, and no builtin or function of the runtime has
such a symbol. So a program whose own symbols do not begin with `_rcb_re` has no clash with them.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Reu (Sk skName semName)
open PureVeir.Proof.RcBlink (auxNamesB)

/-- The symbol of a name. -/
abbrev sy (f : Name) : String := mangle (nameStr f)

/-- The symbol begins as those of the functions of reset and reuse. -/
def rtSym (s : String) : Bool := "_rcb_re".toList.isPrefixOf s.toList

/-! ## Digits -/

theorem mangleL_id : ∀ {l : List Char}, (∀ c ∈ l, (c.isAlphanum || c == '_' || c == '.') = true) → mangleL l = l
  | [], _ => rfl
  | c :: l, h => by
    rw [mangleL, mangleChar, if_pos (h c List.mem_cons_self), mangleL_id fun c hc => h c (List.mem_cons_of_mem _ hc)]
    rfl

theorem digit_ok {n : Nat} {c : Char} (h : c ∈ Nat.toDigits 10 n) : (c.isAlphanum || c == '_' || c == '.') = true := by
  have := Nat.isDigit_of_mem_toDigits (by omega) (by omega) h
  simp [Char.isAlphanum, this]

theorem dot_digits (n : Nat) : '.' ∉ Nat.toDigits 10 n := fun h => by
  have := Nat.isDigit_of_mem_toDigits (by omega) (by omega) h
  revert this; decide

theorem digits_inj {n m : Nat} (h : Nat.toDigits 10 n = Nat.toDigits 10 m) : n = m := by
  have := congrArg (fun l => Nat.ofDigitChars 10 l 0) h
  simpa using this

theorem dot_split : ∀ {a a' b b' : List Char}, '.' ∉ a → '.' ∉ a' → a ++ '.' :: b = a' ++ '.' :: b' → a = a' ∧ b = b'
  | [], [], _, _, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], c :: a', _, _, _, h2, h => absurd (List.mem_cons.2 (.inl (List.cons.inj h).1)) h2
  | c :: a, [], _, _, h1, _, h => absurd (List.mem_cons.2 (.inl (List.cons.inj h).1.symm)) h1
  | c :: a, c' :: a', _, _, h1, h2, h => by
    obtain ⟨e1, e2⟩ := List.cons.inj h
    obtain ⟨e3, e4⟩ := dot_split (fun h => h1 (List.mem_cons_of_mem _ h)) (fun h => h2 (List.mem_cons_of_mem _ h)) e2
    exact ⟨by rw [e1, e3], e4⟩

/-! ## The symbols -/

theorem sy_toList (f : Name) : (sy f).toList = mangleL (nameL f) := by
  unfold sy mangle nameStr; simp

/-- The characters `l` of a name without inaccessible parts, macro scopes and pseudo-syntax. -/
structure Good (f : Name) (l : List Char) : Prop where
  ne : f ≠ .anonymous
  acc : isInaccessibleL f = false
  mac : hasMacroScopesL f = false
  root : ∃ c r, rootStrL f = some (c :: r) ∧ (c == '#' || c == '?') = false
  eq : nameWith compEscL f = l
  one : ∀ s, f ≠ .str .anonymous s

theorem Good.num {f : Name} {l : List Char} (h : Good f l ∨ ∃ s, f = .str .anonymous s ∧ isInaccessibleL f = false ∧
    hasMacroScopesL f = false ∧ (∃ c r, rootStrL f = some (c :: r) ∧ (c == '#' || c == '?') = false) ∧
      nameWith compEscL f = l) (n : Nat) : Good (.num f n) (l ++ '.' :: Nat.toDigits 10 n) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ : f ≠ .anonymous ∧ isInaccessibleL f = false ∧ hasMacroScopesL f = false ∧
      (∃ c r, rootStrL f = some (c :: r) ∧ (c == '#' || c == '?') = false) ∧ nameWith compEscL f = l := by
    rcases h with h | ⟨s, h0, h⟩
    · exact ⟨h.ne, h.acc, h.mac, h.root, h.eq⟩
    · exact ⟨by rw [h0]; simp, h⟩
  refine ⟨by simp, h2, h3, h4, ?_, by simp⟩
  rw [nameWith, h5, Nat.toList_repr]
  exact h1

theorem Good.sem {f : Name} {l : List Char} (h : Good f l) : Good (.str f "sem") (l ++ ".sem".toList) := by
  refine ⟨by simp, (by decide : ("sem".toList.contains '✝' || "sem".toList == "_inaccessible".toList) = false),
    (by decide : ("sem".toList == "_hyg".toList) = false), ?_, ?_, fun s hs => h.ne (Name.str.inj hs).1⟩
  · obtain ⟨c, r, h1, h2⟩ := h.root
    refine ⟨c, r, ?_, h2⟩
    rw [rootStrL]
    · exact h1
    · exact h.ne
  · rw [nameWith, h.eq]
    · exact congrArg (l ++ ·) (by decide : '.' :: compEscL "sem".toList = ".sem".toList)
    · exact h.ne

theorem Good.nameL {f : Name} {l : List Char} (h : Good f l) : nameL f = l := by
  obtain ⟨c, r, h1, h2⟩ := h.root
  have h3 : pseudoL f = false := by
    unfold pseudoL
    rw [h1]
    simp only [h2, Bool.or_false]
    split
    · exact absurd rfl (h.one _)
    · rfl
  unfold PureVeir.Compiler.nameL
  rw [h.acc, h.mac, h3]
  exact h.eq

theorem good_reset (n : Nat) : Good (RCB.resetName n) ("_rcb_reset.".toList ++ Nat.toDigits 10 n) :=
  Good.num (f := `_rcb_reset) (l := "_rcb_reset".toList)
    (.inr ⟨_, rfl, by decide, by decide, ⟨'_', "rcb_reset".toList, by decide, by decide⟩, by decide⟩) n

theorem good_resetT (n : Nat) : Good (RCB.resetTName n) ("_rcb_resett.".toList ++ Nat.toDigits 10 n) :=
  Good.num (f := `_rcb_resett) (l := "_rcb_resett".toList)
    (.inr ⟨_, rfl, by decide, by decide, ⟨'_', "rcb_resett".toList, by decide, by decide⟩, by decide⟩) n

theorem good_resetM (n M : Nat) : Good (RCB.resetMName n M)
    ("_rcb_resetm.".toList ++ (Nat.toDigits 10 n ++ '.' :: Nat.toDigits 10 M)) := by
  have := Good.num (.inl (Good.num (f := `_rcb_resetm) (l := "_rcb_resetm".toList)
    (.inr ⟨_, rfl, by decide, by decide, ⟨'_', "rcb_resetm".toList, by decide, by decide⟩, by decide⟩) n)) M
  rw [List.append_assoc] at this
  exact this

theorem good_reuse (t n : Nat) : Good (RCB.reuseName t n)
    ("_rcb_reuse.".toList ++ (Nat.toDigits 10 t ++ '.' :: Nat.toDigits 10 n)) := by
  have := Good.num (.inl (Good.num (f := `_rcb_reuse) (l := "_rcb_reuse".toList)
    (.inr ⟨_, rfl, by decide, by decide, ⟨'_', "rcb_reuse".toList, by decide, by decide⟩, by decide⟩) t)) n
  rw [List.append_assoc] at this
  exact this

theorem sy_reset (n : Nat) : (sy (RCB.resetName n)).toList = "_rcb_reset.".toList ++ Nat.toDigits 10 n := by
  rw [sy_toList, (good_reset n).nameL]
  refine mangleL_id fun c hc => ?_
  rcases List.mem_append.1 hc with hc | hc
  · exact (by decide : ∀ c ∈ "_rcb_reset.".toList, (c.isAlphanum || c == '_' || c == '.') = true) c hc
  · exact digit_ok hc

theorem sy_num2 (p : List Char) (hp : ∀ c ∈ p, (c.isAlphanum || c == '_' || c == '.') = true) (a b : Nat) :
    mangleL (p ++ (Nat.toDigits 10 a ++ '.' :: Nat.toDigits 10 b)) =
      p ++ (Nat.toDigits 10 a ++ '.' :: Nat.toDigits 10 b) := by
  refine mangleL_id fun c hc => ?_
  rcases List.mem_append.1 hc with hc | hc
  · exact hp c hc
  · rcases List.mem_append.1 hc with hc | hc
    · exact digit_ok hc
    · rcases List.mem_cons.1 hc with rfl | hc
      · rfl
      · exact digit_ok hc

theorem sy_resetM (n M : Nat) : (sy (RCB.resetMName n M)).toList =
    "_rcb_resetm.".toList ++ (Nat.toDigits 10 n ++ '.' :: Nat.toDigits 10 M) := by
  rw [sy_toList, (good_resetM n M).nameL]
  exact sy_num2 _ (by decide) n M

theorem sy_reuse (t n : Nat) : (sy (RCB.reuseName t n)).toList =
    "_rcb_reuse.".toList ++ (Nat.toDigits 10 t ++ '.' :: Nat.toDigits 10 n) := by
  rw [sy_toList, (good_reuse t n).nameL]
  exact sy_num2 _ (by decide) t n

/-- The function is one of the kind of the emitter: `reuseD` without a reset, `reuse` with one. -/
def okK (rrd : Bool) : Sk → Prop
  | .reset _ _ => True
  | .reuse _ _ => rrd = false
  | .reuseD _ _ => rrd = true

/-- **Different functions of reset and reuse have different symbols.** -/
theorem sk_inj {rrd : Bool} {s s' : Sk} (h : okK rrd s) (h' : okK rrd s') (e : sy (skName s) = sy (skName s')) :
    s = s' := by
  have e := congrArg String.toList e
  have rr : ∀ {n m : Nat}, (sy (RCB.resetName n)).toList = (sy (RCB.resetName m)).toList → n = m := fun e => by
    rw [sy_reset, sy_reset] at e; exact digits_inj (List.append_cancel_left e)
  have mm : ∀ {n M n' M' : Nat}, (sy (RCB.resetMName n M)).toList = (sy (RCB.resetMName n' M')).toList →
      n = n' ∧ M = M' := fun e => by
    rw [sy_resetM, sy_resetM] at e
    obtain ⟨h1, h2⟩ := dot_split (dot_digits _) (dot_digits _) (List.append_cancel_left e)
    exact ⟨digits_inj h1, digits_inj h2⟩
  have uu : ∀ {n M n' M' : Nat}, (sy (RCB.reuseName n M)).toList = (sy (RCB.reuseName n' M')).toList →
      n = n' ∧ M = M' := fun e => by
    rw [sy_reuse, sy_reuse] at e
    obtain ⟨h1, h2⟩ := dot_split (dot_digits _) (dot_digits _) (List.append_cancel_left e)
    exact ⟨digits_inj h1, digits_inj h2⟩
  have rm : ∀ {n n' M' : Nat}, (sy (RCB.resetName n)).toList ≠ (sy (RCB.resetMName n' M')).toList := fun e => by
    rw [sy_reset, sy_resetM] at e
    have := congrArg (·[10]?) e
    simp at this
  have ru : ∀ {n n' M' : Nat}, (sy (RCB.resetName n)).toList ≠ (sy (RCB.reuseName n' M')).toList := fun e => by
    rw [sy_reset, sy_reuse] at e
    have := congrArg (·[7]?) e
    simp at this
  have mu : ∀ {n M n' M' : Nat}, (sy (RCB.resetMName n M)).toList ≠ (sy (RCB.reuseName n' M')).toList := fun e => by
    rw [sy_resetM, sy_reuse] at e
    have := congrArg (·[7]?) e
    simp at this
  have resetC : ∀ {n M : Nat}, (M = 0 ∧ skName (.reset n M) = RCB.resetName n) ∨
      (M ≠ 0 ∧ skName (.reset n M) = RCB.resetMName n M) := fun {n M} => by
    by_cases hM : M = 0
    · exact .inl ⟨hM, by simp [skName, hM]⟩
    · exact .inr ⟨hM, by simp [skName, hM]⟩
  cases s with
  | reset n M =>
    cases s' with
    | reset n' M' =>
      rcases resetC (n := n) (M := M) with ⟨rfl, h1⟩ | ⟨h0, h1⟩ <;>
        rcases resetC (n := n') (M := M') with ⟨rfl, h2⟩ | ⟨h0', h2⟩ <;> rw [h1, h2] at e
      · rw [rr e]
      · exact absurd e rm
      · exact absurd e.symm rm
      · obtain ⟨rfl, rfl⟩ := mm e; rfl
    | reuse t' n' | reuseD t' n' =>
      rcases resetC (n := n) (M := M) with ⟨rfl, h1⟩ | ⟨h0, h1⟩ <;> rw [h1] at e
      · exact absurd e ru
      · exact absurd e mu
  | reuse t n =>
    cases s' with
    | reset n' M' =>
      rcases resetC (n := n') (M := M') with ⟨rfl, h1⟩ | ⟨h0, h1⟩ <;> rw [h1] at e
      · exact absurd e.symm ru
      · exact absurd e.symm mu
    | reuse t' n' => obtain ⟨rfl, rfl⟩ := uu e; rfl
    | reuseD t' n' => cases h.symm.trans h'
  | reuseD t n =>
    cases s' with
    | reset n' M' =>
      rcases resetC (n := n') (M := M') with ⟨rfl, h1⟩ | ⟨h0, h1⟩ <;> rw [h1] at e
      · exact absurd e.symm ru
      · exact absurd e.symm mu
    | reuse t' n' => cases h.symm.trans h'
    | reuseD t' n' => obtain ⟨rfl, rfl⟩ := uu e; rfl

theorem rtSym_of {s : String} {p l : List Char} (h : s.toList = p ++ l) (hp : "_rcb_re".toList.isPrefixOf p = true) :
    rtSym s = true := by
  unfold rtSym
  rw [h, List.isPrefixOf_iff_prefix]
  exact (List.isPrefixOf_iff_prefix.1 hp).trans (List.prefix_append _ _)

theorem mangleL_append (a b : List Char) : mangleL (a ++ b) = mangleL a ++ mangleL b := by
  induction a with
  | nil => rfl
  | cons c a ih => rw [List.cons_append, mangleL, mangleL, ih, List.append_assoc]

/-- **The symbols of the reserved names begin with `_rcb_re`.** -/
theorem rtSym_rt {f : Name} (h : RtName f) : rtSym (sy f) = true := by
  rcases h with ⟨n, rfl⟩ | ⟨t, n, rfl⟩ | ⟨n, M, rfl⟩ | ⟨n, rfl⟩
  · exact rtSym_of (sy_reset n) (by decide)
  · exact rtSym_of (sy_reuse t n) (by decide)
  · exact rtSym_of (sy_resetM n M) (by decide)
  · refine rtSym_of (p := "_rcb_resett.".toList) (l := mangleL (Nat.toDigits 10 n)) ?_ (by decide)
    rw [sy_toList, (good_resetT n).nameL, mangleL_append, mangleL_id (l := "_rcb_resett.".toList) (by decide)]

theorem rtName_sk (s : Sk) : RtName (skName s) := by
  cases s with
  | reset n M =>
    by_cases h : M = 0
    · exact .inl ⟨n, by simp [skName, h]⟩
    · exact .inr (.inr (.inl ⟨n, M, by simp [skName, h]⟩))
  | reuse t n | reuseD t n => exact .inr (.inl ⟨t, n, rfl⟩)

/-- The name of the meaning of a function of reset and reuse has a reserved symbol. -/
theorem rtSym_sem (s : Sk) : rtSym (sy (semName s)) = true := by
  have key : ∀ (f : Name) (p : String) (l : List Char),
      (∀ c ∈ p.toList, (c.isAlphanum || c == '_' || c == '.') = true) →
      "_rcb_re".toList.isPrefixOf p.toList = true → Good f (p.toList ++ l) → rtSym (sy (.str f "sem")) = true := by
    intro f p l h1 h2 h3
    refine rtSym_of (p := p.toList) (l := mangleL (l ++ ".sem".toList)) ?_ h2
    rw [sy_toList, h3.sem.nameL, List.append_assoc, mangleL_append, mangleL_id h1]
  cases s with
  | reset n M =>
    by_cases hM : M = 0
    · have e : semName (.reset n M) = .str (RCB.resetName n) "sem" := by simp [semName, skName, hM]
      rw [e]; exact key _ "_rcb_reset." _ (by decide) (by decide) (good_reset n)
    · have e : semName (.reset n M) = .str (RCB.resetMName n M) "sem" := by simp [semName, skName, hM]
      rw [e]; exact key _ "_rcb_resetm." _ (by decide) (by decide) (good_resetM n M)
  | reuse t n => exact key _ "_rcb_reuse." _ (by decide) (by decide) (good_reuse t n)
  | reuseD t n => exact key _ "_rcb_reuse." _ (by decide) (by decide) (good_reuse t n)

/-! ## The fixed symbols -/

/-- The symbols of the runtime. -/
def fixSyms : List String := rcNames ++ (rtNames ++ ("pg_apply_1" :: auxNamesB))

theorem fixSyms_ok : fixSyms.all (fun s => !rtSym s && !"._clo".toList.isSuffixOf s.toList) = true := by decide +kernel

theorem rtSym_fix {s : String} (h : rtSym s = true) : s ∉ fixSyms := fun hs => by
  have := List.all_eq_true.1 fixSyms_ok s hs
  simp [h] at this

theorem clo_fix (s : String) : s ++ "._clo" ∉ fixSyms := fun hs => by
  have := List.all_eq_true.1 fixSyms_ok _ hs
  have h : "._clo".toList.isSuffixOf (s ++ "._clo").toList = true := by
    rw [String.toList_append, List.isSuffixOf_iff_suffix]; exact List.suffix_append _ _
  rw [h] at this; simp at this

/-- The builtins have no reserved symbol. -/
theorem prims_ok : natPrimsC.all (fun f => !"_rcb_re".toList.isPrefixOf (mangleL (nameL f))) = true := by
  decide +kernel

theorem prim_rt {f : Name} (h : f ∈ natPrimsC) : rtSym (sy f) = false := by
  unfold rtSym
  rw [sy_toList]
  simpa using List.all_eq_true.1 prims_ok f h

theorem pre_split : ∀ {p a b : List Char}, '.' ∉ p → p <+: a ++ '.' :: b → p <+: a
  | [], _, _, _, _ => List.nil_prefix
  | c :: p, [], b, h, hp => by
    rw [List.nil_append, List.cons_prefix_cons] at hp
    exact absurd (List.mem_cons.2 (.inl hp.1.symm)) h
  | c :: p, d :: a, b, h, hp => by
    rw [List.cons_append, List.cons_prefix_cons] at hp
    exact List.cons_prefix_cons.2 ⟨hp.1, pre_split (fun h1 => h (List.mem_cons_of_mem _ h1)) hp.2⟩

/-- The symbol of a companion is reserved only if that of its function is. -/
theorem rtSym_clo {s : String} (h : rtSym (s ++ "._clo") = true) : rtSym s = true := by
  unfold rtSym at h ⊢
  rw [String.toList_append, List.isPrefixOf_iff_prefix] at h
  exact List.isPrefixOf_iff_prefix.2 (pre_split (b := "_clo".toList) (by decide) h)

end PureVeir.Proof.RcMain.Gate
