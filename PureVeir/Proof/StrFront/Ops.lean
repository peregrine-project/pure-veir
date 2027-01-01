module

public import PureVeir.Proof.StrFront.Lang
public import PureVeir.Proof.StrFront.Utf8B
import all PureVeir.Compiler.StrSrc
import all PureVeir.Semantics.Builtins
import all Lean.Compiler.LCNF.Basic

/-!
# The added functions meet Lean's definitions

`FnsS Q`: the program `Q` has the builtins on numbers and byte arrays and the functions `strFns`. For each function of
`strOps` and each operation on words there is a theorem on its call, with the functions on lists of `Utf8.lean` as results.
-/

@[expose] public section

namespace PureVeir.Proof.StrFront

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain

/-- The builtins that the added functions use. -/
def baseNs : List Name :=
  [``Nat.decEq, ``Nat.decLt, ``Nat.decLe, ``Nat.beq, ``Nat.blt, ``Nat.ble, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod,
   ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight, ``ByteArray.size, ``ByteArray.get!, ``ByteArray.set!,
   ``ByteArray.push, ``ByteArray.emptyWithCapacity, ``ByteArray.append, ``ByteArray.extract, ``ByteArray.decEq]

variable [BRep]

/-- The builtins of `baseNs`: the operations on byte arrays are on the values of `BRep`. -/
def baseP (f : Name) : Option (Nat × (List IVal → Option IVal)) := (bytSem rdB mkB f).orElse fun _ => impurePrims false f

/-- What the added functions need of the program. -/
structure FnsS (Q : IProg) : Prop where
  base : ∀ f ∈ baseNs, Q.decl? f = none ∧ Q.prim? f = baseP f
  fns : ∀ e ∈ strFns, Q.decl? e.1 = some (bdDecl e.1 e.2.1 e.2.2)

variable {Q : IProg}

/-! ## The builtins -/

/-- The value is a byte array with the bytes `bs`. -/
abbrev By (v : IVal) (bs : List Nat) : Prop := rdB v = some bs

theorem by_mkB (bs : List Nat) : By (mkB bs) bs := BRep.rd_mk bs

/-- The result of a comparison of `natPrims` is a number. -/
theorem nat_bool (b : Bool) : ofMono? ((fun | .ctor ``Decidable.intro [_, b, _] => b | v => v : Val → Val) (boolV b)) = some (boolI b) := by
  cases b <;> simp [boolV, ofMono?, boolI]

theorem FnsS.b (h : FnsS Q) {f : Name} (hf : f ∈ baseNs) {ar : Nat} {g : List IVal → Option IVal} {vs : List IVal} {w : IVal}
    (hp : baseP f = some (ar, g)) (hl : ar = vs.length) (hg : g vs = some w) : Call Q f vs w :=
  .prim (h.base f hf).1 ((h.base f hf).2.trans hp) hl hg

section
variable (hQ : FnsS Q)
include hQ

theorem c_add (a b : Nat) : Call Q ``Nat.add [.num a, .num b] (.num (a + b)) := hQ.b (by simp [baseNs]) rfl rfl rfl
theorem c_sub (a b : Nat) : Call Q ``Nat.sub [.num a, .num b] (.num (a - b)) := hQ.b (by simp [baseNs]) rfl rfl rfl
theorem c_mul (a b : Nat) : Call Q ``Nat.mul [.num a, .num b] (.num (a * b)) := hQ.b (by simp [baseNs]) rfl rfl rfl
theorem c_div (a b : Nat) : Call Q ``Nat.div [.num a, .num b] (.num (a / b)) := hQ.b (by simp [baseNs]) rfl rfl rfl
theorem c_mod (a b : Nat) : Call Q ``Nat.mod [.num a, .num b] (.num (a % b)) := hQ.b (by simp [baseNs]) rfl rfl rfl
theorem c_land (a b : Nat) : Call Q ``Nat.land [.num a, .num b] (.num (a &&& b)) := hQ.b (by simp [baseNs]) rfl rfl rfl
theorem c_lor (a b : Nat) : Call Q ``Nat.lor [.num a, .num b] (.num (a ||| b)) := hQ.b (by simp [baseNs]) rfl rfl rfl
theorem c_xor (a b : Nat) : Call Q ``Nat.xor [.num a, .num b] (.num (a ^^^ b)) := hQ.b (by simp [baseNs]) rfl rfl rfl
theorem c_shl (a b : Nat) : Call Q ``Nat.shiftLeft [.num a, .num b] (.num (a <<< b)) := hQ.b (by simp [baseNs]) rfl rfl rfl
theorem c_shr (a b : Nat) : Call Q ``Nat.shiftRight [.num a, .num b] (.num (a >>> b)) := hQ.b (by simp [baseNs]) rfl rfl rfl

theorem c_decEq (a b : Nat) : Call Q ``Nat.decEq [.num a, .num b] (boolI (decide (a = b))) :=
  hQ.b (by simp [baseNs]) rfl rfl (ArrFront.USz.dec_bool (a == b))
theorem c_decLt (a b : Nat) : Call Q ``Nat.decLt [.num a, .num b] (boolI (decide (a < b))) :=
  hQ.b (by simp [baseNs]) rfl rfl (ArrFront.USz.dec_bool (decide (a < b)))
theorem c_decLe (a b : Nat) : Call Q ``Nat.decLe [.num a, .num b] (boolI (decide (a ≤ b))) :=
  hQ.b (by simp [baseNs]) rfl rfl (ArrFront.USz.dec_bool (decide (a ≤ b)))
theorem c_beq (a b : Nat) : Call Q ``Nat.beq [.num a, .num b] (boolI (a == b)) :=
  hQ.b (by simp [baseNs]) rfl rfl (nat_bool (a == b))
theorem c_blt (a b : Nat) : Call Q ``Nat.blt [.num a, .num b] (boolI (Nat.blt a b)) :=
  hQ.b (by simp [baseNs]) rfl rfl (nat_bool (Nat.blt a b))
theorem c_ble (a b : Nat) : Call Q ``Nat.ble [.num a, .num b] (boolI (Nat.ble a b)) :=
  hQ.b (by simp [baseNs]) rfl rfl (nat_bool (Nat.ble a b))

variable {v u : IVal} {bs cs : List Nat}

theorem c_size (h : By v bs) : Call Q ``ByteArray.size [v] (.num bs.length) :=
  hQ.b (by simp [baseNs]) rfl rfl (by simp only [h, Option.map_some])
theorem c_get (h : By v bs) (i : Nat) : Call Q ``ByteArray.get! [v, .num i] (.num (atN bs i)) :=
  hQ.b (by simp [baseNs]) rfl rfl (by simp only [h, Option.map_some]; rfl)
theorem c_set (h : By v bs) (i b : Nat) : Call Q ``ByteArray.set! [v, .num i, .num b] (mkB (bs.set i (b % 256))) :=
  hQ.b (by simp [baseNs]) rfl rfl (by simp only [h, Option.map_some])
theorem c_push (h : By v bs) (b : Nat) : Call Q ``ByteArray.push [v, .num b] (mkB (bs ++ [b % 256])) :=
  hQ.b (by simp [baseNs]) rfl rfl (by simp only [h, Option.map_some])
theorem c_empty (n : Nat) : Call Q ``ByteArray.emptyWithCapacity [.num n] (mkB []) := hQ.b (by simp [baseNs]) rfl rfl rfl
theorem c_append (h : By v bs) (h' : By u cs) : Call Q ``ByteArray.append [v, u] (mkB (bs ++ cs)) :=
  hQ.b (by simp [baseNs]) rfl rfl (by simp only [h, h', Option.map_some, Option.bind_some])
theorem c_extract (h : By v bs) (i j : Nat) : Call Q ``ByteArray.extract [v, .num i, .num j] (mkB (slN bs i j)) :=
  hQ.b (by simp [baseNs]) rfl rfl (by simp only [h, Option.map_some]; rfl)
theorem c_bdecEq (h : By v bs) (h' : By u cs) : Call Q ``ByteArray.decEq [v, u] (boolI (bs == cs)) :=
  hQ.b (by simp [baseNs]) rfl rfl (by simp only [h, h', Option.map_some, Option.bind_some])
end

/-! ## Derivations -/

theorem EvB.rt {vs : List IVal} {t : Tm} {w w' : IVal} (h : EvT Q vs t w') (e : w' = w) : EvB Q vs (.ret t) w := e ▸ .ret h

theorem EvB.ifp {vs : List IVal} {f : Name} {a b : Tm} {yes no : Bd} {x y w : IVal} {p : Prop} {_ : Decidable p}
    (ha : EvT Q vs a x) (hb : EvT Q vs b y) (hc : Call Q f [x, y] (boolI (decide p)))
    (h1 : p → EvB Q vs yes w) (h2 : ¬ p → EvB Q vs no w) : EvB Q vs (.ifb f a b yes no) w := by
  refine .ifb (decide p) ha hb hc ?_
  by_cases h : p
  · rw [decide_eq_true h]; exact h1 h
  · rw [decide_eq_false h]; exact h2 h

/-- A fact that a value is a byte array. -/
macro "bya" : tactic => `(tactic| first | assumption | exact by_mkB _)

/-- The value of a term, by its parts. The program is described by a hypothesis `FnsS Q`. -/
macro "evt" : tactic => `(tactic| repeat' first
  | exact EvT.v rfl
  | exact EvT.n _
  | exact c_add (by assumption) _ _ | exact c_sub (by assumption) _ _ | exact c_mul (by assumption) _ _
  | exact c_div (by assumption) _ _ | exact c_mod (by assumption) _ _ | exact c_xor (by assumption) _ _
  | exact c_land (by assumption) _ _ | exact c_lor (by assumption) _ _ | exact c_shl (by assumption) _ _
  | exact c_shr (by assumption) _ _
  | exact c_decLt (by assumption) _ _ | exact c_decLe (by assumption) _ _ | exact c_decEq (by assumption) _ _
  | exact c_size (by assumption) (by bya) | exact c_get (by assumption) (by bya) _
  | exact c_push (by assumption) (by bya) _ | exact c_empty (by assumption) _
  | exact c_append (by assumption) (by bya) (by bya) | exact c_extract (by assumption) (by bya) _ _
  | exact c_set (by assumption) (by bya) _ _
  | apply EvT.o1 | apply EvT.o2 | apply EvT.o3)

/-- A test: the two branches remain, with the condition as a hypothesis. -/
macro "ifs" : tactic => `(tactic| (apply EvB.ifp <;> first | (evt; done) | skip))
/-- A result: the equality with the wanted value remains. -/
macro "rts" : tactic => `(tactic| (apply EvB.rt; evt; try rfl))

section
variable (hQ : FnsS Q)
include hQ

/-- A call of an added function, from the value of its body. -/
theorem FnsS.f {n : Name} {ar : Nat} {b : Bd} (hm : (n, ar, b) ∈ strFns) {vs : List IVal} {w : IVal} (hl : vs.length = ar)
    (h : EvB Q vs b w) : Call Q n vs w := bd_call (hQ.fns _ hm) hl h

theorem lit_ev (vs : List IVal) (bs : List Nat) (hb : ∀ b ∈ bs, b < 256) : EvT Q vs (Bd.lit bs) (mkB bs) := by
  have key : ∀ (bs cs : List Nat) (t : Tm), (∀ b ∈ bs, b < 256) → EvT Q vs t (mkB cs) →
      EvT Q vs (bs.foldl (fun t b => Bd.push t (Bd.n b)) t) (mkB (cs ++ bs)) := by
    intro bs
    induction bs with
    | nil => intro cs t _ h; rwa [List.append_nil]
    | cons b bs ih =>
      intro cs t hb h
      have h1 := c_push hQ (by_mkB cs) b
      rw [Nat.mod_eq_of_lt (hb b (by simp))] at h1
      have := ih (cs ++ [b]) (Bd.push t (Bd.n b)) (fun x hx => hb x (by simp [hx])) (.o2 h (.n b) h1)
      rwa [List.append_assoc] at this
  exact key bs [] _ hb (.o1 (.n _) (c_empty hQ _))

variable {v u : IVal} {bs cs : List Nat}

theorem strPush_ev (h : By v bs) {c : Nat} (hc : c < 1114112) : EvB Q [v, .num c] Bd.strPush (mkB (bs ++ encN c)) := by
  unfold Bd.strPush encN
  ifs
  · intro h1; rw [ite_eq_left h1]; rts
    rw [Nat.mod_eq_of_lt (by omega)]
  · intro h1; rw [ite_eq_right h1]
    ifs
    · intro h2; rw [ite_eq_left h2]; rts
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), List.append_assoc]; rfl
    · intro h2; rw [ite_eq_right h2]
      ifs
      · intro h3; rw [ite_eq_left h3]; rts
        rw [Nat.mod_eq_of_lt (a := 224 + _) (by omega), Nat.mod_eq_of_lt (a := 128 + _) (by omega),
          Nat.mod_eq_of_lt (a := 128 + _) (by omega), List.append_assoc, List.append_assoc]; rfl
      · intro h3; rw [ite_eq_right h3]; rts
        rw [Nat.mod_eq_of_lt (a := 240 + _) (by omega), Nat.mod_eq_of_lt (a := 128 + c / 4096 % 64) (by omega),
          Nat.mod_eq_of_lt (a := 128 + c / 64 % 64) (by omega), Nat.mod_eq_of_lt (a := 128 + c % 64) (by omega),
          List.append_assoc, List.append_assoc, List.append_assoc]; rfl

theorem c_strPush (h : By v bs) {c : Nat} (hc : c < 1114112) :
    Call Q (strN ``String.push) [v, .num c] (mkB (bs ++ encN c)) :=
  hQ.f (b := Bd.strPush) (ar := 2) (by simp [strFns, strOps]) rfl (strPush_ev hQ h hc)

/-- `getN` and `widN` for the two numbers of parameters. -/
theorem strGet_ev (h : By v bs) (p : Nat) (xs : List IVal) :
    EvB Q ([v, .num p] ++ xs) (Bd.strGet (xs.length + 2)) (.num (getN bs p)) := by
  have hl : ∀ x, ([v, .num p] ++ xs ++ [x])[xs.length + 2]? = some x := fun x => by simp
  have e : ∀ x, EvT Q ([v, .num p] ++ xs ++ [x]) (.v (xs.length + 2)) x := fun x => .v (hl x)
  unfold Bd.strGet getN
  ifs
  · intro h1; rw [ite_eq_left h1]
    refine .lt (x := .num (atN bs p)) (by evt) ?_
    refine .ifp (e _) (by evt) (c_decLt hQ _ _) (fun h2 => ?_) fun h2 => ?_
    · rw [ite_eq_left h2]; exact .ret (e _)
    rw [ite_eq_right h2]
    refine .ifp (e _) (by evt) (c_decLt hQ _ _) (fun h2 => ?_) fun h2 => ?_
    · rw [ite_eq_left h2]; rts
    rw [ite_eq_right h2]
    have low : ∀ i, EvT Q ([v, .num p] ++ xs ++ [.num (atN bs p)]) (Bd.low i) (.num (atN bs (p + i) % 64)) := fun i => by
      unfold Bd.low; evt
    have fst : ∀ k, EvT Q ([v, .num p] ++ xs ++ [.num (atN bs p)]) (Bd.mod (.v (xs.length + 2)) (.n k)) (.num (atN bs p % k)) :=
      fun k => .o2 (e _) (.n k) (c_mod hQ _ _)
    have nxt : ∀ {t t' : Tm} {a b : Nat}, EvT Q ([v, .num p] ++ xs ++ [.num (atN bs p)]) t (.num a) →
        EvT Q ([v, .num p] ++ xs ++ [.num (atN bs p)]) t' (.num b) →
        EvT Q ([v, .num p] ++ xs ++ [.num (atN bs p)]) (Bd.add (Bd.mul t (.n 64)) t') (.num (a * 64 + b)) :=
      fun h h' => .o2 (.o2 h (.n 64) (c_mul hQ _ _)) h' (c_add hQ _ _)
    refine .ifp (e _) (by evt) (c_decLt hQ _ _) (fun h2 => ?_) fun h2 => ?_
    · rw [ite_eq_left h2]; exact .ret (nxt (fst _) (low _))
    rw [ite_eq_right h2]
    refine .ifp (e _) (by evt) (c_decLt hQ _ _) (fun h2 => ?_) fun h2 => ?_
    · rw [ite_eq_left h2]; exact .ret (nxt (nxt (fst _) (low _)) (low _))
    rw [ite_eq_right h2]; exact .ret (nxt (nxt (nxt (fst _) (low _)) (low _)) (low _))
  · intro h1; rw [ite_eq_right h1]; rts

theorem strNext_ev (h : By v bs) (p : Nat) (xs : List IVal) :
    EvB Q ([v, .num p] ++ xs) (Bd.strNext (xs.length + 2)) (.num (p + widN bs p)) := by
  have hl : ∀ x, ([v, .num p] ++ xs ++ [x])[xs.length + 2]? = some x := fun x => by simp
  have e : ∀ x, EvT Q ([v, .num p] ++ xs ++ [x]) (.v (xs.length + 2)) x := fun x => .v (hl x)
  unfold Bd.strNext widN
  ifs
  · intro h1; rw [ite_eq_left h1]
    refine .lt (x := .num (atN bs p)) (by evt) ?_
    refine .ifp (e _) (by evt) (c_decLt hQ _ _) (fun h2 => ?_) fun h2 => ?_
    · rw [ite_eq_left h2]; rts
    rw [ite_eq_right h2]
    refine .ifp (e _) (by evt) (c_decLt hQ _ _) (fun h2 => ?_) fun h2 => ?_
    · rw [ite_eq_left h2]; rts
    rw [ite_eq_right h2]
    refine .ifp (e _) (by evt) (c_decLt hQ _ _) (fun h2 => ?_) fun h2 => ?_
    · rw [ite_eq_left h2]; rts
    rw [ite_eq_right h2]; rts
  · intro h1; rw [ite_eq_right h1]; rts

theorem strAtEnd_ev (h : By v bs) (p : Nat) : EvB Q [v, .num p] Bd.strAtEnd (boolI (decide (bs.length ≤ p))) := by
  unfold Bd.strAtEnd
  ifs
  · intro h1; rw [decide_eq_true h1]; rts
  · intro h1; rw [decide_eq_false h1]; rts

theorem strExtract_ev (h : By v bs) (b e : Nat) : EvB Q [v, .num b, .num e] Bd.strExtract (mkB (exN bs b e)) := by
  unfold Bd.strExtract exN
  have l0 : ∀ vs, EvT Q vs (Bd.lit []) (mkB []) := fun vs => lit_ev hQ vs [] (by simp)
  ifs
  · intro h1; rw [ite_eq_left h1]; exact .ret (l0 _)
  · intro h1; rw [ite_eq_right h1]
    ifs
    · intro h2; rw [ite_eq_left h2]; exact .ret (l0 _)
    · intro h2; rw [ite_eq_right h2]
      ifs
      · intro h3; rw [ite_eq_left h3]; rts
      · intro h3; rw [ite_eq_right h3]; rts

/-! ### Loops -/

omit hQ in
theorem drop_at {i : Nat} (h : i < bs.length) : bs.drop i = atN bs i :: bs.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons h, atN, List.getElem?_eq_getElem h]; rfl

theorem c_lenLoop (h : By v bs) : ∀ (k i r : Nat), bs.length - i = k →
    Call Q lenLoopN [v, .num i, .num r] (.num (r + lenN (bs.drop i)))
  | 0, i, r, hk => by
    refine hQ.f (b := Bd.lenLoop) (ar := 3) (by simp [strFns, loopFns]) rfl ?_
    unfold Bd.lenLoop
    ifs
    · intro h1; omega
    · intro h1; rw [List.drop_of_length_le (by omega)]; rts
  | k + 1, i, r, hk => by
    refine hQ.f (b := Bd.lenLoop) (ar := 3) (by simp [strFns, loopFns]) rfl ?_
    unfold Bd.lenLoop
    ifs
    · intro h1
      rw [drop_at h1]
      ifs
      · intro h2
        have ih := c_lenLoop h k (i + 1) r (by omega)
        rw [show lenN (atN bs i :: bs.drop (i + 1)) = lenN (bs.drop (i + 1)) by simp [lenN, h2]]
        exact .ret (.o3 (.v rfl) (by evt) (.v rfl) ih)
      · intro h2
        have ih := c_lenLoop h k (i + 1) (r + 1) (by omega)
        rw [show r + lenN (atN bs i :: bs.drop (i + 1)) = r + 1 + lenN (bs.drop (i + 1)) by
          simp [lenN, h2]; omega]
        exact .ret (.o3 (.v rfl) (by evt) (by evt) ih)
    · intro h1; omega

theorem strLen_ev (h : By v bs) : EvB Q [v] Bd.strLen (.num (lenN bs)) := by
  have := c_lenLoop hQ h _ 0 0 rfl
  rw [Nat.zero_add, List.drop_zero] at this
  exact .ret (.o3 (.v rfl) (.n 0) (.n 0) this)

omit hQ in
theorem ofNat_toNat {c : Nat} (h : c.isValidChar) : (Char.ofNat c).toNat = c := by
  rw [Char.ofNat, dite_eq_left h]; rfl

omit hQ in
theorem chars_nil {l : IVal} (h : charsOfI? l = some []) : ∃ i sc, l = .ctor i [] sc ∧ i.cidx = 0 := by
  unfold charsOfI? at h
  split at h
  · split at h
    · rename_i hi; exact ⟨_, _, rfl, hi.2⟩
    · cases h
  · split at h
    · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h; cases h
    · cases h
  · cases h

omit hQ in
theorem chars_cons {l : IVal} {d : Char} {ds : List Char} (h : charsOfI? l = some (d :: ds)) :
    ∃ i sc c l', l = .ctor i [.num c, l'] sc ∧ i.cidx = 1 ∧ c < 1114112 ∧ d.toNat = c ∧ charsOfI? l' = some ds := by
  unfold charsOfI? at h
  split at h
  · split at h <;> cases h
  · split at h
    · rename_i hi
      obtain ⟨ds', h1, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      have := ofNat_toNat hi.2.2
      exact ⟨_, _, _, _, rfl, hi.2.1, by have := char_lt (Char.ofNat ‹Nat›); omega, this, h1⟩
    · cases h
  · cases h

theorem c_ofListLoop : ∀ (ds : List Char) (l u : IVal) (cs : List Nat), charsOfI? l = some ds → By u cs → u = mkB cs →
    Call Q ofListLoopN [l, u] (mkB (cs ++ flat ds))
  | [], l, u, cs, hl, hu, e => by
    obtain ⟨i, sc, rfl, hi⟩ := chars_nil hl
    refine hQ.f (b := Bd.ofListLoop) (ar := 2) (by simp [strFns, loopFns]) rfl ?_
    refine .nil (.v rfl) hi (.rt (.v rfl) ?_)
    rw [e]; simp [flat]
  | d :: ds, l, u, cs, hl, hu, e => by
    obtain ⟨i, sc, c, l', rfl, hi, hc, rfl, hl'⟩ := chars_cons hl
    refine hQ.f (b := Bd.ofListLoop) (ar := 2) (by simp [strFns, loopFns]) rfl ?_
    refine .cons (.v rfl) hi (.ret ?_)
    have ih := c_ofListLoop ds l' _ _ hl' (by_mkB (cs ++ encN d.toNat)) rfl
    rw [List.append_assoc, ← flat_cons] at ih
    exact .o2 (.v rfl) (.o2 (.v rfl) (.v rfl) (c_strPush hQ hu hc)) ih

theorem strOfList_ev {l : IVal} {ds : List Char} (h : charsOfI? l = some ds) : EvB Q [l] Bd.strOfList (mkB (flat ds)) :=
  .ret (.o2 (.v rfl) (lit_ev hQ _ [] (by simp)) (c_ofListLoop hQ ds l _ [] h (by_mkB _) rfl))

theorem c_natRepr (n : Nat) : Call Q (strN ``Nat.repr) [.num n] (mkB (bytesS (Nat.repr n))) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    refine hQ.f (b := Bd.natRepr) (ar := 1) (by simp [strFns, strOps]) rfl ?_
    unfold Bd.natRepr
    ifs
    · intro h
      refine .rt (.o2 (lit_ev hQ _ [] (by simp)) (by evt) (c_push hQ (by_mkB _) _)) ?_
      rw [repr_small h, Nat.mod_eq_of_lt (by omega)]; rfl
    · intro h
      refine .rt (.o2 (.o1 (by evt) (ih (n / 10) (by omega))) (by evt) (c_push hQ (by_mkB _) _)) ?_
      rw [repr_step (n := n) (by omega), Nat.mod_eq_of_lt (a := 48 + _) (by omega)]

theorem c_ltLoop (h : By v bs) (h' : By u cs) : ∀ (k i : Nat), cs.length - i = k →
    Call Q ltLoopN [v, u, .num i] (boolI (decide (bs.drop i < cs.drop i))) := by
  intro k
  induction k with
  | zero =>
    intro i hk
    refine hQ.f (b := Bd.ltLoop) (ar := 3) (by simp [strFns, loopFns]) rfl ?_
    unfold Bd.ltLoop
    ifs
    · intro h1; omega
    · intro h1
      rw [List.drop_of_length_le (l := cs) (by omega), decide_eq_false (by simp)]; rts
  | succ k ih =>
    intro i hk
    refine hQ.f (b := Bd.ltLoop) (ar := 3) (by simp [strFns, loopFns]) rfl ?_
    unfold Bd.ltLoop
    ifs
    · intro h1
      rw [drop_at h1]
      ifs
      · intro h2
        rw [drop_at h2]
        ifs
        · intro h3
          rw [decide_eq_true (List.cons_lt_cons_iff.2 (.inl h3))]; rts
        · intro h3
          ifs
          · intro h4
            rw [decide_eq_false fun h => by rcases List.cons_lt_cons_iff.1 h with h | h <;> omega]; rts
          · intro h4
            have e : (atN bs i :: bs.drop (i + 1) < atN cs i :: cs.drop (i + 1)) ↔ bs.drop (i + 1) < cs.drop (i + 1) := by
              rw [List.cons_lt_cons_iff]
              exact ⟨fun h => h.elim (fun h => absurd h h3) (·.2), fun h => .inr ⟨by omega, h⟩⟩
            rw [decide_eq_decide.2 e]
            exact .ret (.o3 (.v rfl) (.v rfl) (by evt) (ih (i + 1) (by omega)))
      · intro h2
        rw [List.drop_of_length_le (l := bs) (by omega), decide_eq_true (List.nil_lt_cons _ _)]; rts
    · intro h1; omega

theorem strLt_ev (h : By v bs) (h' : By u cs) : EvB Q [v, u] Bd.strLt (boolI (decide (bs < cs))) := by
  have := c_ltLoop hQ h h' _ 0 rfl
  rw [List.drop_zero, List.drop_zero] at this
  exact .ret (.o3 (.v rfl) (.v rfl) (.n 0) this)

theorem copySlice_ev (h : By v bs) (h' : By u cs) (i j n : Nat) (x : IVal) :
    EvB Q [v, .num i, u, .num j, .num n, x] Bd.copySlice (mkB (copyN bs i cs j n)) := by
  unfold Bd.copySlice Bd.copySlice.join
  refine .lt (x := .num (bs.length - i)) (by evt) ?_
  have e : ∀ m, m = min n (bs.length - i) → slN cs 0 j ++ slN bs i (i + n) ++ slN cs (j + m) cs.length = copyN bs i cs j n := by
    rintro m rfl
    simp only [slN, copyN, List.drop_zero, Nat.sub_zero, Nat.add_sub_cancel_left]
    rw [List.take_of_length_le (l := cs.drop _) (by simp)]
  ifs
  · intro h1; rts; rw [e n (by omega)]
  · intro h1; rts; rw [e _ (by omega)]

theorem bget_ev (h : By v bs) {i : Nat} {w : IVal} (hw : bs[i]?.map .num = some w) (x : IVal) :
    EvB Q [v, .num i, x] (.ret (Bd.byte (.v 0) (.v 1))) w := by
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hw
  rts
  rw [atN, hb]; rfl

theorem bset_ev (h : By v bs) (i b : Nat) (x : IVal) :
    EvB Q [v, .num i, .num b, x] (.ret (.o3 ``ByteArray.set! (.v 0) (.v 1) (.v 2))) (mkB (bs.set i (b % 256))) := by
  rts

theorem posSet_ev (h : By v bs) {p c : Nat} (hp : p < bs.length) (hc : c < 1114112) (x : IVal) :
    EvB Q [v, .num p, .num c, x] Bd.posSet (mkB (setN bs p c)) := by
  have slow : EvB Q [v, .num p, .num c, x] (.ret Bd.posSet.slow) (mkB (setN bs p c)) := by
    have h1 : Call Q (strN ``String.Pos.Raw.next) [v, .num p] (.num (p + widN bs p)) :=
      hQ.f (b := Bd.strNext 2) (ar := 2) (by simp [strFns, strOps]) rfl (strNext_ev hQ h p [])
    unfold Bd.posSet.slow
    refine .rt (.o2 (.o2 (by evt) (.v rfl) (c_strPush hQ (by_mkB _) hc)) (.o3 (.v rfl) (.o2 (.v rfl) (.v rfl) h1) (by evt)
      (c_extract hQ h _ _)) (c_append hQ (by_mkB _) (by_mkB _))) ?_
    rw [setN]
    congr 2
    rw [slN, List.take_of_length_le (by simp)]
  unfold Bd.posSet
  ifs
  · intro h1
    ifs
    · intro h2
      refine .rt (.o3 (.v rfl) (.v rfl) (.v rfl) (c_set hQ h _ _)) ?_
      rw [Nat.mod_eq_of_lt (by omega), set_one hp, setN, encN, ite_eq_left h1, widN, ite_eq_left hp, ite_eq_left (by omega)]
    · intro _; exact slow
  · intro _; exact slow

theorem memcmp_ev (h : By v bs) (h' : By u cs) (a b n : Nat) (x y : IVal) : EvB Q [v, u, .num a, .num b, .num n, x, y] Bd.memcmp
    (boolI (slN bs a (a + n) == slN cs b (b + n))) :=
  .ret (.o2 (.o3 (.v rfl) (.v rfl) (by evt) (c_extract hQ h _ _)) (.o3 (.v rfl) (.v rfl) (by evt) (c_extract hQ h' _ _))
    (c_bdecEq hQ (by_mkB _) (by_mkB _)))

theorem strCompare_ev (h : By v bs) (h' : By u cs) : EvB Q [v, u] Bd.strCompare
    (.num (match (if bs < cs then .lt else if cs < bs then .gt else .eq : Ordering) with | .lt => 0 | .eq => 1 | .gt => 2)) := by
  have hm : (strN ``String.decidableLT, 2, Bd.strLt) ∈ strFns := by simp [strFns, strOps]
  have h1 := hQ.f hm (vs := [v, u]) rfl (strLt_ev hQ h h')
  have h2 := hQ.f hm (vs := [u, v]) rfl (strLt_ev hQ h' h)
  have one : ∀ (p : Prop) [Decidable p], ((if decide p = true then 1 else 0) = 1) ↔ p := fun p _ => by
    by_cases h : p <;> simp [h]
  unfold Bd.strCompare
  refine .ifp (.o2 (.v rfl) (.v rfl) h1) (.n _) (c_decEq hQ _ _) (fun k => ?_) fun k => ?_
  · rw [ite_eq_left ((one _).1 k)]; exact .ret (.n _)
  · rw [ite_eq_right fun k' => k ((one _).2 k')]
    refine .ifp (.o2 (.v rfl) (.v rfl) h2) (.n _) (c_decEq hQ _ _) (fun k => ?_) fun k => ?_
    · rw [ite_eq_left ((one _).1 k)]; exact .ret (.n _)
    · rw [ite_eq_right fun k' => k ((one _).2 k')]; exact .ret (.n _)

omit hQ in
/-- A comparison as a number. -/
theorem box_ev {f : Name} {x y : IVal} {c : Bool} (h : Call Q f [x, y] (boolI c)) : EvB Q [x, y] (Bd.box f) (boolI c) := by
  refine .ifb c (.v rfl) (.v rfl) h ?_
  cases c <;> exact .ret (.n _)

/-! ### Words -/

theorem pw_ev {w : Nat} (hw : 2 ≤ w) (vs : List IVal) : EvT Q vs (Bd.pw w) (.num (2 ^ w)) := by
  unfold Bd.pw
  split
  · exact .n _
  · have : 2 ^ w = 2 ^ (w - 2) * 4 := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add, Nat.sub_add_cancel hw]
    rw [this]; exact .o2 (.n _) (.n _) (c_mul hQ _ _)

/-! ### The hash -/

theorem mul_ev {vs : List IVal} {t : Tm} {x : Nat} (h : EvT Q vs t (.num x)) : EvT Q vs (Bd.mulT t) (.num (hMul x)) :=
  .o2 (.o2 h (.o2 (.o2 (.n _) (.n _) (c_mul hQ _ _)) (.n _) (c_add hQ _ _)) (c_mul hQ _ _)) (pw_ev hQ (by omega) vs) (c_mod hQ _ _)

theorem sh_ev {vs : List IVal} {i x : Nat} (h : vs[i]? = some (.num x)) : EvT Q vs (Bd.shT i) (.num (hShr x)) :=
  .o2 (.v h) (.o2 (.v h) (.n _) (c_shr hQ _ _)) (c_xor hQ _ _)

theorem word8_ev (h : By v bs) (i : Nat) (vs : List IVal) : EvT Q (v :: .num i :: vs) Bd.wordT (.num (hWord bs i)) := by
  have b0 : EvT Q (v :: .num i :: vs) (Bd.byte (.v 0) (.v 1)) (.num (atN bs i)) := .o2 (.v rfl) (.v rfl) (c_get hQ h _)
  have b : ∀ j, EvT Q (v :: .num i :: vs) (Bd.byte (.v 0) (Bd.add (.v 1) (.n j))) (.num (atN bs (i + j))) := fun j =>
    .o2 (.v rfl) (.o2 (.v rfl) (.n j) (c_add hQ _ _)) (c_get hQ h _)
  have s : ∀ {a t : Tm} {x y : Nat}, EvT Q (v :: .num i :: vs) a (.num x) → EvT Q (v :: .num i :: vs) t (.num y) →
      EvT Q (v :: .num i :: vs) (Bd.add a (Bd.mul (.n 256) t)) (.num (x + 256 * y)) := fun h1 h2 =>
    .o2 h1 (.o2 (.n _) h2 (c_mul hQ _ _)) (c_add hQ _ _)
  exact s b0 (s (b 1) (s (b 2) (s (b 3) (s (b 4) (s (b 5) (s (b 6) (b 7)))))))

theorem c_hashFin (x : Nat) : Call Q hashFinN [.num x] (.num (hShr (hMul (hShr x)))) :=
  hQ.f (b := Bd.hashFin) (ar := 1) (by simp [strFns, loopFns]) rfl (.lt (mul_ev hQ (sh_ev hQ rfl)) (.ret (sh_ev hQ rfl)))

theorem c_hashLoop (h : By v bs) : ∀ (k j r : Nat), bs.length / 8 - j = k → j ≤ bs.length / 8 →
    Call Q hashLoopN [v, .num (8 * j), .num r] (.num (hRest bs (bs.length / 8 * 8) ((List.range' j k).foldl (hStep bs) r))) := by
  intro k
  induction k with
  | zero =>
    intro j r hk hj
    refine hQ.f (b := Bd.hashLoop) (ar := 3) (by simp [strFns, loopFns]) rfl ?_
    unfold Bd.hashLoop
    ifs
    · intro h1; omega
    · intro _
      obtain rfl : j = bs.length / 8 := by omega
      rw [Nat.mul_comm 8]
      ifs
      · intro h1
        rw [hRest, ite_eq_left h1]; exact .ret (.o1 (.v rfl) (c_hashFin hQ _))
      · intro h1
        rw [hRest, ite_eq_right h1]
        exact .ret (.o1 (mul_ev hQ (.o2 (.v rfl) (word8_ev hQ h _ _) (c_xor hQ _ _))) (c_hashFin hQ _))
  | succ k ih =>
    intro j r hk hj
    refine hQ.f (b := Bd.hashLoop) (ar := 3) (by simp [strFns, loopFns]) rfl ?_
    unfold Bd.hashLoop
    ifs
    · intro _
      rw [List.range'_succ, List.foldl_cons]
      exact .lt (mul_ev hQ (word8_ev hQ h _ _)) (.lt (mul_ev hQ (sh_ev hQ rfl)) (.ret (.o3 (.v rfl) (by evt)
        (mul_ev hQ (.o2 (.v rfl) (.v rfl) (c_xor hQ _ _))) (ih (j + 1) _ (by omega) (by omega)))))
    · intro h1; omega

theorem strHash_ev (h : By v bs) : EvB Q [v] Bd.strHash (.num (hashB bs)) :=
  .ret (.o3 (.v rfl) (.n 0) (.o2 (.n 11) (mul_ev hQ (.o1 (.v rfl) (c_size hQ h))) (c_xor hQ _ _))
    (c_hashLoop hQ h _ 0 _ (Nat.sub_zero _) (Nat.zero_le _)))

theorem wrap_ev {w x : Nat} {t : Tm} {vs : List IVal} (hw : 2 ≤ w) (h : EvT Q vs t (.num x)) :
    EvB Q vs (Bd.wrap w vs.length t) (.num (x % 2 ^ w)) := by
  unfold Bd.wrap
  split
  · exact .ret (.o2 h (pw_ev hQ hw _) (c_mod hQ _ _))
  · have e : EvT Q (vs ++ [.num x]) (.v vs.length) (.num x) := .v (by simp)
    refine .lt h (.ifp e (.n _) (c_decLt hQ _ _) (fun h1 => ?_) fun _ => ?_)
    · rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)))]; exact .ret e
    · exact .ret (.o2 e (pw_ev hQ hw _) (c_mod hQ _ _))

/-- **The operations on words**: each has the meaning that the builtins of the source have. -/
theorem word_ev {ty : Name} {w : Nat} (hw : 2 ≤ w) : ∀ e ∈ wordOps w, ∃ p, Mono.uintOp ty w e.1 = some p ∧ p.1 = e.2.1 ∧
    ∀ vs r, (ofMono p).2 vs = some r → (∃ ns : List Nat, vs = ns.map .num) ∧ (∃ n, r = .num n) ∧ EvB Q vs e.2.2 r := by
  have h2 : ∀ {f : Nat → Nat → Nat} {t : Tm}, (∀ a b, EvT Q [.num a, .num b] t (.num (f a b))) → ∀ vs r,
      (ofMono (Mono.u2 w f)).2 vs = some r →
      (∃ ns : List Nat, vs = ns.map .num) ∧ (∃ n, r = .num n) ∧ EvB Q vs (Bd.wrap w 2 t) r := by
    intro f t ht vs r h
    obtain ⟨a, b, rfl, rfl⟩ := ArrFront.USz.u2_inv h
    exact ⟨⟨[a, b], rfl⟩, ⟨_, rfl⟩, wrap_ev hQ hw (ht a b)⟩
  have h1 : ∀ {w' : Nat}, 2 ≤ w' → ∀ vs r, (ofMono (Mono.u1 w' id)).2 vs = some r →
      (∃ ns : List Nat, vs = ns.map .num) ∧ (∃ n, r = .num n) ∧ EvB Q vs (Bd.wrap w' 1 (.v 0)) r := by
    intro w' hw' vs r h
    obtain ⟨a, rfl, rfl⟩ := ArrFront.USz.u1_inv h
    exact ⟨⟨[a], rfl⟩, ⟨_, rfl⟩, wrap_ev hQ hw' (vs := [.num a]) (.v rfl)⟩
  have hb : 2 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
  simp only [wordOps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨⟨_, rfl, rfl, h2 fun a b => ?_⟩, ⟨_, rfl, rfl, h2 fun a b => ?_⟩, ⟨_, rfl, rfl, h2 fun a b => ?_⟩,
    ⟨_, rfl, rfl, h2 fun a b => ?_⟩, ⟨_, rfl, rfl, h2 fun a b => ?_⟩, ⟨_, rfl, rfl, h2 fun a b => ?_⟩,
    ⟨_, rfl, rfl, h2 fun a b => ?_⟩, ⟨_, rfl, rfl, h2 fun a b => ?_⟩, ⟨_, rfl, rfl, h2 fun a b => ?_⟩,
    ⟨_, rfl, rfl, h2 fun a b => ?_⟩, ⟨_, rfl, rfl, h1 hw⟩, ⟨_, rfl, rfl, h1 hw⟩, ⟨_, rfl, rfl, h1 (by omega)⟩,
    ⟨_, rfl, rfl, h1 (by omega)⟩, ⟨_, rfl, rfl, h1 (by omega)⟩, ⟨_, rfl, rfl, h1 hb⟩⟩
  case refine_2 => exact .o2 (.v rfl) (.o2 (pw_ev hQ hw _) (.v rfl) (c_sub hQ _ _)) (c_add hQ _ _)
  all_goals evt

end
end PureVeir.Proof.StrFront
