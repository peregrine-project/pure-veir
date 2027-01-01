module

public import PureVeir.Proof.Prim.Table

/-!
# Entries given by a Lean function: words and word arrays

* `Repr`: a Lean type with its representation: the λpure value of an element and the representation
  `RTy` of that value. `natR`, `u64R` (an unboxed `UInt64`), `wordsR nm n` (`n` words in one object),
  `fieldsR nm n` (`n` numbers in one object, today's layout of a structure of words).
* `funEntry g s ps q f`: the entry of the Lean function `f` with arguments at `ps` and result at `q`,
  linked at the symbol `s`. Its meaning `semOf` is `f` between the representations, and is undefined on
  values that represent no argument. `funContract` states the contract with `f` itself, without λpure
  values; `linkContract_of_fun` gives the contract of the entry from it.
* `robj_words`: an object that represents `n` words is a header and `n` consecutive words from offset 8,
  the flat buffer that a kernel reads. No new clause of the value relation is needed.
* `mixE`, `permE`, `fieldE`: a word operation, a permutation of 25 words (Keccak-f), a multiplication on
  4 words.
* `FlatKernel`: the contract of a kernel on flat buffers, as `LinkedKernel` of catcrypt-compiler can give
  it; the glue between it and `funContract` (allocation of the result) is not proved here.
-/

@[expose] public section

namespace PureVeir.Proof.Prim

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## Representations -/

/-- A Lean type with its representation. -/
structure Repr where
  α : Type
  rt : RTy
  val : α → IVal
  inj : ∀ a b, val a = val b → a = b

open Classical in
/-- The element that a λpure value represents. -/
noncomputable def Repr.dec (r : Repr) (v : IVal) : Option r.α :=
  if h : ∃ a, r.val a = v then some h.choose else none

theorem Repr.dec_val (r : Repr) (a : r.α) : r.dec (r.val a) = some a := by
  have h : ∃ b, r.val b = r.val a := ⟨a, rfl⟩
  simp only [Repr.dec, h, dite_true]
  exact congrArg some (r.inj _ _ h.choose_spec)

theorem Repr.val_dec {r : Repr} {v : IVal} {a : r.α} (h : r.dec v = some a) : r.val a = v := by
  unfold Repr.dec at h
  split at h
  · rename_i hx; cases h; exact hx.choose_spec
  · cases h

/-- The tuples of arguments. -/
def Args : List Repr → Type
  | [] => Unit
  | r :: rs => r.α × Args rs

/-- The λpure values of a tuple. -/
def Args.vals : (ps : List Repr) → Args ps → List IVal
  | [], _ => []
  | r :: rs, x => r.val x.1 :: Args.vals rs x.2

/-- The tuple that a list of λpure values represents. -/
noncomputable def Args.dec : (ps : List Repr) → List IVal → Option (Args ps)
  | [], [] => some ()
  | [], _ :: _ => none
  | _ :: _, [] => none
  | r :: rs, v :: vs => (r.dec v).bind fun a => (Args.dec rs vs).map fun x => (a, x)

theorem Args.dec_vals : ∀ (ps : List Repr) (x : Args ps), Args.dec ps (Args.vals ps x) = some x
  | [], () => rfl
  | r :: rs, (a, x) => by
    simp only [Args.dec, Args.vals, Repr.dec_val, Args.dec_vals rs x]
    rfl

theorem Args.vals_dec : ∀ (ps : List Repr) (vs : List IVal) (x : Args ps),
    Args.dec ps vs = some x → Args.vals ps x = vs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [Args.dec] at h
  | _ :: _, [], _, h => by simp [Args.dec] at h
  | r :: rs, v :: vs, x, h => by
    cases ha : r.dec v with
    | none => rw [Args.dec, ha] at h; cases h
    | some a =>
      cases hy : Args.dec rs vs with
      | none => rw [Args.dec, ha, hy] at h; cases h
      | some y =>
        rw [Args.dec, ha, hy] at h
        have e : (a, y) = x := Option.some.inj h
        subst e
        show r.val a :: Args.vals rs y = _
        rw [Repr.val_dec ha, Args.vals_dec rs vs y hy]

/-! ## The entry of a Lean function -/

/-- The meaning of `f` on λpure values: undefined where a value represents no argument. -/
noncomputable def semOf (ps : List Repr) (q : Repr) (f : Args ps → q.α) (vs : List IVal) :
    Option IVal :=
  (Args.dec ps vs).map fun x => q.val (f x)

theorem semOf_vals (ps : List Repr) (q : Repr) (f : Args ps → q.α) (x : Args ps) :
    semOf ps q f (Args.vals ps x) = some (q.val (f x)) := by simp [semOf, Args.dec_vals]

/-- **The contract of linked code, stated with the Lean function**: on representations of `x` the symbol
    `s` returns a representation of `f x` and changes the memory only by allocation, or fails. -/
def funContract (s : String) (ps : List Repr) (q : Repr) (f : Args ps → q.α) (R : RtCtx)
    (E : CallOracle) : Prop :=
  ∀ (m : MemoryState) (x : Args ps) (args : List RuntimeValue),
    HeapInv m → RvListT R m (ps.map (·.rt)) (Args.vals ps x) args →
    OkOrFail (E (sym s) args.toArray m) fun r =>
      RtAlloc m r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 q.rt (q.val (f x)) rv

/-- The entry of `f` linked at `s`. -/
noncomputable def funEntry (g : Name) (s : String) (ps : List Repr) (q : Repr) (f : Args ps → q.α) :
    Entry :=
  linkedEntry g s (ps.map (·.rt)) q.rt (semOf ps q f)

/-- The contract with `f` is the contract of the entry. -/
theorem linkContract_iff_fun (g : Name) (s : String) (ps : List Repr) (q : Repr)
    (f : Args ps → q.α) (R : RtCtx) (E : CallOracle) :
    (funEntry g s ps q f).contract R E ↔ funContract s ps q f R E := by
  constructor
  · intro h m x args hi hr
    exact h m _ args _ hi hr (semOf_vals ps q f x)
  · intro h m vs args w hi hr hs
    simp only [semOf, Option.map_eq_some_iff] at hs
    obtain ⟨x, hx, rfl⟩ := hs
    have hv := Args.vals_dec ps vs x hx
    subst hv
    exact h m x args hi hr

/-- **The entry of every Lean function at every signature meets the obligations of an entry.** -/
theorem funEntry_ok (R : RtCtx) (g : Name) (s : String) (ps : List Repr) (q : Repr)
    (f : Args ps → q.α) : EntryOK R (funEntry g s ps q f) :=
  linkedEntry_ok R g s _ _ _

/-! ## Numbers and words -/

/-- `Nat`: a box or a runtime number object. -/
def natR : Repr := ⟨Nat, .obj, .num, fun _ _ h => by cases h; rfl⟩

/-- `UInt64`, unboxed. -/
def u64R : Repr := ⟨UInt64, .u 64, fun w => .num w.toNat, fun a b h => by
  injection h with h; exact UInt64.toNat_inj.mp h⟩

/-! ## Word arrays of fixed length -/

/-- The constructor of a structure whose fields are `n` fields of type `UInt64`: no object field, `8 n`
    scalar bytes. -/
def wordsInfo (nm : Name) (n : Nat) : CtorInfo :=
  { name := nm, cidx := 0, size := 0, usize := 0, ssize := 8 * n }

/-- The scalar fields of the words `ws` from the index `j`: the word `j` has key `8 j`. -/
def wordFields : Nat → List UInt64 → List (Nat × Nat)
  | _, [] => []
  | j, w :: ws => (8 * j, w.toNat) :: wordFields (j + 1) ws

theorem wordFields_inj : ∀ (ws ws' : List UInt64) (j : Nat), wordFields j ws = wordFields j ws' → ws = ws'
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [wordFields] at h
  | _ :: _, [], _, h => by simp [wordFields] at h
  | w :: ws, w' :: ws', j, h => by
    simp only [wordFields, List.cons.injEq, Prod.mk.injEq, true_and] at h
    rw [UInt64.toNat_inj.mp h.1, wordFields_inj ws ws' (j + 1) h.2]

theorem wordFields_find : ∀ (ws : List UInt64) (j key v : Nat),
    ((wordFields j ws).find? (·.1 == key)).map (·.2) = some v ↔
      ∃ k, ∃ h : k < ws.length, key = 8 * (j + k) ∧ v = ws[k].toNat
  | [], j, key, v => by simp [wordFields]
  | w :: ws, j, key, v => by
    rw [wordFields, List.find?_cons]
    by_cases h : 8 * j = key
    · subst h
      simp only [beq_self_eq_true, Option.map_some, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨0, by simp, by simp, by simp⟩
      · rintro ⟨k, hk, h1, h2⟩
        have : k = 0 := by omega
        subst this; simpa using h2.symm
    · have hb : ((8 * j) == key) = false := by simpa using h
      simp only [hb]
      rw [wordFields_find ws (j + 1) key v]
      constructor
      · rintro ⟨k, hk, h1, h2⟩
        exact ⟨k + 1, by simpa using hk, by omega, by simpa using h2⟩
      · rintro ⟨k, hk, h1, h2⟩
        cases k with
        | zero => omega
        | succ k => exact ⟨k, by simpa using hk, by omega, by simpa using h2⟩

/-- `n` words in one object. -/
def wordsR (nm : Name) (n : Nat) : Repr where
  α := Vector UInt64 n
  rt := .obj
  val := fun ws => .ctor (wordsInfo nm n) [] (wordFields 0 ws.toList)
  inj := fun a b h => by
    injection h with _ _ h
    exact Vector.toList_inj.mp (wordFields_inj _ _ _ h)

/-- `n` words in one object with `n` object fields, each a number: what pass B makes of a structure of
    words today. A stub has to copy the words to a flat buffer, with a branch on each word (box or number
    object), so this representation is not for secrets. -/
def fieldsR (nm : Name) (n : Nat) : Repr where
  α := Vector UInt64 n
  rt := .obj
  val := fun ws => .ctor { name := nm, cidx := 0, size := n, usize := 0, ssize := 0 }
    (ws.toList.map fun w => .num w.toNat) []
  inj := fun a b h => by
    injection h with _ h _
    refine Vector.toList_inj.mp (List.map_inj_right ?_ |>.mp h)
    intro x y hxy
    injection hxy with hxy
    exact UInt64.toNat_inj.mp hxy

/-- The words `ws` from the address `a`, without header: a flat buffer. -/
def FlatAt (m : MemoryState) (a : Nat) (ws : List UInt64) : Prop :=
  ∀ k (h : k < ws.length), WordAt m (a + 8 * k) ws[k].toNat

/-- **An object that represents `n` words is a header and a flat buffer from offset 8.** `hw`: the
    emitter gives the scalar fields of the structure the width of a word. -/
theorem robj_words {R : RtCtx} [NoKinds R] {m : MemoryState} {nm : Name} {n a : Nat} (hn : 0 < n)
    (hw : ∀ k, k < n → R.width nm (8 * k) = 8) (ws : Vector UInt64 n) :
    RObj R m ((wordsR nm n).val ws) a ↔
      HeaderAt m a 0 0 ∧ HeapHolds m a (8 + 8 * n) ∧ FlatAt m (a + 8) ws.toList := by
  have hs : ScalarsAt R m a (wordsInfo nm n) (wordFields 0 ws.toList) ↔
      FlatAt m (a + 8) ws.toList := by
    have hoff : ∀ k, scalarOff (wordsInfo nm n) (8 * k) = 8 + 8 * k := fun k => by
      simp [scalarOff, ctorWords, wordsInfo, ctorScalarOff]
    have hwd : ∀ k, k < n → scalarWidth R (wordsInfo nm n) (8 * k) = 8 := fun k hk => by
      simp [scalarWidth, ctorWords, wordsInfo, hw k hk]
    constructor
    · intro h k hk
      have := h (8 * k) _ ((wordFields_find _ 0 _ _).mpr ⟨k, hk, by omega, rfl⟩)
      rw [hoff, hwd k (by simpa using hk)] at this
      rw [Nat.add_assoc]; exact this
    · intro h key v hv
      obtain ⟨k, hk, rfl, rfl⟩ := (wordFields_find _ 0 _ _).mp hv
      rw [Nat.zero_add, hoff, hwd k (by simpa using hk), ← Nat.add_assoc]
      exact h k hk
  show RObj R m (.ctor (wordsInfo nm n) [] (wordFields 0 ws.toList)) a ↔ _
  rw [RObj_ctorN, hs]
  constructor
  · rintro (⟨-, -, h, -⟩ | ⟨h1, h2, -, -, h3, -⟩)
    · simp only [wordsInfo] at h; omega
    · exact ⟨h1, by simpa [ctorBytes, wordsInfo] using h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact .inr ⟨h1, by simpa [ctorBytes, wordsInfo] using h2, rfl, by simp [RFields], h3,
      by simp [ctorHasFields, wordsInfo]; omega⟩

/-! ## The first clients -/

/-- A word operation: two unboxed words in, one out. -/
noncomputable def mixE (g : Name) (s : String) (f : UInt64 → UInt64 → UInt64) : Entry :=
  funEntry g s [u64R, u64R] u64R fun x => f x.1 x.2.1

/-- A permutation of 25 words: Keccak-f. -/
noncomputable def permE (g : Name) (s : String) (nm : Name)
    (f : Vector UInt64 25 → Vector UInt64 25) : Entry :=
  funEntry g s [wordsR nm 25] (wordsR nm 25) fun x => f x.1

/-- A multiplication on 4 words: a field multiplication. -/
noncomputable def fieldE (g : Name) (s : String) (nm : Name)
    (f : Vector UInt64 4 → Vector UInt64 4 → Vector UInt64 4) : Entry :=
  funEntry g s [wordsR nm 4, wordsR nm 4] (wordsR nm 4) fun x => f x.1 x.2.1

/-- The contract of a word operation in plain terms. -/
theorem mixE_contract (g : Name) (s : String) (f : UInt64 → UInt64 → UInt64) (R : RtCtx)
    (E : CallOracle)
    (h : ∀ m (a b : UInt64), HeapInv m →
      OkOrFail (E (sym s) #[.int 64 (.val a.toBitVec), .int 64 (.val b.toBitVec)] m) fun r =>
        RtAlloc m r.1 ∧ r.2 = #[.int 64 (.val (f a b).toBitVec)]) :
    (mixE g s f).contract R E := by
  refine (linkContract_iff_fun g s _ _ _ R E).mpr fun m x args hi hr => ?_
  obtain ⟨h1, h2, h3⟩ := hr
  match x, args, h2, h1, h3 with
  | (a, b, ()), [u, v], h2, h1, h3 =>
    have ha := h3 0 (show 0 < 2 by omega) (show 0 < 2 by omega) (show 0 < 2 by omega)
    have hb := h3 1 (show 1 < 2 by omega) (show 1 < 2 by omega) (show 1 < 2 by omega)
    have key : ∀ (c : UInt64) (rv : RuntimeValue), Rv R m (.u 64) (.num c.toNat) rv →
        rv = .int 64 (.val c.toBitVec) := by
      intro c rv hc
      match rv, hc with
      | .int w' (.val z), hc =>
        obtain ⟨rfl, hz⟩ := hc
        congr 2
        exact BitVec.eq_of_toNat_eq hz
    have ea := key a u ha
    have eb := key b v hb
    subst ea eb
    rcases h m a b hi with hf | ⟨r, hk, hal, hv⟩
    · exact .inl hf
    · exact .inr ⟨r, hk, hal, _, hv, rfl, rfl⟩

/-- The external code that computes `f` on words. -/
def wordOracle (f : UInt64 → UInt64 → UInt64) : CallOracle := fun _ a m =>
  match a.toList with
  | [.int 64 (.val x), .int 64 (.val y)] => .ok (m, #[.int 64 (.val (f ⟨x⟩ ⟨y⟩).toBitVec)])
  | _ => .fail none

/-- **The contract of a word operation is met by code that succeeds**, not only by code that fails. -/
theorem mixE_nonvacuous (g : Name) (s : String) (f : UInt64 → UInt64 → UInt64) (R : RtCtx) :
    (mixE g s f).contract R (wordOracle f) ∧
      ∀ (a b : UInt64) m, wordOracle f (sym s) #[.int 64 (.val a.toBitVec), .int 64 (.val b.toBitVec)] m =
        .ok (m, #[.int 64 (.val (f a b).toBitVec)]) :=
  ⟨mixE_contract g s f R _ fun m a b hi => .inr ⟨_, rfl,
    ⟨Extends.refl m, hi, fun _ _ h => h, fun _ _ => rfl, rfl⟩, rfl⟩, fun _ _ _ => rfl⟩

/-! ## The contract of a kernel on flat buffers -/

/-- **A kernel on flat buffers**, for `n` words out and the lists `ins` of words in: called with the
    address of a result buffer inside a live object, apart from the inputs, and the addresses of the
    inputs, the kernel writes `f ins` to the result buffer and changes no other byte, no object and no
    global. This is the contract that catcrypt-compiler's `LinkedKernel` gives after its write set and
    separation clauses are turned into the frame condition. -/
def FlatKernel (s : String) (n : Nat) (lens : List Nat)
    (f : List (List UInt64) → Vector UInt64 n) (E : CallOracle) : Prop :=
  ∀ (m : MemoryState) (dst : UInt64) (srcs : List UInt64) (ins : List (List UInt64)),
    HeapInv m → HeapHolds m dst.toNat (8 * n) →
    ins.map List.length = lens → srcs.length = ins.length →
    (∀ i (h : i < ins.length) (h' : i < srcs.length), FlatAt m srcs[i].toNat ins[i] ∧
      (srcs[i].toNat + 8 * ins[i].length ≤ dst.toNat ∨ dst.toNat + 8 * n ≤ srcs[i].toNat)) →
    OkOrFail (E (sym s) ((dst :: srcs).map fun p => .addr (.val ⟨p⟩)).toArray m) fun r =>
      r.2 = #[] ∧ FlatAt r.1 dst.toNat (f ins).toList ∧
      r.1.objects = m.objects ∧ r.1.globals = m.globals ∧
      ∀ a : Nat, a < 2 ^ 64 → (a < dst.toNat ∨ dst.toNat + 8 * n ≤ a) →
        r.1.byte (UInt64.ofNat a) = m.byte (UInt64.ofNat a)

end PureVeir.Proof.Prim
