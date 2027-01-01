module

public import PureVeir.Proof.RcReuse.OwnDeriv
import all PureVeir.Semantics.Builtins
import all Lean.Compiler.LCNF.Basic

/-!
# Arrays as opaque values of a counted program

The evaluator reads a λpure array value `arrI xs` as a constructor object: a program may project its list. No module can do
this, because the array is one object of the heap. So the counted program runs over **opaque arrays**: the value of an array
is `.pap arrN xs` for a name `arrN` that no program declares, and a projection, a `cases` or an application of it is stuck.

`phi` replaces the opaque arrays of a value by λpure arrays. **`phi_eval`**: a run over opaque arrays is a run over λpure
arrays, with the value `phi w`, when each builtin respects `phi` (`PhiP`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.ArrF

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

/-- The name of an opaque array. Its symbol is one of the runtime (`rcNames`), and the check of a program refuses a
    declaration with such a symbol. -/
def arrN : Name := `pg_inc

/-- The name of an opaque byte array: `.pap bytN us` for the numbers `us`. It is a name of the runtime too. -/
def bytN : Name := `pg_dec

/-- The names of the opaque values. -/
def opN (g : Name) : Bool := g == arrN || g == bytN

@[simp] theorem opN_arr : opN arrN = true := by simp [opN]

@[simp] theorem opN_byt : opN bytN = true := by simp [opN]

/-- What holds of the two names holds of every opaque name. -/
theorem opN_both {p : Name → Prop} (h1 : p arrN) (h2 : p bytN) : ∀ g, opN g = true → p g := by
  intro g h
  simp only [opN, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl <;> assumption

theorem opN_ne {g : Name} (h : opN g = false) : g ≠ arrN ∧ g ≠ bytN := by simpa [opN] using h

mutual
  /-- The value with λpure arrays for the opaque ones. -/
  def phi : IVal → IVal
    | .erased => .erased
    | .num n => .num n
    | .str s => .str s
    | .ctor i os sc => .ctor i (phis os) sc
    | .pap g us => if g = arrN then arrI (phis us) else if g = bytN then .ctor bytesInfo (phis us) []
      else .pap g (phis us)
    | .jp env ps b => .jp (phiE env) ps b
  /-- `phi` on a list. -/
  def phis : List IVal → List IVal
    | [] => []
    | v :: vs => phi v :: phis vs
  /-- `phi` on an environment. -/
  def phiE : List (FVarId × IVal) → List (FVarId × IVal)
    | [] => []
    | p :: ρ => phiQ p :: phiE ρ
  /-- `phi` on an entry of an environment. -/
  def phiQ : FVarId × IVal → FVarId × IVal
    | (x, v) => (x, phi v)
end

theorem phis_eq (vs : List IVal) : phis vs = vs.map phi := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [phis, ih]

theorem phiE_eq (ρ : IEnv) : phiE ρ = ρ.map fun p => (p.1, phi p.2) := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih => obtain ⟨x, v⟩ := p; simp [phiE, phiQ, ih]

@[simp] theorem phi_arr (us : List IVal) : phi (.pap arrN us) = arrI (us.map phi) := by
  simp [phi, phis_eq]

/-- The opaque byte array with the bytes `bs`. -/
abbrev bytO (bs : List Nat) : IVal := .pap bytN (bs.map .num)

@[simp] theorem phi_byt (bs : List Nat) : phi (bytO bs) = bytesI bs := by
  have h : bytN ≠ arrN := by simp [bytN, arrN]
  simp [phi, phis_eq, h, bytesI]

theorem phi_pap {g : Name} (h : opN g = false) (us : List IVal) : phi (.pap g us) = .pap g (us.map phi) := by
  simp [phi, phis_eq, (opN_ne h).1, (opN_ne h).2]

@[simp] theorem phi_ctor (i : CtorInfo) (os : List IVal) (sc : List (Nat × Nat)) :
    phi (.ctor i os sc) = .ctor i (os.map phi) sc := by simp [phi, phis_eq]

@[simp] theorem phi_num (n : Nat) : phi (.num n) = .num n := by simp [phi]

@[simp] theorem phi_erased : phi .erased = .erased := by simp [phi]

@[simp] theorem phi_jp (ρ : IEnv) (ps : List FVarId) (b : Code .impure) : phi (.jp ρ ps b) = .jp (phiE ρ) ps b := by
  simp [phi]

theorem phiE_cons (x : FVarId) (v : IVal) (ρ : IEnv) : phiE ((x, v) :: ρ) = (x, phi v) :: phiE ρ := by simp [phiE, phiQ]

theorem phiE_find (ρ : IEnv) (x : FVarId) : IEnv.find? (phiE ρ) x = (IEnv.find? ρ x).map phi := by
  simp only [phiE_eq, IEnv.find?, List.find?_map, Option.map_map]
  rfl

theorem phiE_bind (ρ : IEnv) (ps : List FVarId) (vs : List IVal) :
    phiE (bindParams ρ ps vs) = bindParams (phiE ρ) ps (vs.map phi) := by
  simp only [phiE_eq, bindParams, List.map_append, List.map_reverse, List.zip_map_right]
  rfl

theorem phi_firstClass {v : IVal} : IVal.FirstClass (phi v) ↔ IVal.FirstClass v := by
  cases v with
  | pap g us => simp only [phi]; split <;> (try split) <;> simp [arrI, IVal.FirstClass]
  | _ => simp [phi, IVal.FirstClass]

/-- The programs `P` (opaque arrays) and `Q` (λpure arrays) have the same declarations, and the builtins of `Q` do on the
    values of `phi` what those of `P` do. -/
structure PhiP (P Q : IProg) : Prop where
  decl : ∀ f, Q.decl? f = P.decl? f
  prim : ∀ f ar g, P.prim? f = some (ar, g) →
    ∃ g', Q.prim? f = some (ar, g') ∧ ∀ vs w, g vs = some w → g' (vs.map phi) = some (phi w)
  none : ∀ f, P.prim? f = none → Q.prim? f = none
  arr : ∀ g, opN g = true → P.arity? g = Option.none

variable {P Q : IProg}

theorem PhiP.arity (h : PhiP P Q) (f : Name) : Q.arity? f = P.arity? f := by
  simp only [IProg.arity?, h.decl]
  split
  · rfl
  · cases hp : P.prim? f with
    | none => rw [h.none f hp]
    | some p =>
      obtain ⟨ar, g⟩ := p
      obtain ⟨g', h1, -⟩ := h.prim f ar g hp
      rw [h1]; rfl

theorem PhiP.ne (h : PhiP P Q) {f : Name} {ar : Nat} (hf : P.arity? f = some ar) : opN f = false := by
  cases ho : opN f with
  | false => rfl
  | true => rw [h.arr f ho] at hf; cases hf

theorem phi_argVal {ρ : IEnv} {a : Arg .impure} {v : IVal} (h : argVal ρ a = .ok v) :
    argVal (phiE ρ) a = .ok (phi v) := by
  cases a with
  | fvar x =>
    simp only [argVal, phiE_find] at h ⊢
    cases hx : IEnv.find? ρ x with
    | none => rw [hx] at h; cases h
    | some u => rw [hx] at h; cases h; rfl
  | erased => simp only [argVal] at h ⊢; cases h; simp
  | type _ h' => simp at h'

theorem phi_argVals' {ρ : IEnv} : ∀ {as : List (Arg .impure)} {vs : List IVal}, as.mapM (argVal ρ) = .ok vs →
    as.mapM (argVal (phiE ρ)) = .ok (vs.map phi)
  | [], vs, h => by simp only [List.mapM_nil] at h ⊢; cases h; rfl
  | a :: as, vs, h => by
    rw [List.mapM_cons] at h ⊢
    obtain ⟨v, hv, h⟩ := bind_ok_inv h
    obtain ⟨us, hus, h⟩ := bind_ok_inv h
    cases h
    rw [phi_argVal hv, phi_argVals' hus]; rfl

theorem phi_argVals {ρ : IEnv} {as : Array (Arg .impure)} {vs : List IVal} (h : argVals ρ as = .ok vs) :
    argVals (phiE ρ) as = .ok (vs.map phi) := phi_argVals' h

theorem phi_tag {v : IVal} {t : Nat} (h : tagOf v = some t) : tagOf (phi v) = some t := by
  cases v <;> simp_all [tagOf, phi]

theorem phi_scalar {v : Option IVal} {k : Nat} {w : IVal} (h : scalarAt v k = .ok w) :
    scalarAt (v.map phi) k = .ok (phi w) := by
  cases v with
  | none => simp [scalarAt] at h
  | some v =>
    cases v with
    | ctor i os sc =>
      simp only [scalarAt, Option.map_some, phi_ctor] at h ⊢
      cases hs : sc.find? (·.1 == k) with
      | none => rw [hs] at h; cases h
      | some p => rw [hs] at h; cases h; simp [Res.ofOption]
    | _ => simp [scalarAt] at h

theorem phi_setScalar {ρ ρ' : IEnv} {x y : FVarId} {k : Nat} (h : setScalar ρ x y k = .ok ρ') :
    setScalar (phiE ρ) x y k = .ok (phiE ρ') := by
  unfold setScalar at h ⊢
  rw [phiE_find, phiE_find]
  split at h
  · rename_i i os sc m h1 h2
    cases h
    simp [h1, h2, phiE_cons]
  · cases h

/-- **A run over opaque arrays is a run over λpure arrays.** -/
theorem phi_eval (h : PhiP P Q) : ∀ n,
    (∀ ρ c w, evalCode P n ρ c = .ok w → evalCode Q n (phiE ρ) c = .ok (phi w)) ∧
    (∀ ρ v w, evalLet P n ρ v = .ok w → evalLet Q n (phiE ρ) v = .ok (phi w)) ∧
    (∀ f vs w, callDecl P n f vs = .ok w → callDecl Q n f (vs.map phi) = .ok (phi w)) ∧
    (∀ v vs w, applyVal P n v vs = .ok w → applyVal Q n (phi v) (vs.map phi) = .ok (phi w)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ _ h <;> simp [evalCode, evalLet, callDecl, applyVal] at h
  | succ n ih =>
    obtain ⟨ihC, ihL, ihD, ihA⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ρ c w he
      cases c with
      | «let» d k =>
        simp only [evalCode] at he ⊢
        obtain ⟨v, hv, he⟩ := bind_ok_inv he
        rw [ihL _ _ _ hv]
        have := ihC _ _ _ he
        rwa [phiE_cons] at this
      | jp d k =>
        simp only [evalCode] at he ⊢
        have := ihC _ _ _ he
        rwa [phiE_cons, phi_jp] at this
      | jmp j args =>
        simp only [evalCode] at he ⊢
        obtain ⟨vs, hv, he⟩ := bind_ok_inv he
        rw [phi_argVals hv, phiE_find]
        split at he
        · rename_i ρ' ps b hj
          split at he
          · rename_i hl
            simp only [hj, Option.map_some, phi_jp, Res.bind_ok, List.length_map, hl, ite_true]
            rw [← phiE_bind]
            exact ihC _ _ _ he
          · cases he
        · cases he
      | cases cs =>
        simp only [evalCode] at he ⊢
        rw [phiE_find]
        cases hx : IEnv.find? ρ cs.discr with
        | none => rw [hx] at he; cases he
        | some v =>
          rw [hx] at he
          simp only [Option.bind_some, Option.map_some] at he ⊢
          cases ht : tagOf v with
          | none => rw [ht] at he; cases he
          | some t =>
            rw [ht] at he
            rw [phi_tag ht]
            simp only at he ⊢
            split at he
            · exact ihC _ _ _ he
            · cases he
      | «return» x =>
        simp only [evalCode] at he ⊢
        rw [phiE_find]
        cases hx : IEnv.find? ρ x with
        | none => rw [hx] at he; cases he
        | some v => rw [hx] at he; cases he; rfl
      | uset x i y k hk =>
        simp only [evalCode] at he ⊢
        obtain ⟨ρ', hs, he⟩ := bind_ok_inv he
        rw [phi_setScalar hs]
        exact ihC _ _ _ he
      | sset x i off y ty k hk =>
        simp only [evalCode] at he ⊢
        obtain ⟨ρ', hs, he⟩ := bind_ok_inv he
        rw [phi_setScalar hs]
        exact ihC _ _ _ he
      | inc x N cc pp k hk => simp only [evalCode] at he ⊢; exact ihC _ _ _ he
      | dec x N cc pp o k hk => simp only [evalCode] at he ⊢; exact ihC _ _ _ he
      | _ => simp [evalCode] at he
    · intro ρ v w he
      cases v with
      | lit l => simp only [evalLet] at he ⊢; cases he; cases l <;> simp [litVal, phi]
      | erased => simp only [evalLet] at he ⊢; cases he; simp
      | ctor i args _ =>
        simp only [evalLet] at he ⊢
        obtain ⟨vs, hv, he⟩ := bind_ok_inv he
        rw [phi_argVals hv]
        split at he
        · rename_i hl; cases he; simpa [Res.bind_ok] using hl
        · cases he
      | oproj i x _ =>
        simp only [evalLet] at he ⊢
        rw [phiE_find]
        split at he
        · rename_i ci os sc hx
          rw [hx]
          simp only [Option.map_some, phi_ctor, List.getElem?_map]
          cases hi : os[i]? with
          | none => rw [hi] at he; cases he
          | some u => rw [hi] at he; cases he; rfl
        · cases he
      | uproj i x _ => simp only [evalLet] at he ⊢; rw [phiE_find]; exact phi_scalar he
      | sproj m off x _ => simp only [evalLet] at he ⊢; rw [phiE_find]; exact phi_scalar he
      | fap f args _ =>
        simp only [evalLet] at he ⊢
        obtain ⟨vs, hv, he⟩ := bind_ok_inv he
        rw [phi_argVals hv]
        exact ihD _ _ _ he
      | pap f args _ =>
        simp only [evalLet] at he ⊢
        obtain ⟨vs, hv, he⟩ := bind_ok_inv he
        rw [phi_argVals hv, h.arity]
        cases har : P.arity? f with
        | none => rw [har] at he; cases he
        | some ar =>
          rw [har] at he
          simp only at he
          split at he
          · rename_i hl
            cases he
            simp [Res.bind_ok, hl, phi_pap (h.ne har)]
          · cases he
      | fvar f args =>
        simp only [evalLet] at he ⊢
        obtain ⟨vs, hv, he⟩ := bind_ok_inv he
        rw [phi_argVals hv, phiE_find]
        split at he
        · rename_i u hx
          rw [hx]
          exact ihA _ _ _ he
        · cases he
      | _ => simp [evalLet] at he
    · intro f vs w he
      simp only [callDecl] at he ⊢
      rw [h.decl]
      split at he
      · rename_i d hd
        split at he
        · rename_i b hb
          split at he
          · rename_i hl
            simp only [hb, List.length_map, hl, ite_true]
            have := ihC _ _ _ he
            rwa [phiE_bind] at this
          · cases he
        · cases he
      · split at he
        · rename_i ar g hp
          split at he
          · rename_i hl
            obtain ⟨g', h1, h2⟩ := h.prim f ar g hp
            cases hg : g vs with
            | none => rw [hg] at he; cases he
            | some u =>
              rw [hg] at he; cases he
              simp [h1, hl, h2 _ _ hg, Res.ofOption]
          · cases he
        · cases he
    · intro v vs w he
      cases vs with
      | nil => simp only [applyVal, List.map_nil] at he ⊢; cases he; rfl
      | cons x xs =>
        cases v with
        | pap f us =>
          simp only [applyVal] at he
          cases har : P.arity? f with
          | none => rw [har] at he; cases he
          | some ar =>
            rw [har] at he
            simp only at he
            rw [phi_pap (h.ne har)]
            simp only [applyVal, List.map_cons, h.arity, har]
            have hal : us.map phi ++ phi x :: xs.map phi = (us ++ x :: xs).map phi := by simp
            rw [hal, List.length_map]
            split at he
            · rename_i hl; cases he; simp only [hl, ite_true, phi_pap (h.ne har)]
            · rename_i hl
              simp only [hl, ite_false]
              obtain ⟨r, hr, he⟩ := bind_ok_inv he
              rw [← List.map_take, ← List.map_drop, ihD _ _ _ hr]
              exact ihA _ _ _ he
        | _ => simp [applyVal] at he

theorem phi_code (h : PhiP P Q) {n : Nat} {ρ : IEnv} {c : Code .impure} {w : IVal} (he : evalCode P n ρ c = .ok w) :
    evalCode Q n (phiE ρ) c = .ok (phi w) := (phi_eval h n).1 _ _ _ he

theorem phi_let (h : PhiP P Q) {n : Nat} {ρ : IEnv} {v : LetValue .impure} {w : IVal} (he : evalLet P n ρ v = .ok w) :
    evalLet Q n (phiE ρ) v = .ok (phi w) := (phi_eval h n).2.1 _ _ _ he

theorem phi_call (h : PhiP P Q) {n : Nat} {f : Name} {vs : List IVal} {w : IVal} (he : callDecl P n f vs = .ok w) :
    callDecl Q n f (vs.map phi) = .ok (phi w) := (phi_eval h n).2.2.1 _ _ _ he

theorem phi_apply (h : PhiP P Q) {n : Nat} {v : IVal} {vs : List IVal} {w : IVal} (he : applyVal P n v vs = .ok w) :
    applyVal Q n (phi v) (vs.map phi) = .ok (phi w) := (phi_eval h n).2.2.2 _ _ _ he

end PureVeir.Proof.RcMain.ArrF
