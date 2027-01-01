import PureVeir.WeakForm.Client
import PureVeir.WeakForm.Main

/-!
# From a source with realizers to the emitted code

* `RunMor.comp`: passes compose.
* `ProgExt`, `extRun`: a λpure program and a program that extends it, for example by builtins. `ofDeclsRun`: the declarations that
  pass B gives, and the same declarations with the builtins of the counted route.
* `code_data`: the end theorem for a source function on data. The λpure values of the data are given by functions `encX`, `encY`, so the
  conclusion does not name the relation of the passes.
* `emitted_realizes`, `apply_realizes`: the end theorem with the relation of the passes, for results and arguments that are functions.
* `client_returns`: the runs of `main` and of one application return, from one computed check.

This file is not a `module`, since the proofs need the bodies of the definitions.
-/

namespace PureVeir.WeakForm

open Veir Veir.Data Lean Lean.Compiler.LCNF PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcMain (fueled progC arC tableC)
open PureVeir.Proof.RcMain.Free (NumM LiveB NumRt knotRC rtF)

/-- A composite of passes. -/
def RunMor.comp {P Q R : RunStr.{0}} (m : RunMor P Q) (n : RunMor Q R) : RunMor P R where
  toAppMor := m.toAppMor.comp n.toAppMor
  run h := let ⟨_, h1, h2⟩ := m.run h; let ⟨z, h3, h4⟩ := n.run h1; ⟨z, h3, _, h2, h4⟩

/-! ## Programs that extend a program -/

/-- `Q` extends `P`: a declaration of `P` is one of `Q`, or an operation of `Q` that has each result of the declaration; a builtin of
    `P` is one of `Q`. -/
structure ProgExt (P Q : IProg) : Prop where
  decl : ∀ f d, P.decl? f = some d → Q.decl? f = some d ∨
    (Q.decl? f = none ∧ ∃ sem, Q.prim? f = some (d.params.size, sem) ∧ ∀ n vs v, callDecl P n f vs = .ok v → sem vs = some v)
  prim : ∀ f p, P.decl? f = none → P.prim? f = some p → Q.decl? f = none ∧ Q.prim? f = some p

theorem ProgExt.arity {P Q : IProg} (h : ProgExt P Q) {f : Name} {a : Nat} (ha : P.arity? f = some a) : Q.arity? f = some a := by
  unfold IProg.arity? at ha ⊢
  cases hd : P.decl? f with
  | some d =>
    rw [hd] at ha
    rcases h.decl f d hd with h1 | ⟨h1, sem, h2, -⟩
    · rw [h1]; exact ha
    · rw [h1, h2]; exact ha
  | none =>
    rw [hd] at ha
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨h1, h2⟩ := h.prim f p hd hp
    rw [h1, h2]; rfl

/-- A bind that succeeds, with a first part and a continuation that keep successes. -/
theorem bind_ext {α β} {x x' : Res α} {f f' : α → Res β} {b : β} (h : (x >>= f) = .ok b) (hx : ∀ a, x = .ok a → x' = .ok a)
    (hf : ∀ a, f a = .ok b → f' a = .ok b) : (x' >>= f') = .ok b := by
  obtain ⟨a, h1, h2⟩ := RCPass.Res.bind_eq_ok' h
  rw [hx a h1]; exact hf a h2

/-- **Each run that succeeds in `P` succeeds in `Q`**, with the same fuel and the same result. -/
theorem ext_aux {P Q : IProg} (H : ProgExt P Q) : ∀ n,
    (∀ ρ c v, evalCode P n ρ c = .ok v → evalCode Q n ρ c = .ok v) ∧
    (∀ ρ l v, evalLet P n ρ l = .ok v → evalLet Q n ρ l = .ok v) ∧
    (∀ f vs v, callDecl P n f vs = .ok v → callDecl Q n f vs = .ok v) ∧
    (∀ g vs v, applyVal P n g vs = .ok v → applyVal Q n g vs = .ok v) := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ _ h <;> simp [evalCode, evalLet, callDecl, applyVal] at h
  | succ n ih =>
    obtain ⟨ihC, ihL, ihD, ihA⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ρ c v h
      cases c with
      | «let» d k => simp only [evalCode] at h ⊢; exact bind_ext h (ihL _ _) fun a => ihC _ _ _
      | jp d k => simp only [evalCode] at h ⊢; exact ihC _ _ _ h
      | jmp j args =>
        simp only [evalCode] at h ⊢
        refine bind_ext h (fun _ h => h) fun vs h => ?_
        split at h
        · split at h
          · rename_i hl; simp only [hl, ite_true]; exact ihC _ _ _ h
          · cases h
        · cases h
      | cases cs =>
        simp only [evalCode] at h ⊢
        split at h
        · split at h
          · exact ihC _ _ _ h
          · cases h
        · cases h
      | uset x i y k => simp only [evalCode] at h ⊢; exact bind_ext h (fun _ h => h) fun a => ihC _ _ _
      | sset x i off y ty k => simp only [evalCode] at h ⊢; exact bind_ext h (fun _ h => h) fun a => ihC _ _ _
      | inc x m c p k => simp only [evalCode] at h ⊢; exact ihC _ _ _ h
      | dec x m c p o k => simp only [evalCode] at h ⊢; exact ihC _ _ _ h
      | _ => simp only [evalCode] at h ⊢; exact h
    · intro ρ l v h
      cases l with
      | fap f args => simp only [evalLet] at h ⊢; exact bind_ext h (fun _ h => h) fun vs => ihD _ _ _
      | fvar f args =>
        simp only [evalLet] at h ⊢
        refine bind_ext h (fun _ h => h) fun vs h => ?_
        split at h
        · exact ihA _ _ _ h
        · cases h
      | pap f args =>
        simp only [evalLet] at h ⊢
        refine bind_ext h (fun _ h => h) fun vs h => ?_
        split at h
        · rename_i ar har; simp only [H.arity har]; exact h
        · cases h
      | _ => simp only [evalLet] at h ⊢; exact h
    · intro f vs v h
      have h0 := h
      simp only [callDecl] at h ⊢
      split at h
      · rename_i d hd
        rcases H.decl f d hd with h1 | ⟨h1, sem, h2, h3⟩
        · simp only [h1]
          split at h
          · split at h
            · rename_i hl; simp only [hl, ite_true]; exact ihC _ _ _ h
            · cases h
          · cases h
        · simp only [h1, h2]
          split at h
          · split at h
            · rename_i hl; simp only [hl, ite_true, h3 _ _ _ h0]; rfl
            · cases h
          · cases h
      · rename_i hd
        split at h
        · rename_i ar g hp
          obtain ⟨h1, h2⟩ := H.prim f _ hd hp
          simp only [h1, h2]; exact h
        · cases h
    · intro g vs v h
      match g, vs with
      | _, [] => simpa only [applyVal] using h
      | .pap f us, w :: ws =>
        simp only [applyVal] at h ⊢
        split at h
        · rename_i ar har
          simp only [H.arity har]
          split at h
          · rename_i hl; simp only [hl, ite_true]; exact h
          · rename_i hl; simp only [hl, ite_false]; exact bind_ext h (ihD _ _) fun r => ihA _ _ _
        · cases h
      | .erased, _ :: _ | .num _, _ :: _ | .str _, _ :: _ | .ctor .., _ :: _ | .jp .., _ :: _ => simp [applyVal] at h

/-- **An extension is a pass in the weak form**, the identity on values. -/
def extRun {P Q : IProg} (H : ProgExt P Q) {main : Name} (hm : ∀ d, P.decl? main = some d → Q.decl? main = some d) :
    RunMor (pureRun P main) (pureRun Q main) where
  γ v w := v = w
  compat := by rintro f _ a _ r rfl rfl ⟨n, h⟩; exact ⟨r, ⟨n, (ext_aux H n).2.2.2 _ _ _ h⟩, rfl⟩
  run := by
    rintro f ⟨n, h⟩
    refine ⟨f, ⟨n, ?_⟩, rfl⟩
    unfold evalDecl at h ⊢
    split at h
    · rename_i d hd
      simp only [hm d hd]
      split at h
      · split at h
        · rename_i hp; simp only [hp, ite_true]; exact (ext_aux H n).1 _ _ _ h
        · rename_i hp; simp only [hp]; exact h
      · cases h
    · cases h

/-- The program of the declarations without builtins, which pass B gives, extends to the program that the counted route compiles. -/
theorem ofDecls_ext (ds : List (Decl .impure)) : ProgExt (IProg.ofDecls ds) (progC ds) :=
  ⟨fun _ _ h => .inl h, fun _ _ _ h => by cases h⟩

/-- The pass from the declarations of pass B to the source of the counted route. -/
def ofDeclsRun (ds : List (Decl .impure)) (main : Name) : RunMor (pureRun (IProg.ofDecls ds) main) (pureRun (progC ds) main) :=
  extRun (ofDecls_ext ds) fun _ h => h

/-! ## The end theorems, from any source -/

universe u v

/-- `t` realises the function `F`: it maps each realizer of `x` to one of `F x`. -/
def Maps (A : AppStr.{0}) {X : Type u} {Y : X → Type v} (RX : X → A.V → Prop) (RY : ∀ x, Y x → A.V → Prop) (F : ∀ x, Y x)
    (t : A.V) : Prop := ∀ x a, RX x a → ∃ r, A.app t a r ∧ RY x (F x) r

section
variable [NumM] {T : MTy → TypeAttr} {ds : List (Decl .impure)} {Cs Bs : List Name} {main : Name} {L : RunStr.{0}}

/-- In the world `w` the word `p` represents, by the λpure value `v`, a source value with `R`. -/
def El (m : RunMor L (pureRun (progC ds) main)) (Cs : List Name) [LiveB] (w : CW) (R : L.str.V → Prop) (v : IVal) (p : Nat) :
    Prop := (∃ t, R t ∧ m.γ t v) ∧ CVal ds Cs w v p

theorem El.later {m : RunMor L (pureRun (progC ds) main)} [LiveB] {w w' : CW} {R : L.str.V → Prop} {v : IVal} {p : Nat}
    (h : El m Cs w R v p) (he : Extends w.view w'.view) : El m Cs w' R v p := ⟨h.1, h.2.later he⟩

variable [LiveB] [NumRt]

/-- **The end theorem for a function on data.** `encX`, `encY`: the λpure values of the data. `hX`: the passes reach each argument.
    `hY`: the passes determine the value of a result. The closure `g` is fixed before the run and does not depend on the room `k`, so the
    client can choose `k` from the budget of the application. -/
theorem code_data (m : RunMor L (pureRun (progC ds) main)) (H : CntLinked T ds Cs Bs main) (fi fuel n : Nat)
    {X : Type u} {Y : X → Type v} {RX : X → L.str.V → Prop} {RY : ∀ x, Y x → L.str.V → Prop} {F : ∀ x, Y x}
    (encX : X → IVal) (encY : ∀ x, Y x → IVal) (hX : ∀ x, ∃ a, RX x a ∧ m.γ a (encX x))
    (hY : ∀ x y t v, RY x y t → m.γ t v → v = encY x y) (hF : ∃ t, L.Res t ∧ Maps L.str RX RY F t) :
    let K := knotRC T fi (fueled fuel (tableC ds Cs Bs)) n
    ∃ g, (pureRun (progC ds) main).Res g ∧ (∀ x, (pureStr (progC ds)).app g (encX x) (encY x (F x))) ∧
      (∀ {w : CW} {k : Nat} {r : MemoryState × Array RuntimeValue}, w.b = costF (progC ds) main [] + k →
        K (sym (mangle (nameStr main))) #[] w.m = .ok r →
        ∃ (w' : CW) (p : Nat), w'.m = r.1 ∧ w'.T = p :: w.T ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
          Extends w.view w'.view ∧ CVal ds Cs w' g p) ∧
      ∀ (x : X) {w : CW} {c y k : Nat} {Tx : List Nat} {r : MemoryState × Array RuntimeValue},
        CVal ds Cs w g c → CVal ds Cs w (encX x) y → w.T = c :: y :: Tx →
        w.b = PapBudget (arC ds) (costF (progC ds)) g (encX x) + k →
        K (sym "pg_apply_1") #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat y⟩)] w.m = .ok r →
        ∃ (w' : CW) (p : Nat), w'.m = r.1 ∧ w'.T = p :: Tx ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
          Extends w.view w'.view ∧ CVal ds Cs w' (encY x (F x)) p := by
  intro K
  obtain ⟨t, h1, h2⟩ := hF
  obtain ⟨g, h3, h4⟩ := m.run h1
  have happ : ∀ x, (pureStr (progC ds)).app g (encX x) (encY x (F x)) := fun x => by
    obtain ⟨a, h5, h6⟩ := hX x
    obtain ⟨q, h7, h8⟩ := h2 x a h5
    obtain ⟨v, h9, h10⟩ := m.compat h4 h6 h7
    exact hY _ _ _ _ h8 h10 ▸ h9
  obtain ⟨-, e1, e2⟩ := emitted_weak_counted (RunMor.refl _) H fi fuel n
  refine ⟨g, h3, happ, fun hb hr => ?_, fun x _ _ _ _ _ _ hc hy hT hb hr => ?_⟩
  · obtain ⟨w', p, v, a1, a2, a3, a4, a5, rfl, a7⟩ := e1 h3 hb hr
    exact ⟨w', p, a1, a2, a3, a4, a5, a7⟩
  · obtain ⟨w', p, v, a1, a2, a3, a4, a5, rfl, a7⟩ := e2 (happ x) rfl rfl hc hy hT hb hr
    exact ⟨w', p, a1, a2, a3, a4, a5, a7⟩

/-- **The program.** If the source returns a value with `R`, each run of `main` that succeeds returns one reference `p` to a value with
    `R`. For a program whose result is a function, `R` is `Maps … F`. -/
theorem emitted_realizes (m : RunMor L (pureRun (progC ds) main)) (H : CntLinked T ds Cs Bs main) (fi fuel n : Nat)
    {R : L.str.V → Prop} (hR : ∃ t, L.Res t ∧ R t) {w : CW} {k : Nat} {r : MemoryState × Array RuntimeValue}
    (hb : w.b = costF (progC ds) main [] + k)
    (hrun : knotRC T fi (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr main))) #[] w.m = .ok r) :
    ∃ (w' : CW) (p : Nat) (g : IVal), w'.m = r.1 ∧ w'.T = p :: w.T ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
      Extends w.view w'.view ∧ El m Cs w' R g p := by
  obtain ⟨t, h1, h2⟩ := hR
  obtain ⟨w', p, g, a1, a2, a3, a4, a5, a6, a7⟩ := (emitted_weak_counted m H fi fuel n).2.1 h1 hb hrun
  exact ⟨w', p, g, a1, a2, a3, a4, a5, ⟨t, h2, a6⟩, a7⟩

/-- **A client applies a result.** If `c` represents a realizer of `F` and `y` one of `x`, each run of the application that succeeds
    returns one reference to a realizer of `F x`. If `Y x` is again a type of functions, the theorem applies to the result.

    **If the argument is a function, it is a closure of the same program.** `El` asks for a source value of `L` that the passes relate to
    the λpure value of `y`, and `CVal` asks that each closure in it is one of a declaration in `Cs`, a list of names of `ds`. A closure
    of another module, or code that the client writes itself, does not satisfy this premise. -/
theorem apply_realizes (m : RunMor L (pureRun (progC ds) main)) (H : CntLinked T ds Cs Bs main) (fi fuel n : Nat)
    {X : Type u} {Y : X → Type v} {RX : X → L.str.V → Prop} {RY : ∀ x, Y x → L.str.V → Prop} {F : ∀ x, Y x} {x : X}
    {w : CW} {g b : IVal} {c y k : Nat} {Tx : List Nat} {r : MemoryState × Array RuntimeValue}
    (hc : El m Cs w (Maps L.str RX RY F) g c) (hy : El m Cs w (RX x) b y) (hT : w.T = c :: y :: Tx)
    (hb : w.b = PapBudget (arC ds) (costF (progC ds)) g b + k)
    (hrun : knotRC T fi (fueled fuel (tableC ds Cs Bs)) n (sym "pg_apply_1")
      #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat y⟩)] w.m = .ok r) :
    ∃ (w' : CW) (p : Nat) (v : IVal), w'.m = r.1 ∧ w'.T = p :: Tx ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
      Extends w.view w'.view ∧ El m Cs w' (RY x (F x)) v p := by
  obtain ⟨⟨t, h1, h2⟩, h3⟩ := hc
  obtain ⟨⟨a, h4, h5⟩, h6⟩ := hy
  obtain ⟨q, h7, h8⟩ := h1 x a h4
  obtain ⟨w', p, v, a1, a2, a3, a4, a5, a6, a7⟩ := (emitted_weak_counted m H fi fuel n).2.2 h7 h2 h5 h3 h6 hT hb hrun
  exact ⟨w', p, v, a1, a2, a3, a4, a5, ⟨q, h8, a6⟩, a7⟩

end

/-! ## The runs return -/

section
variable [NumM] [NumRt] {T : MTy → TypeAttr} {ds : List (Decl .impure)} {Cs Bs : List Name} {main : Name} {L : RunStr.{0}}

/-- **The runs return, from one evaluated check.** `h` computes for a given program, start memory and client. The argument `b` represents
    `x`. The conclusion `ClientRuns` has both runs with result `.ok`; the last word represents a realizer of `F x`. -/
theorem client_returns (m : RunMor L (pureRun (progC ds) main)) (H : CntLinked T ds Cs Bs main) {e : CallOracle}
    (he : OLk e (RcMain.Free.restRt NumRt.rt)) {X : Type u} {Y : X → Type v} {RX : X → L.str.V → Prop} {RY : ∀ x, Y x → L.str.V → Prop}
    {F : ∀ x, Y x} (hF : ∃ t, L.Res t ∧ Maps L.str RX RY F t) {x : X} {b : IVal} (hx : ∃ a, RX x a ∧ m.γ a b)
    {fi fuel j n : Nat} {m₀ : MemoryState} (h₀ : HeapInv m₀ ∧ GlobalsOK m₀) {bld : Bld} {B c p : Nat}
    (h : clientB T ds Cs Bs main fi fuel e j n m₀ bld c (fun _ => p) = true) (hbld : ∀ [LiveB], Builds ds Cs bld b B)
    (hb : ∀ g, (pureRun (progC ds) main).Res g → costF (progC ds) main [] + (B + PapBudget (arC ds) (costF (progC ds)) g b) < 2 ^ 32) :
    ∃ g v, (pureRun (progC ds) main).Res g ∧ (∃ t, Maps L.str RX RY F t ∧ m.γ t g) ∧ (∃ q, RY x (F x) q ∧ m.γ q v) ∧
      ClientRuns T ds Cs Bs main fi fuel n m₀ g bld b v := by
  obtain ⟨t, h1, h2⟩ := hF
  obtain ⟨a, h3, h4⟩ := hx
  obtain ⟨g, h5, h6⟩ := m.run h1
  obtain ⟨q, h7, h8⟩ := h2 x a h3
  obtain ⟨v, h9, h10⟩ := m.compat h6 h4 h7
  exact ⟨g, v, h5, ⟨t, h2, h6⟩, ⟨q, h8, h10⟩, clientRuns_of_clientB H he h₀ h h5 h9 hbld (hb g h5)⟩
end

/-! ## First-order results in the returned word -/

section
variable [NumM] [LiveB] {ds : List (Decl .impure)} {Cs : List Name} {w : CW} {p : Nat}

/-- **A constructor without fields and without parameters**: the returned word is the box of its index. A constructor of a type with
    parameters has the erased parameters as fields in the output of pass B, so it is a heap object and this lemma does not apply. -/
theorem read_tag {i : CtorInfo} (h : CVal ds Cs w (.ctor i [] []) p) (h0 : i.size = 0 ∧ i.usize = 0 ∧ i.ssize = 0) :
    p = boxWord i.cidx := by
  obtain ⟨-, -, h3⟩ := h
  rcases RObj_ctorN.mp h3 with h | h
  · exact h.2.2.2.2.2.2
  · have := h.2.2.2.2.2; simp [ctorHasFields, h0] at this
end

end PureVeir.WeakForm
