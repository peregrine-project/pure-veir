module

public import PureVeir.Proof.RcReuse.Own
public import PureVeir.Proof.RcMain.ProgCheckP
public import PureVeir.Proof.ReuseInv.ReuseDecl
public import PureVeir.Proof.ReuseInv.HeaderD
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The counted program with the meaning of the reset and reuse functions

The pass declares the reset and reuse functions with bodies that the emitter replaces; `compileDecl` reads
their signatures only. `progR dr ss` is the program of the counted declarations `dr` with declarations of the
functions `ss` that have the signatures of the pass and the meaning of the emitted functions:

* a reset for `n` fields returns only on a constructor that has the fields in its mask, or on a box, and returns
  the erased value (the token; the pass passes it to a reuse or releases it, nothing else reads it). The
  number of fields may be another than `n`: the emitted function reads it from the header (`skArg`);
* a reuse returns the constructor of its fields; in the mode without a reset (`reuseD`) its first argument
  is a constructor or a box.

The body calls a builtin `semName s`, whose meaning is `semF s`. `callDecl_sem` is the evaluation of a call.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

/-- The emitted functions of reset and reuse: the reset of `n` fields with the mask `M`, the reuse of a
    token, the reuse of an object of any size. -/
inductive Sk
  | reset (n M : Nat)
  | reuse (t n : Nat)
  | reuseD (t n : Nat)
  deriving DecidableEq

/-- The name. -/
def skName : Sk → Name
  | .reset n M => if M = 0 then RCB.resetName n else RCB.resetMName n M
  | .reuse t n => RCB.reuseName t n
  | .reuseD t n => RCB.reuseName t n

/-- The number of parameters. -/
def skArity : Sk → Nat
  | .reset _ _ => 1
  | .reuse _ n => n + 1
  | .reuseD _ n => n + 1

/-- The emitted function (`resetFn_eq`, `resetMFn_eq`, `reuseFn_eq`, `reuseFnD_eq`); the reset and the reuse of an
    object read the number of fields from the header. -/
def skFn : Sk → MFunc
  | .reset n M => resetMLitH (mangle (nameStr (skName (.reset n M)))) n M
  | .reuse t n => reuseLit t n
  | .reuseD t n => reuseLitDH t n

/-- The meaning. The size of the constructor is not asked: the emitted function reads it from the header (`skArg`). -/
def semF : Sk → List IVal → Option IVal
  | .reset n M, vs => match vs with
    | [v] => if skArg n M v then some .erased else none
    | _ => none
  | .reuse t n, vs => match vs with
    | _ :: us => some (.ctor (RCB.reuseCI t n) us [])
    | _ => none
  | .reuseD t n, vs => match vs with
    | v :: us => if skArg 0 0 v then some (.ctor (RCB.reuseCI t n) us []) else none
    | _ => none

theorem semF_reset {n M : Nat} {vs : List IVal} {w : IVal} (h : semF (.reset n M) vs = some w) :
    w = .erased ∧ ∃ v, vs = [v] ∧ skArg n M v = true := by
  simp only [semF] at h
  split at h
  · split at h
    · rename_i v hv; cases h; exact ⟨rfl, v, rfl, hv⟩
    · cases h
  · cases h

theorem semF_reuseD {t n : Nat} {vs : List IVal} {w : IVal} (h : semF (.reuseD t n) vs = some w) :
    ∃ v us, vs = v :: us ∧ skArg 0 0 v = true ∧ w = .ctor (RCB.reuseCI t n) us [] := by
  simp only [semF] at h
  split at h
  · split at h
    · rename_i v us hv; cases h; exact ⟨v, us, rfl, hv, rfl⟩
    · cases h
  · cases h


/-- The builtin that the body calls. -/
def semName (s : Sk) : Name := .str (skName s) "sem"

/-- The parameters. -/
def semPs (s : Sk) : List FVarId := (List.range (skArity s)).map fun i => ⟨.num (skName s ++ `p) i⟩

/-- The declaration: the signature that the pass gives, and a body with the meaning `semF`. -/
def semDecl (s : Sk) : Decl .impure :=
  let r : FVarId := ⟨.str (skName s) "r"⟩
  { name := skName s, levelParams := [], type := RCB.objTy,
    params := ((semPs s).map fun p =>
      ({ fvarId := p, binderName := `p, type := RCB.objTy, borrow := false } : Param .impure)).toArray,
    safe := true, inlineAttr? := none,
    value := .code (.let { fvarId := r, binderName := `r, type := RCB.objTy,
                           value := LetValue.fap (semName s) ((semPs s).map Arg.fvar).toArray } (.return r)) }

/-- **The counted program**: the declarations `dr` and those of the functions `ss`, with the builtins
    `natPrimsC` and the meaning of `ss`. -/
def progR (dr : List (Decl .impure)) (ss : List Sk) : IProg :=
  { decl? := (IProg.ofDecls (dr ++ ss.map semDecl)).decl?,
    prim? := fun f => if f ∈ natPrimsC then impurePrims false f
      else (ss.find? fun s => semName s == f).map fun s => (skArity s, semF s) }

/-- What the check asks of the names of `ss`: the declaration of `s` is found, and so is its meaning. -/
def semOK (dr : List (Decl .impure)) (ss : List Sk) (s : Sk) : Bool :=
  (dr.all fun d => d.name != skName s && d.name != semName s) &&
  (ss.all fun s' => skName s' != semName s) &&
  decide (ss.find? (fun s' => skName s' == skName s) = some s) &&
  decide (ss.find? (fun s' => semName s' == semName s) = some s) && decide (semName s ∉ natPrimsC)

variable {dr : List (Decl .impure)} {ss : List Sk} {s : Sk}

theorem semPs_nodup (s : Sk) : (semPs s).Nodup := by
  refine List.Pairwise.map _ (fun i j hij h => hij ?_) List.nodup_range
  simp only [FVarId.mk.injEq] at h
  exact (Name.num.inj h).2

theorem semDecl_params (s : Sk) : declParams (semDecl s) = semPs s := by
  simp [declParams, semDecl, Function.comp_def]

theorem semPs_length (s : Sk) : (semPs s).length = skArity s := by simp [semPs]

theorem semDecl_size (s : Sk) : (semDecl s).params.size = skArity s := by simp [semDecl, semPs]

theorem progR_sem (h : semOK dr ss s = true) : (progR dr ss).decl? (skName s) = some (semDecl s) := by
  simp only [semOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, -⟩, h2⟩, -⟩, -⟩ := h
  show (dr ++ ss.map semDecl).find? (fun d => d.name == skName s) = _
  rw [List.find?_append, List.find?_eq_none.2 (fun d hd => by simpa using (h1 d hd).1), List.find?_map]
  show ((none : Option _).or ((ss.find? fun s' => skName s' == skName s).map semDecl)) = _
  rw [h2]; rfl

/-- **The evaluation of a call** of a reset or reuse function. -/
theorem callDecl_sem (h : semOK dr ss s = true) {vs : List IVal} (hl : vs.length = skArity s) (n : Nat) :
    callDecl (progR dr ss) (n + 4) (skName s) vs = .ofOption (semF s vs) := by
  have hd := progR_sem h
  simp only [semOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, h3⟩, h4⟩ := h
  have hd0 : (progR dr ss).decl? (semName s) = none := by
    show (dr ++ ss.map semDecl).find? (fun d => d.name == semName s) = _
    rw [List.find?_eq_none]
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · simpa using (h1 d hd).2
    · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hd
      simpa [semDecl] using h2 s' hs'
  have hp0 : (progR dr ss).prim? (semName s) = some (skArity s, semF s) := by
    simp only [progR, h4, ite_false, h3, Option.map_some]
  have hav := argVals_bindParams [] (semPs s) vs (semPs_nodup s) (by rw [semPs_length, hl])
  have hav' : argVals (bindParams [] (semPs s) vs) ((semPs s).map Arg.fvar).toArray = .ok vs := by
    simpa only [argVals] using hav
  have hsz : ((semDecl s).params.size == vs.length) = true := by rw [semDecl_size, hl]; simp
  simp only [callDecl, hd]
  show (if (semDecl s).params.size == vs.length then evalCode _ (n + 3) _ _ else _) = _
  rw [if_pos hsz, semDecl_params]
  simp only [semDecl, evalCode, evalLet, hav', bind, Res.bind, callDecl, hd0, hp0, hl, beq_self_eq_true,
    ite_true]
  cases semF s vs with
  | none => rfl
  | some w => simp [Res.ofOption, IEnv.find?_cons]

/-- A call of a reset or reuse function that returns has the meaning `semF`. -/
theorem callDecl_sem_inv (h : semOK dr ss s = true) {vs : List IVal} {n : Nat} {w : IVal}
    (hc : callDecl (progR dr ss) n (skName s) vs = .ok w) :
    vs.length = skArity s ∧ semF s vs = some w := by
  have hl : vs.length = skArity s := by
    cases n with
    | zero => simp [callDecl] at hc
    | succ n =>
      simp only [callDecl, progR_sem h] at hc
      by_cases hsz : ((semDecl s).params.size == vs.length) = true
      · rw [semDecl_size] at hsz; simpa using (beq_iff_eq.1 hsz).symm
      · have : (semDecl s).value = .code (.let _ _) := rfl
        simp only [this, hsz] at hc
        cases hc
  refine ⟨hl, ?_⟩
  cases hw : semF s vs with
  | none =>
    have h4 := callDecl_sem h hl n
    rw [hw] at h4
    have := callDecl_mono (progR dr ss) hc (by simp) (show n ≤ n + 4 by omega)
    rw [this] at h4; cases h4
  | some w' =>
    have h4 := callDecl_sem h hl n
    rw [hw] at h4
    rw [callDecl_det hc h4]

/-- The signature of a reset or reuse function. -/
theorem sigT_sem (h : semOK dr ss s = true) :
    SigT (progR dr ss) (skName s) (semDecl s) (List.replicate (skArity s) .obj) .obj := by
  have key : ∀ l : List FVarId, (l.map fun p =>
      ({ fvarId := p, binderName := `p, type := RCB.objTy, borrow := false } : Param .impure)).mapM
        (fun p => rtyOf p.type) = .ok (List.replicate l.length .obj) := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.map_cons, List.mapM_cons, ih]; rfl
  refine ⟨progR_sem h, ⟨_, rfl⟩, ?_, rfl⟩
  have := key (semPs s)
  rw [semPs_length] at this
  simpa only [semDecl, List.toList_toArray] using this

/-- The runtime function that `f` is, for the rules of tokens. -/
def spR (ss : List Sk) (f : Name) : Option Sp :=
  match ss.find? fun s => skName s == f with
  | some (.reset n M) => some (.reset n M)
  | some (.reuse t n) => some (.reuse t n)
  | _ => none

theorem spR_reset {f : Name} {n M : Nat} (h : spR ss f = some (.reset n M)) :
    Sk.reset n M ∈ ss ∧ f = skName (.reset n M) := by
  unfold spR at h
  split at h
  · rename_i hf; cases h
    exact ⟨List.mem_of_find?_eq_some hf, by have := List.find?_some hf; exact (beq_iff_eq.1 this).symm⟩
  · cases h
  · cases h

theorem spR_reuse {f : Name} {t n : Nat} (h : spR ss f = some (.reuse t n)) :
    Sk.reuse t n ∈ ss ∧ f = skName (.reuse t n) := by
  unfold spR at h
  split at h
  · cases h
  · rename_i hf; cases h
    exact ⟨List.mem_of_find?_eq_some hf, by have := List.find?_some hf; exact (beq_iff_eq.1 this).symm⟩
  · cases h

/-- A declaration of the counted program is one of `dr` or that of a function of `ss`. -/
theorem progR_decl {f : Name} {fd : Decl .impure} (h : (progR dr ss).decl? f = some fd) :
    (fd ∈ dr ∧ fd.name = f) ∨ ∃ s ∈ ss, fd = semDecl s ∧ f = skName s := by
  obtain ⟨hm, hn⟩ := IProg.ofDecls_decl h
  rcases List.mem_append.1 hm with hm | hm
  · exact .inl ⟨hm, hn⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hm
    exact .inr ⟨s, hs, rfl, hn.symm⟩

end PureVeir.Proof.RcMain.Live.Reu
