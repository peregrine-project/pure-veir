module

public import PureVeir.Proof.RcReuse.Link
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The computed check that a program is the counted form of a source

`simProgB fuel ds dr ss`; `simProgB_sound` gives the premise `PSim` of `callDecl_link`. The fuel bounds the
depth of the code.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

def argEq : Arg .impure → Arg .impure → Bool
  | .fvar x, .fvar y => x == y
  | .erased, .erased => true
  | _, _ => false

theorem argEq_sound {a b : Arg .impure} (h : argEq a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [argEq]

def argsEq : List (Arg .impure) → List (Arg .impure) → Bool
  | [], [] => true
  | a :: as, b :: bs => argEq a b && argsEq as bs
  | _, _ => false

theorem argsEq_sound : ∀ {as bs : List (Arg .impure)}, argsEq as bs = true → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [argsEq] at h
  | _ :: _, [], h => by simp [argsEq] at h
  | a :: as, b :: bs, h => by
    simp only [argsEq, Bool.and_eq_true] at h
    rw [argEq_sound h.1, argsEq_sound h.2]

theorem argsEqA {as bs : Array (Arg .impure)} (h : argsEq as.toList bs.toList = true) : as = bs :=
  Array.toList_inj.1 (argsEq_sound h)

def ciEq (a b : CtorInfo) : Bool :=
  decide (a.name = b.name) && decide (a.cidx = b.cidx) && decide (a.size = b.size) &&
    decide (a.usize = b.usize) && decide (a.ssize = b.ssize)

theorem ciEq_sound {a b : CtorInfo} (h : ciEq a b = true) : a = b := by
  cases a; cases b; simp_all [ciEq]

def litEq : LitValue → LitValue → Bool
  | .nat a, .nat b => a == b
  | .str a, .str b => a == b
  | .uint8 a, .uint8 b => a == b
  | .uint16 a, .uint16 b => a == b
  | .uint32 a, .uint32 b => a == b
  | .uint64 a, .uint64 b => a == b
  | .usize a, .usize b => a == b
  | _, _ => false

theorem litEq_sound {a b : LitValue} (h : litEq a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [litEq]

/-- The check of literals accepts every literal: no class of literals is refused. -/
theorem litEq_self (a : LitValue) : litEq a a = true := by
  cases a <;> simp [litEq]

/-- The check of `NameOK`. -/
def nameOKB (ds dr : List (Decl .impure)) (ss : List Sk) (f : Name) : Bool :=
  decide (f ∈ ds.map (·.name)) ||
    (decide (f ∈ natPrimsC) && ((progC ds).decl? f).isNone && ((progR dr ss).decl? f).isNone)

/-- The check of `LSim`. -/
def lsimB (ds dr : List (Decl .impure)) (ss : List Sk) : LetValue .impure → LetValue .impure → Bool
  | .oproj i x _, .oproj j y _ => i == j && x == y && !isTok x
  | .erased, .erased => true
  | .lit l, .lit l' => litEq l l'
  | .ctor ci as _, .ctor ci' as' _ => ciEq ci ci' && argsEq as.toList as'.toList && as.toList.all argNT
  | .ctor ci as _, .fap g as' _ => as.toList.all argNT &&
      (match as'.toList with | _ :: bs => argsEq bs as.toList | [] => false) &&
      ss.any fun s => decide (skName s = g) && semOK dr ss s &&
        (decide (s = .reuse ci.cidx ci.size) || decide (s = .reuseD ci.cidx ci.size))
  | .fap f as _, .fap f' as' _ => decide (f = f') && argsEq as.toList as'.toList && as.toList.all argNT &&
      nameOKB ds dr ss f
  | .pap f as _, .pap f' as' _ => decide (f = f') && argsEq as.toList as'.toList && as.toList.all argNT &&
      decide (f ∈ ds.map (·.name))
  | .fvar h as, .fvar h' as' => h == h' && !isTok h && argsEq as.toList as'.toList && as.toList.all argNT
  | _, _ => false

variable {ds dr : List (Decl .impure)} {ss : List Sk}

theorem nameOKB_sound {f : Name} (h : nameOKB ds dr ss f = true) : NameOK ds dr ss f := by
  simp only [nameOKB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  exact ⟨h.imp id fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

theorem lsimB_sound {l l' : LetValue .impure} (h : lsimB ds dr ss l l' = true) : LSim ds dr ss l l' := by
  unfold lsimB at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    exact .oproj _ _ h
  · exact .erased
  · rw [litEq_sound h]; exact .lit _
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain rfl := ciEq_sound h1
    obtain rfl := argsEqA h2
    exact .ctor _ _ h3
  · rename_i ci as _ g as' _
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨⟨h1, h2⟩, s, hs, ⟨rfl, h4⟩, h5⟩ := h
    split at h2
    · rename_i a bs he
      exact .reuse _ _ _ a s h1 (by rw [he, argsEq_sound h2]) hs h4 h5
    · cases h2
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, h2⟩, h3⟩, h4⟩ := h
    obtain rfl := argsEqA h2
    exact .fap _ _ h3 (nameOKB_sound h4)
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, h2⟩, h3⟩, h4⟩ := h
    obtain rfl := argsEqA h2
    exact .pap _ _ h3 h4
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h
    obtain rfl := argsEqA h2
    exact .app _ _ h1 h3
  · cases h

/-- The check of `CSim`. -/
def simB (ds dr : List (Decl .impure)) (ss : List Sk) : Nat → Code .impure → Code .impure → Bool
  | 0, _, _ => false
  | n + 1, c, .inc _ _ _ _ k' _ => simB ds dr ss n c k'
  | n + 1, c, .dec _ _ _ _ _ k' _ => simB ds dr ss n c k'
  | n + 1, c, .let d' k' =>
    if isTok d'.fvarId then simB ds dr ss n c k' else
      match c with
      | .let d k => d'.fvarId == d.fvarId && lsimB ds dr ss d.value d'.value && simB ds dr ss n k k'
      | _ => false
  | n + 1, .jp d k, .jp d' k' => d'.fvarId == d.fvarId && jpParams d' == jpParams d &&
      simB ds dr ss n d.value d'.value && simB ds dr ss n k k'
  | n + 1, .cases cs, .cases cs' => cs'.discr == cs.discr && !isTok cs.discr &&
      decide (cs'.alts.toList.map altKind = cs.alts.toList.map altKind) &&
      (cs.alts.toList.zip cs'.alts.toList).all fun q => simB ds dr ss n q.1.getCode q.2.getCode
  | _ + 1, .jmp j as, .jmp j' as' => j == j' && !isTok j && argsEq as.toList as'.toList && as.toList.all argNT
  | _ + 1, .return x, .return x' => x == x' && !isTok x
  | _, _, _ => false

theorem simB_sound : ∀ (n : Nat) {c c' : Code .impure}, simB ds dr ss n c c' = true → CSim ds dr ss c c' := by
  intro n
  induction n with
  | zero => intro c c' h; simp [simB] at h
  | succ n ih =>
    intro c c' h
    unfold simB at h
    split at h
    · cases h
    · rename_i e; cases e; exact .inc _ _ _ _ _ _ _ (ih h)
    · rename_i e; cases e; exact .dec _ _ _ _ _ _ _ _ (ih h)
    · rename_i e; cases e
      split at h
      · rename_i ht; exact .tok _ _ _ ht (ih h)
      · split at h
        · simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact .let _ _ _ _ h.1.1 (lsimB_sound h.1.2) (ih h.2)
        · cases h
    · rename_i e; cases e
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      exact .jp _ _ _ _ h.1.1.1 h.1.1.2 (ih h.1.2) (ih h.2)
    · rename_i e; cases e
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h
      refine .cases _ _ h.1.1.1 h.1.1.2 h.1.2 fun i a a' h1 h2 => ih (h.2 (a, a') ?_)
      exact List.mem_of_getElem? (i := i) (by rw [List.getElem?_zip_eq_some]; exact ⟨h1, h2⟩)
    · rename_i e; cases e
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h
      obtain rfl := argsEqA h2
      exact .jmp _ _ h1 h3
    · rename_i e; cases e
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨rfl, h1⟩ := h
      exact .ret _ h1
    · cases h

/-- **The check of the programs.** -/
def simProgB (fuel : Nat) (ds dr : List (Decl .impure)) (ss : List Sk) : Bool :=
  ds.all fun d₀ => match (progC ds).decl? d₀.name, (progR dr ss).decl? d₀.name with
    | some d, some d' => match d.value, d'.value with
      | .code b, .code b' => declParams d' == declParams d && decide (d'.params.size = d.params.size) &&
          simB ds dr ss fuel b b'
      | _, _ => false
    | _, _ => false

theorem simProgB_sound {fuel : Nat} (h : simProgB fuel ds dr ss = true) : PSim ds dr ss := by
  refine ⟨fun f hf => ?_⟩
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hf
  have h := List.all_eq_true.1 h d₀ hd₀
  split at h
  · rename_i d d' e1 e2
    split at h
    · rename_i b b' e3 e4
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      exact ⟨d, d', b, b', e1, e2, e3, e4, h.1.1, h.1.2, simB_sound _ h.2⟩
    · cases h
  · cases h

end PureVeir.Proof.RcMain.Live.Reu
