module

public import PureVeir.Compiler.RCReuse
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic
import all Lean.Expr

/-!
# The counting stage in polynomial time

The passes of `RC`, `RCBorrow` and `RCReuse` take exponential time in the nesting of join points:
`RC.fv` returns the free variables with repetitions, and each `jmp j` inserts the whole list of the
body of `j`. The passes only ask whether a variable is in the list. This module has the same passes
with

* `fvD`: the free variables without repetitions (`mem_fvD`: the same members as `fv`);
* `rcCodeF`, `rcCodeBF`: `rcCode`, `rcCodeB` with `fvD`, computed once for each use;
* `rrSF`: `rrS` with one call for each alternative; the text of `rrS` has two equal calls, which cost
  nothing in the measurements (compiled code), but would double at each nested `cases` if evaluated
  as written;
* `rrDF`: `rrD` in one traversal, which carries whether `z` is free (`occ`) instead of a list;
* `rrCodeF`: `rrCode` with these;
* `memoP P fs`: `P` with the declarations of `fs` computed once: a program after a pass is a function,
  and every lookup of a declaration runs the pass again.

Each is proved equal to the present definition. The emitters are in `EmitFast.lean`.
-/

@[expose] public section

namespace PureVeir.Compiler.RC

open Lean Lean.Compiler.LCNF PureVeir.Impure

/-- The equality test of variables is equality (`PureVeir.Proof.Gen` has it as an instance). -/
theorem fvarId_lawful : LawfulBEq FVarId where
  eq_of_beq {a b} h := by
    cases a with | mk a => cases b with | mk b =>
    have h' : (a == b) = true := h
    rw [eq_of_beq h']
  rfl {a} := by cases a with | mk a => exact (beq_self_eq_true a : (a == a) = true)

attribute [local instance] fvarId_lawful

/-! ## Free variables without repetitions -/

/-- The union: the elements of `xs` that are not yet in `acc` in front of `acc`. -/
def uni (xs acc : List FVarId) : List FVarId :=
  xs.foldr (fun x a => if a.contains x then a else x :: a) acc

/-- `fv` without repetitions. -/
def fvD (J : FVarId → List FVarId) : Code .impure → List FVarId
  | .let d k => uni (letVars d.value) ((fvD J k).filter (· != d.fvarId))
  | .jp d k =>
    let b := (fvD J d.value).filter fun x => !(d.params.toList.any (·.fvarId == x))
    fvD (fun j => if j == d.fvarId then b else J j) k
  | .jmp j args => uni (argsVars args) (uni (J j) [])
  | .cases cs => uni [cs.discr] (cs.alts.attach.toList.foldr (fun ⟨a, _⟩ acc => uni (fvD J a.getCode) acc) [])
  | .return x => [x]
  | .unreach _ => []
  | .uset x _ y k _ => uni [x, y] (fvD J k)
  | .sset x _ _ y _ k _ => uni [x, y] (fvD J k)
  | .inc x _ _ _ k _ | .dec x _ _ _ _ k _ => uni [x] (fvD J k)
  | .oset x _ y k _ => uni (x :: argVars y) (fvD J k)
  | .setTag x _ k _ | .del x k _ => uni [x] (fvD J k)
  | .fun _ k _ => fvD J k
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

theorem mem_uni {x : FVarId} : ∀ {xs acc : List FVarId}, x ∈ uni xs acc ↔ x ∈ xs ∨ x ∈ acc
  | [], acc => by simp [uni]
  | y :: xs, acc => by
    have ih := mem_uni (x := x) (xs := xs) (acc := acc)
    simp only [uni, List.foldr_cons] at ih ⊢
    split
    · rename_i h
      have h := List.contains_iff_mem.1 h
      rw [ih, List.mem_cons]
      constructor
      · rintro (h | h) <;> simp [h]
      · rintro ((h' | h') | h')
        · subst h'; exact ih.1 h
        · exact .inl h'
        · exact .inr h'
    · simp only [List.mem_cons, ih, or_assoc]

theorem mem_unis {β : Type} {x : FVarId} (f : β → List FVarId) : ∀ {l : List β},
    x ∈ l.foldr (fun a acc => uni (f a) acc) [] ↔ ∃ a ∈ l, x ∈ f a
  | [] => by simp
  | a :: l => by
    rw [List.foldr_cons, mem_uni, mem_unis f]; simp

/-- **`fvD` has the members of `fv`.** -/
theorem mem_fvD {x : FVarId} : ∀ (c : Code .impure) {J J' : FVarId → List FVarId},
    (∀ j y, y ∈ J j ↔ y ∈ J' j) → (x ∈ fvD J c ↔ x ∈ fv J' c)
  | .let d k, J, J', h => by
    rw [fvD, fv, mem_uni, List.mem_append, List.mem_filter, List.mem_filter, mem_fvD k h]
  | .jp d k, J, J', h => by
    rw [fvD, fv]
    refine mem_fvD k fun j y => ?_
    split
    · rw [List.mem_filter, List.mem_filter, mem_fvD d.value h]
    · exact h j y
  | .jmp j args, J, J', h => by
    rw [fvD, fv, mem_uni, mem_uni, List.mem_append, h]; simp
  | .cases cs, J, J', h => by
    rw [fvD, fv, mem_uni, List.mem_singleton, List.mem_cons, List.mem_flatMap]
    refine or_congr Iff.rfl ?_
    refine (mem_unis (fun a : { x // x ∈ cs.alts } => fvD J a.1.getCode)).trans ?_
    refine exists_congr fun a => and_congr Iff.rfl ?_
    exact mem_fvD a.1.getCode h
  | .return y, J, J', h => by rw [fvD, fv]
  | .unreach _, J, J', h => by rw [fvD, fv]
  | .uset a _ b k _, J, J', h => by rw [fvD, fv, mem_uni, mem_fvD k h]; simp [or_assoc]
  | .sset a _ _ b _ k _, J, J', h => by rw [fvD, fv, mem_uni, mem_fvD k h]; simp [or_assoc]
  | .inc a _ _ _ k _, J, J', h => by rw [fvD, fv, mem_uni, mem_fvD k h]; simp
  | .dec a _ _ _ _ k _, J, J', h => by rw [fvD, fv, mem_uni, mem_fvD k h]; simp
  | .oset a _ b k _, J, J', h => by rw [fvD, fv, mem_uni, mem_fvD k h]; simp [or_assoc]
  | .setTag a _ k _, J, J', h => by rw [fvD, fv, mem_uni, mem_fvD k h]; simp
  | .del a k _, J, J', h => by rw [fvD, fv, mem_uni, mem_fvD k h]; simp
  | .fun _ _ p, _, _, _ => nomatch p
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem a.2; have := Alt.sizeOf_getCode_lt a.1
       have := Cases.sizeOf_alts_lt cs; omega)

theorem contains_congr {A B : List FVarId} (h : ∀ x, x ∈ A ↔ x ∈ B) (x : FVarId) :
    A.contains x = B.contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, h]

/-- `live` without repetitions. -/
def liveD (C : Ctx) (c : Code .impure) : List FVarId := fvD C.jpFV c

theorem liveD_contains (C : Ctx) (c : Code .impure) (x : FVarId) :
    (liveD C c).contains x = (live C c).contains x :=
  contains_congr (fun _ => mem_fvD c fun _ _ => Iff.rfl) x

theorem filter_contains (p : FVarId → Bool) {A B : List FVarId}
    (h : ∀ x, A.contains x = B.contains x) (x : FVarId) :
    (A.filter p).contains x = (B.filter p).contains x := by
  have h := h x
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem] at h ⊢
  rw [List.mem_filter, List.mem_filter, h]

/-! ## The owned pass -/

/-- `rcCode` with `liveD`. -/
def rcCodeF (C : Ctx) (Δ : List FVarId) : Code .impure → Code .impure
  | .let d k =>
    let Lk := liveD C k
    let cons := consumed C d.value
    let consD := cons.eraseDups
    let pre := consD.filterMap fun x =>
      if Δ.contains x then some (x, count cons x + (if Lk.contains x then 1 else 0) - 1) else none
    let dead := Δ.filter fun x => !(Lk.contains x) && !(consD.contains x)
    let y := d.fvarId
    let isProj := match d.value with | .oproj .. => true | _ => false
    let yOwned := C.isObj y && Lk.contains y
    let Δ' := (Δ.filter fun x => Lk.contains x) ++ (if yOwned then [y] else [])
    let post : Code .impure → Code .impure := fun k => initAfter C y d.value (
      let k := decs dead k
      if C.isObj y && !Lk.contains y && !isProj then mkDec y k
      else if isProj && yOwned then mkInc y 1 k else k)
    incs pre (.let d (post (rcCodeF C Δ' k)))
  | .jp d k =>
    let lb := liveD C d.value
    let b := lb.filter fun x => !(d.params.toList.any (·.fvarId == x))
    let own := Δ.filter fun x => b.contains x
    let ps := objParams C d.params
    let C' := { C with jps := (d.fvarId, d.params.toList.map (fun p => C.isObj p.fvarId), own) :: C.jps }
    let body := decs (ps.filter fun x => !(lb.contains x))
      (rcCodeF C (own ++ ps.filter fun x => lb.contains x) d.value)
    .jp (funWith d body) (rcCodeF C' Δ k)
  | .jmp j args =>
    settle Δ (ownedArgs C (C.jpObj j) args ++ C.jpFV j) (.jmp j args)
  | .cases cs =>
    .cases (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ =>
      let la := liveD C a.getCode
      let Δa := Δ.filter fun x => la.contains x
      altWith a (decs (Δ.filter fun x => !(la.contains x)) (rcCodeF C Δa a.getCode))))
  | .return x => settle Δ (if C.isObj x then [x] else []) (.return x)
  | .unreach ty => .unreach ty
  | .uset x i y k h =>
    let Lk := liveD C k
    .uset x i y (decs (Δ.filter fun z => !(Lk.contains z)) (rcCodeF C (Δ.filter Lk.contains) k)) h
  | .sset x i off y ty k h =>
    let Lk := liveD C k
    .sset x i off y ty
      (decs (Δ.filter fun z => !(Lk.contains z)) (rcCodeF C (Δ.filter Lk.contains) k)) h
  | c => c
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- **`rcCodeF` is `rcCode`.** -/
theorem rcCodeF_eq : ∀ (c : Code .impure) (C : Ctx) (Δ : List FVarId), rcCodeF C Δ c = rcCode C Δ c
  | .let d k, C, Δ => by
    rw [rcCodeF, rcCode]
    simp only [liveD_contains, rcCodeF_eq k]
    rfl
  | .jp d k, C, Δ => by
    rw [rcCodeF, rcCode]
    simp only [liveD_contains, filter_contains _ (liveD_contains C d.value), rcCodeF_eq d.value,
      rcCodeF_eq k]
  | .jmp j args, C, Δ => by rw [rcCodeF, rcCode]
  | .cases cs, C, Δ => by
    rw [rcCodeF, rcCode]
    congr 2
    apply Array.map_congr_left
    intro a _
    simp only [liveD_contains, rcCodeF_eq a.1.getCode]
  | .return x, C, Δ => by rw [rcCodeF, rcCode]
  | .unreach _, C, Δ => by rw [rcCodeF, rcCode]
  | .uset x i y k h, C, Δ => by
    rw [rcCodeF, rcCode]
    simp only [liveD_contains, rcCodeF_eq k, funext (liveD_contains C k)]
  | .sset x i off y ty k h, C, Δ => by
    rw [rcCodeF, rcCode]
    simp only [liveD_contains, rcCodeF_eq k, funext (liveD_contains C k)]
  | .inc .., C, Δ | .dec .., C, Δ | .oset .., C, Δ | .setTag .., C, Δ | .del .., C, Δ
  | .fun .., C, Δ => by rw [rcCodeF, rcCode] <;> intros <;> contradiction
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem a.2; have := Alt.sizeOf_getCode_lt a.1
       have := Cases.sizeOf_alts_lt cs; omega)

/-- `rcDecl` with `rcCodeF`. -/
def rcDeclF (P : IProg) (d : Decl .impure) (init : Bool := false) : Decl .impure :=
  match d.value with
  | .code b =>
    let C := declCtx P d init
    let ps := objParams C d.params
    let lb := liveD C b
    { d with value := .code (decs (ps.filter fun x => !(lb.contains x))
        (rcCodeF C (ps.filter fun x => lb.contains x) b)) }
  | .extern _ => d

theorem rcDeclF_eq (P : IProg) (d : Decl .impure) (init : Bool) :
    rcDeclF P d init = rcDecl P d init := by
  unfold rcDeclF rcDecl
  split
  · rename_i h; simp only [liveD_contains, rcCodeF_eq, h]
  · rename_i h; simp only [h]

/-- `rcProg` with `rcDeclF`. -/
def rcProgF (P : IProg) (init : Bool := false) : IProg :=
  { P with decl? := fun f => (P.decl? f).map (rcDeclF P · init) }

theorem rcProgF_eq (P : IProg) (init : Bool) : rcProgF P init = rcProg P init := by
  unfold rcProgF rcProg; simp only [rcDeclF_eq]

/-! ## The declarations of a program computed once -/

/-- The declarations of `fs`, computed once. -/
def memoTab (P : IProg) (fs : List Name) : Std.HashMap Name (Option (Decl .impure)) :=
  fs.foldl (fun m f => m.insert f (P.decl? f)) {}

/-- `P` with the declarations of `fs` computed once, when the program is built. -/
def memoP (P : IProg) (fs : List Name) : IProg :=
  let m := memoTab P fs
  { P with decl? := fun f => match m[f]? with | some r => r | none => P.decl? f }

theorem memoTab_get (P : IProg) (fs : List Name) {f : Name} {r : Option (Decl .impure)}
    (h : (memoTab P fs)[f]? = some r) : r = P.decl? f := by
  suffices ∀ (fs : List Name) (m : Std.HashMap Name (Option (Decl .impure))),
      (∀ g r, m[g]? = some r → r = P.decl? g) →
      ∀ g r, (fs.foldl (fun m f => m.insert f (P.decl? f)) m)[g]? = some r → r = P.decl? g from
    this fs {} (by simp) f r h
  intro fs
  induction fs with
  | nil => intro m hm; exact hm
  | cons a fs ih =>
    intro m hm
    refine ih _ fun g r hg => ?_
    rw [Std.HashMap.getElem?_insert] at hg
    split at hg
    · rename_i hag
      rw [← eq_of_beq hag]; exact (Option.some.inj hg).symm
    · exact hm g r hg

/-- **`memoP P fs` is `P`.** -/
theorem memoP_eq (P : IProg) (fs : List Name) : memoP P fs = P := by
  unfold memoP
  cases P with
  | mk decl prim =>
    simp only [IProg.mk.injEq, and_true]
    funext f
    split
    · rename_i r h; exact memoTab_get _ _ h
    · rfl

end PureVeir.Compiler.RC

namespace PureVeir.Compiler.RCB

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.RC

attribute [local instance] fvarId_lawful

/-! ## The pass with borrowed variables -/

/-- `rcCodeB` with `liveD`. -/
def rcCodeBF (C : CtxB) (Δ : List FVarId) : Code .impure → Code .impure
  | .let d k =>
    let Lk := liveD C.toCtx k
    let cons := consumed C.toCtx d.value
    let consD := cons.eraseDups
    let bu := borUses C d.value
    let pre := consD.filterMap fun x =>
      if Δ.contains x then
        some (x, count cons x + (if Lk.contains x || bu.contains x then 1 else 0) - 1)
      else if C.bor.contains x then some (x, count cons x) else none
    let dead := Δ.filter fun x => !(Lk.contains x) && (!(consD.contains x) || bu.contains x)
    let y := d.fvarId
    let isProj := match d.value with | .oproj .. => true | _ => false
    let yBor := C.projB && C.isObj y && match d.value with
      | .oproj _ x _ => C.bor.contains x
      | _ => false
    let yOwned := C.isObj y && Lk.contains y && !yBor
    let Δ' := (Δ.filter fun x => Lk.contains x) ++ (if yOwned then [y] else [])
    let C' : CtxB := if yBor then { C with bor := y :: C.bor } else C
    let post : Code .impure → Code .impure := fun k => initAfter C.toCtx y d.value (
      let k := decs dead k
      if C.isObj y && !Lk.contains y && !isProj then mkDec y k
      else if isProj && yOwned then mkInc y 1 k else k)
    incs pre (.let d (post (rcCodeBF C' Δ' k)))
  | .jp d k =>
    let lb := liveD C.toCtx d.value
    let b := lb.filter fun x => !(d.params.toList.any (·.fvarId == x))
    let own := Δ.filter fun x => b.contains x
    let ps := objParams C.toCtx d.params
    let C' : CtxB := { C with jps := (d.fvarId, d.params.toList.map (fun p => C.isObj p.fvarId), own) :: C.jps }
    let body := decs (ps.filter fun x => !(lb.contains x))
      (rcCodeBF C (own ++ ps.filter fun x => lb.contains x) d.value)
    .jp (funWith d body) (rcCodeBF C' Δ k)
  | .jmp j args =>
    settleB C Δ (ownedArgs C.toCtx (C.jpObj j) args ++ C.jpFV j) (.jmp j args)
  | .cases cs =>
    .cases (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ =>
      let la := liveD C.toCtx a.getCode
      let Δa := Δ.filter fun x => la.contains x
      altWith a (decs (Δ.filter fun x => !(la.contains x)) (rcCodeBF C Δa a.getCode))))
  | .return x => settleB C Δ (if C.isObj x then [x] else []) (.return x)
  | .unreach ty => .unreach ty
  | .uset x i y k h =>
    let Lk := liveD C.toCtx k
    .uset x i y (decs (Δ.filter fun z => !(Lk.contains z)) (rcCodeBF C (Δ.filter Lk.contains) k)) h
  | .sset x i off y ty k h =>
    let Lk := liveD C.toCtx k
    .sset x i off y ty
      (decs (Δ.filter fun z => !(Lk.contains z)) (rcCodeBF C (Δ.filter Lk.contains) k)) h
  | c => c
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- **`rcCodeBF` is `rcCodeB`.** -/
theorem rcCodeBF_eq : ∀ (c : Code .impure) (C : CtxB) (Δ : List FVarId),
    rcCodeBF C Δ c = rcCodeB C Δ c
  | .let d k, C, Δ => by
    rw [rcCodeBF, rcCodeB]
    simp only [liveD_contains, rcCodeBF_eq k]
    rfl
  | .jp d k, C, Δ => by
    rw [rcCodeBF, rcCodeB]
    simp only [liveD_contains, filter_contains _ (liveD_contains C.toCtx d.value),
      rcCodeBF_eq d.value, rcCodeBF_eq k]
  | .jmp j args, C, Δ => by rw [rcCodeBF, rcCodeB]
  | .cases cs, C, Δ => by
    rw [rcCodeBF, rcCodeB]
    congr 2
    apply Array.map_congr_left
    intro a _
    simp only [liveD_contains, rcCodeBF_eq a.1.getCode]
  | .return x, C, Δ => by rw [rcCodeBF, rcCodeB]
  | .unreach _, C, Δ => by rw [rcCodeBF, rcCodeB]
  | .uset x i y k h, C, Δ => by
    rw [rcCodeBF, rcCodeB]
    simp only [liveD_contains, rcCodeBF_eq k, funext (liveD_contains C.toCtx k)]
  | .sset x i off y ty k h, C, Δ => by
    rw [rcCodeBF, rcCodeB]
    simp only [liveD_contains, rcCodeBF_eq k, funext (liveD_contains C.toCtx k)]
  | .inc .., C, Δ | .dec .., C, Δ | .oset .., C, Δ | .setTag .., C, Δ | .del .., C, Δ
  | .fun .., C, Δ => by rw [rcCodeBF, rcCodeB] <;> intros <;> contradiction
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem a.2; have := Alt.sizeOf_getCode_lt a.1
       have := Cases.sizeOf_alts_lt cs; omega)

/-- `rcDeclB` with `rcCodeBF`. -/
def rcDeclBF (P : IProg) (S : Sig) (d : Decl .impure) (init : Bool := false) (projB : Bool := true) :
    Decl .impure :=
  match d.value with
  | .code b =>
    let C := declCtxB P S d init projB
    let ps := (objParams C.toCtx d.params).filter fun x => !C.bor.contains x
    let lb := liveD C.toCtx b
    { d with value := .code (decs (ps.filter fun x => !(lb.contains x))
        (rcCodeBF C (ps.filter fun x => lb.contains x) b)) }
  | .extern _ => d

theorem rcDeclBF_eq (P : IProg) (S : Sig) (d : Decl .impure) (init projB : Bool) :
    rcDeclBF P S d init projB = rcDeclB P S d init projB := by
  unfold rcDeclBF rcDeclB
  split
  · rename_i h; simp only [liveD_contains, rcCodeBF_eq, h]
  · rename_i h; simp only [h]

/-- `rcProgB` with `rcDeclBF`. -/
def rcProgBF (P : IProg) (S : Sig) (init : Bool := false) (projB : Bool := true) : IProg :=
  { P with decl? := fun f => (P.decl? f).map (rcDeclBF P S · init projB) }

theorem rcProgBF_eq (P : IProg) (S : Sig) (init projB : Bool) :
    rcProgBF P S init projB = rcProgB P S init projB := by
  unfold rcProgBF rcProgB; simp only [rcDeclBF_eq]

/-! ## Reset and reuse -/

/-- `jmpsTo` without a traversal when `B` is empty. -/
def jmpsToF (B : List FVarId) (c : Code .impure) : Bool := !B.isEmpty && jmpsTo B c

theorem jmpsToF_eq (B : List FVarId) (c : Code .impure) : jmpsToF B c = jmpsTo B c := by
  unfold jmpsToF
  cases B with
  | nil => rw [jmpsTo_nil]; rfl
  | cons => rfl

/-- `rrS` with one call for each alternative. -/
def rrSF (jr : Bool) (w : FVarId) (n : Nat) (B : List FVarId) : Code .impure → Code .impure × Bool
  | .let d k =>
    match d.value with
    | .ctor ci args _ =>
      if ci.size == n && ci.usize == 0 && ci.ssize == 0 && ci.cidx < 245 && !jmpsToF B k then
        (.let { d with value := .fap (reuseName ci.cidx n) (#[.fvar w] ++ args) } k, true)
      else let r := rrSF jr w n B k; (.let d r.1, r.2)
    | _ => let r := rrSF jr w n B k; (.let d r.1, r.2)
  | .jp d k =>
    let b := if jr then rrSF jr w n B d.value else (d.value, false)
    let r := rrSF jr w n (needJ (b.2 || jmpsToF B d.value) d.fvarId B) k
    (.jp (funWith d b.1) r.1, b.2 || r.2)
  | .cases cs =>
    let rs := cs.alts.attach.map fun ⟨a, _⟩ => let r := rrSF jr w n B a.getCode; (altWith a r.1, r.2)
    (.cases (cs.updateAlts (rs.map (·.1))), rs.any (·.2))
  | c => (c, false)
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- **`rrSF` is `rrS`.** -/
theorem rrSF_eq (jr : Bool) (w : FVarId) (n : Nat) : ∀ (c : Code .impure) (B : List FVarId), rrSF jr w n B c = rrS jr w n B c
  | .let d k, B => by rw [rrSF, rrS]; simp only [rrSF_eq jr w n k, jmpsToF_eq]; rfl
  | .jp d k, B => by rw [rrSF, rrS]; simp only [rrSF_eq jr w n k, rrSF_eq jr w n d.value, jmpsToF_eq]
  | .cases cs, B => by
    rw [rrSF, rrS]
    have : (cs.alts.attach.map fun ⟨a, _⟩ => let r := rrSF jr w n B a.getCode; (altWith a r.1, r.2)) =
        cs.alts.attach.map fun ⟨a, _⟩ => (altWith a (rrS jr w n B a.getCode).1, (rrS jr w n B a.getCode).2) := by
      apply Array.map_congr_left
      intro a _
      simp only [rrSF_eq jr w n a.1.getCode]
    simp only [this]
  | .jmp .., _ | .return .., _ | .unreach .., _ | .uset .., _ | .sset .., _ | .inc .., _ | .dec .., _
  | .oset .., _ | .setTag .., _ | .del .., _ | .fun .., _ => by rw [rrSF, rrS] <;> intros <;> contradiction
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem a.2; have := Alt.sizeOf_getCode_lt a.1
       have := Cases.sizeOf_alts_lt cs; omega)

/-- `tryReset` with `rrSF`. -/
def tryResetF (chk : Bool) (z : FVarId) (n : Nat) (c : Code .impure) (rrd : RMode := false) :
    Code .impure :=
  if rrd.d then (rrSF rrd.jp z n [] c).1 else
  let w : FVarId := ⟨.str z.name "rcbw"⟩
  let (c', found) := rrSF rrd.jp w n [] c
  if found then
    if chk then
      let bs : List FVarId := (List.range n).map fun i => ⟨.num (.str z.name "rcbb") i⟩
      let args : Array (Arg .impure) := #[.fvar z] ++ (bs.map Arg.fvar).toArray
      let dw : LetDecl .impure :=
        { fvarId := w, binderName := `w, type := objTy, value := LetValue.fap (resetTName n) args }
      let erasedDecl (b : FVarId) : LetDecl .impure :=
        { fvarId := b, binderName := `b, type := objTy, value := LetValue.erased }
      bs.foldr (fun b k => .let (erasedDecl b) k) (.let dw c')
    else
      .let { fvarId := w, binderName := `w, type := objTy, value := .fap (resetName n) #[.fvar z] } c'
  else c

theorem tryResetF_eq (chk : Bool) (z : FVarId) (n : Nat) (c : Code .impure) (rrd : RMode) :
    tryResetF chk z n c rrd = tryReset chk z n c rrd := by
  unfold tryResetF tryReset; simp only [rrSF_eq]

/-- Whether `z` is free in code; `J j`: whether it is free in the body of the join point `j`. -/
def occ (z : FVarId) (J : FVarId → Bool) : Code .impure → Bool
  | .let d k => (letVars d.value).contains z || (z != d.fvarId && occ z J k)
  | .jp d k =>
    let b := !(d.params.toList.any (·.fvarId == z)) && occ z J d.value
    occ z (fun j => if j == d.fvarId then b else J j) k
  | .jmp j args => (argsVars args).contains z || J j
  | .cases cs => z == cs.discr || cs.alts.attach.any fun ⟨a, _⟩ => occ z J a.getCode
  | .return x => z == x
  | .unreach _ => false
  | .uset x _ y k _ => z == x || z == y || occ z J k
  | .sset x _ _ y _ k _ => z == x || z == y || occ z J k
  | .inc x _ _ _ k _ | .dec x _ _ _ _ k _ => z == x || occ z J k
  | .oset x _ y k _ => z == x || (argVars y).contains z || occ z J k
  | .setTag x _ k _ | .del x k _ => z == x || occ z J k
  | .fun _ k _ => occ z J k
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- **`occ` is membership in `fv`.** -/
theorem occ_eq (z : FVarId) : ∀ (c : Code .impure) {J : FVarId → Bool} {J' : FVarId → List FVarId},
    (∀ j, J j = (J' j).contains z) → occ z J c = (fv J' c).contains z
  | .let d k, J, J', h => by
    rw [occ, fv, occ_eq z k h, Bool.eq_iff_iff]
    simp [List.mem_filter, and_comm]
  | .jp d k, J, J', h => by
    rw [occ, fv]
    refine occ_eq z k fun j => ?_
    split
    · rw [occ_eq z d.value h, Bool.eq_iff_iff]
      simp [List.mem_filter, and_comm]
    · exact h j
  | .jmp j args, J, J', h => by
    rw [occ, fv, h, Bool.eq_iff_iff]; simp
  | .cases cs, J, J', h => by
    rw [occ, fv, List.contains_cons]
    congr 1
    rw [Bool.eq_iff_iff, Array.any_eq_true', List.contains_iff_mem, List.mem_flatMap]
    refine exists_congr fun a => and_congr (by simp [a.2]) ?_
    show occ z J a.1.getCode = true ↔ _
    rw [occ_eq z a.1.getCode h, List.contains_iff_mem]
  | .return y, J, J', h => by rw [occ, fv]; simp
  | .unreach _, J, J', h => by rw [occ, fv]; simp
  | .uset a _ b k _, J, J', h => by rw [occ, fv, occ_eq z k h]; simp [Bool.or_assoc]
  | .sset a _ _ b _ k _, J, J', h => by rw [occ, fv, occ_eq z k h]; simp [Bool.or_assoc]
  | .inc a _ _ _ k _, J, J', h => by rw [occ, fv, occ_eq z k h]; simp
  | .dec a _ _ _ _ k _, J, J', h => by rw [occ, fv, occ_eq z k h]; simp
  | .oset a _ b k _, J, J', h => by
    rw [occ, fv, occ_eq z k h, Bool.eq_iff_iff]; simp [or_assoc]
  | .setTag a _ k _, J, J', h => by rw [occ, fv, occ_eq z k h]; simp
  | .del a k _, J, J', h => by rw [occ, fv, occ_eq z k h]; simp
  | .fun _ _ p, _, _, _ => nomatch p
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem a.2; have := Alt.sizeOf_getCode_lt a.1
       have := Cases.sizeOf_alts_lt cs; omega)

/-- `rrD` in one traversal: whether `z` is free in the code, and the code with the resets (computed
    when it is asked for). -/
def rrDF (chk : Bool) (z : FVarId) (n : Nat) (rrd : RMode) (J : FVarId → Bool) :
    Code .impure → Bool × (Unit → Code .impure)
  | .let d k =>
    let r := rrDF chk z n rrd J k
    let u := (letVars d.value).contains z
    (u || (z != d.fvarId && r.1), fun _ =>
      if takes z d.value then .let d k
      else if u || r.1 then .let d (r.2 ()) else tryResetF chk z n (.let d k) rrd)
  | .jp d k =>
    let v := rrDF chk z n rrd J d.value
    let b := !(d.params.toList.any (·.fvarId == z)) && v.1
    let r := rrDF chk z n rrd (fun j => if j == d.fvarId then b else J j) k
    (r.1, fun _ => if b then if rrd.jp then .jp (funWith d (v.2 ())) (r.2 ()) else .jp d k
      else if !rrd.jp || r.1 then .jp d (r.2 ())
      else tryResetF chk z n (.jp d k) rrd)
  | .cases cs =>
    let rs := cs.alts.attach.map fun ⟨a, _⟩ => (a, rrDF chk z n rrd J a.getCode)
    let o := z == cs.discr || rs.any (·.2.1)
    (o, fun _ => if !rrd.jp || o then .cases (cs.updateAlts (rs.map fun r => altWith r.1 (r.2.2 ())))
      else tryResetF chk z n (.cases cs) rrd)
  | c =>
    let o := occ z J c
    (o, fun _ => if o then c else tryResetF chk z n c rrd)
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

theorem rrDF_fst (chk : Bool) (z : FVarId) (n : Nat) (rrd : RMode) : ∀ (c : Code .impure)
    (J : FVarId → Bool), (rrDF chk z n rrd J c).1 = occ z J c
  | .let d k, J => by rw [rrDF, occ, ← rrDF_fst chk z n rrd k]
  | .jp d k, J => by rw [rrDF, occ, ← rrDF_fst chk z n rrd k, ← rrDF_fst chk z n rrd d.value]
  | .cases cs, J => by
    rw [rrDF, occ]
    dsimp only
    congr 1
    rw [Bool.eq_iff_iff, Array.any_eq_true', Array.any_eq_true']
    constructor
    · rintro ⟨r, hr, h⟩
      obtain ⟨a, ha, rfl⟩ := Array.mem_map.1 hr
      exact ⟨a, ha, by rw [← rrDF_fst chk z n rrd a.1.getCode]; exact h⟩
    · rintro ⟨a, ha, h⟩
      refine ⟨_, Array.mem_map.2 ⟨a, ha, rfl⟩, ?_⟩
      exact (rrDF_fst chk z n rrd a.1.getCode J).trans h
  | .jmp .., J | .return .., J | .unreach .., J | .uset .., J | .sset .., J | .inc .., J
  | .dec .., J | .oset .., J | .setTag .., J | .del .., J | .fun .., J => by
    rw [rrDF] <;> intros <;> contradiction
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem a.2; have := Alt.sizeOf_getCode_lt a.1
       have := Cases.sizeOf_alts_lt cs; omega)

/-- **`rrDF` is `rrD`.** -/
theorem rrDF_eq (chk : Bool) (z : FVarId) (n : Nat) (rrd : RMode) : ∀ (c : Code .impure)
    {J : FVarId → Bool} {J' : FVarId → List FVarId}, (∀ j, J j = (J' j).contains z) →
    (rrDF chk z n rrd J c).2 () = rrD chk z n J' rrd c
  | .let d k, J, J', h => by
    rw [rrDF, rrD]
    simp only [rrDF_fst, occ_eq z k h, rrDF_eq chk z n rrd k h, tryResetF_eq]
  | .jp d k, J, J', h => by
    have hb : (!(d.params.toList.any (·.fvarId == z)) && occ z J d.value) =
        ((fv J' d.value).filter fun x => !(d.params.toList.any (·.fvarId == x))).contains z := by
      rw [occ_eq z d.value h, Bool.eq_iff_iff]
      simp [List.mem_filter, and_comm]
    have hJ : ∀ j, (if j == d.fvarId then
          ((fv J' d.value).filter fun x => !(d.params.toList.any (·.fvarId == x))).contains z else J j) =
        ((fun j => if j == d.fvarId then
          (fv J' d.value).filter fun x => !(d.params.toList.any (·.fvarId == x)) else J' j) j).contains z := by
      intro j
      dsimp only
      split
      · rfl
      · exact h j
    rw [rrDF, rrD]
    simp only [rrDF_fst, hb, rrDF_eq chk z n rrd d.value h, rrDF_eq chk z n rrd k hJ, occ_eq z k hJ, tryResetF_eq]
  | .cases cs, J, J', h => by
    have ho : (z == cs.discr || (cs.alts.attach.map fun ⟨a, _⟩ => (a, rrDF chk z n rrd J a.getCode)).any (·.2.1)) =
        (fv J' (.cases cs)).contains z := by
      rw [← occ_eq z (.cases cs) h, ← rrDF_fst chk z n rrd (.cases cs), rrDF]
    rw [rrDF, rrD]
    dsimp only at ho ⊢
    rw [ho, Array.map_map, tryResetF_eq]
    congr 3
    apply Array.map_congr_left
    intro a _
    simp only [Function.comp, rrDF_eq chk z n rrd a.1.getCode h]
  | .jmp .., J, J', h | .return .., J, J', h | .unreach .., J, J', h | .uset .., J, J', h
  | .sset .., J, J', h | .inc .., J, J', h | .dec .., J, J', h | .oset .., J, J', h
  | .setTag .., J, J', h | .del .., J, J', h | .fun .., J, J', h => by
    rw [rrDF, rrD]
    · simp only [occ_eq z _ h, tryResetF_eq]
    all_goals (intros; contradiction)
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem a.2; have := Alt.sizeOf_getCode_lt a.1
       have := Cases.sizeOf_alts_lt cs; omega)

/-- `rrCode` with `fvD` and `rrDF`. -/
def rrCodeF (chk : Bool) (isObj : FVarId → Bool) (J : FVarId → List FVarId)
    (rrd : RMode := false) : Code .impure → Code .impure
  | .let d k => .let d (rrCodeF chk isObj J rrd k)
  | .jp d k =>
    let b := (fvD J d.value).filter fun x => !(d.params.toList.any (·.fvarId == x))
    .jp (funWith d (rrCodeF chk isObj J rrd d.value))
      (rrCodeF chk isObj (fun j => if j == d.fvarId then b else J j) rrd k)
  | .cases cs =>
    .cases (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ =>
      let c := rrCodeF chk isObj J rrd a.getCode
      altWith a (match altObjSize a with
        | some n => if isObj cs.discr then
            (rrDF chk cs.discr n rrd (fun j => (J j).contains cs.discr) c).2 () else c
        | none => c)))
  | .uset x i y k h => .uset x i y (rrCodeF chk isObj J rrd k) h
  | .sset x i off y ty k h => .sset x i off y ty (rrCodeF chk isObj J rrd k) h
  | c => c
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- **`rrCodeF` is `rrCode`.** -/
theorem rrCodeF_eq (chk : Bool) (isObj : FVarId → Bool) (rrd : RMode) : ∀ (c : Code .impure)
    {J J' : FVarId → List FVarId}, (∀ j x, x ∈ J j ↔ x ∈ J' j) →
    rrCodeF chk isObj J rrd c = rrCode chk isObj J' rrd c
  | .let d k, J, J', h => by rw [rrCodeF, rrCode, rrCodeF_eq chk isObj rrd k h]
  | .jp d k, J, J', h => by
    rw [rrCodeF, rrCode, rrCodeF_eq chk isObj rrd d.value h]
    try dsimp only
    congr 1
    refine rrCodeF_eq chk isObj rrd k fun j x => ?_
    split
    · rw [List.mem_filter, List.mem_filter, mem_fvD d.value h]
    · exact h j x
  | .cases cs, J, J', h => by
    rw [rrCodeF, rrCode]
    congr 2
    apply Array.map_congr_left
    intro a _
    simp only [rrCodeF_eq chk isObj rrd a.1.getCode h,
      rrDF_eq chk cs.discr _ rrd _ fun j => contains_congr (h j) cs.discr]
    rfl
  | .uset x i y k _, J, J', h => by rw [rrCodeF, rrCode, rrCodeF_eq chk isObj rrd k h]
  | .sset x i off y ty k _, J, J', h => by rw [rrCodeF, rrCode, rrCodeF_eq chk isObj rrd k h]
  | .jmp .., J, J', h | .return .., J, J', h | .unreach .., J, J', h | .inc .., J, J', h
  | .dec .., J, J', h | .oset .., J, J', h | .setTag .., J, J', h | .del .., J, J', h
  | .fun .., J, J', h => by rw [rrCodeF, rrCode] <;> intros <;> contradiction
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem a.2; have := Alt.sizeOf_getCode_lt a.1
       have := Cases.sizeOf_alts_lt cs; omega)

end PureVeir.Compiler.RCB
