module

public import PureVeir.Proof.RcRlink.Congr
public import PureVeir.Proof.RcBlink.EmitB
public import PureVeir.Proof.RcReuse.RunS
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The run of `compileProgRCBR` with reset and reuse

* `Kd`: the kinds of the emitter: `br` (masked resets), `brn` (plain resets), `brd` (reuse without a
  reset), each with or without the borrowed projections (`projB`).
* `passR P root K`: the program that `compileProgRCBR` gives to `compileProg`, and the reset and reuse
  functions that it emits. The passes are `partial`, so the kernel cannot run them.
* `Cnt`, `cntOf`: the counted program as data: the declarations, the declarations of the reset and reuse
  functions that they call, the functions, and the certificate of the ownership check. A theorem takes
  `cntOf e root ds K = X` as a hypothesis; for a given `X` the check of `X` is a kernel computation.
* `compileProgRCBR_run`: what a successful run of the emitter gives.
-/

@[expose] public section

namespace PureVeir.Proof.RcRlink

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof.RcMain
open PureVeir.Proof.RcMain.Live.Bor PureVeir.Proof.RcMain.Live.Reu PureVeir.Proof.Ren PureVeir.Proof.RcBlink

/-- A kind of the emitter with reset and reuse. `rrd` as a `Bool` has tokens across join points (`RMode`). -/
structure Kd where
  mask : Bool
  rrd : RCB.RMode
  projB : Bool
  deriving DecidableEq, Repr

/-- The kind `K` with the old rule: no tokens across join points. -/
def Kd.noJp (K : Kd) : Kd := { K with rrd := { K.rrd with jp := false } }

/-- Masked resets. -/
def Kd.br : Kd := ⟨true, false, true⟩
/-- Resets without a mask. -/
def Kd.brn : Kd := ⟨false, false, true⟩
/-- No reset. -/
def Kd.brd : Kd := ⟨true, true, true⟩

/-- The function of a shape of the pass. -/
def shSk (rrd : Bool) : Nat × Option Nat → Sk
  | (n, none) => .reset n 0
  | (n, some t) => if rrd then .reuseD t n else .reuse t n

/-- The names of the functions of the shapes. -/
def shNm : Nat × Option Nat → Name
  | (n, none) => RCB.resetName n
  | (n, some t) => RCB.reuseName t n

/-- **The passes of `compileProgRCBR`**: the program that `compileProg` compiles, the shapes of the
    resets and reuses, and the masked resets. -/
def passR (P : IProg) (root : Name) (K : Kd) : IProg × List (Nat × Option Nat) × List (Nat × Nat) :=
  let r1 := RCB.rrProg P [root] false K.rrd
  let keep := r1.2.map shNm
  let S := RCB.inferBorrow r1.1 ([root] ++ keep) K.projB
  let P2 := RCB.rcProgB r1.1 S true K.projB
  let r3 := if K.mask && !K.rrd then RCB.rmProg P2 (RCB.reach r1.1 ([root] ++ keep)) else (P2, [])
  (RCB.tailProg r3.1, r1.2, r3.2)

/-- The emitted functions of reset and reuse. -/
def skL (rrd : Bool) (sh : List (Nat × Option Nat)) (ms : List (Nat × Nat)) : List Sk :=
  sh.map (shSk rrd) ++ ms.map fun q => .reset q.1 q.2

/-! ## The counted program as data -/

/-- The counted program: its declarations `dr`; the declarations `rd` of the reset and reuse functions
    that it calls; these functions `ss`; all functions `sk` that the emitter builds; the masks are not
    zero (`mok`); names without a declaration (`no`); the ownership flags `fl` and the borrowed variables
    `ys`, which only the ownership check uses. -/
structure Cnt where
  dr : List (Decl .impure)
  rd : List (Decl .impure)
  ss : List Sk
  sk : List Sk
  mok : Bool
  no : List Name
  fl : List (Name × List Bool)
  ys : List (Name × List FVarId)

/-- The ownership flags. -/
def Cnt.F (X : Cnt) (f : Name) : List Bool := (X.fl.lookup f).getD []
/-- The borrowed variables. -/
def Cnt.Yv (X : Cnt) (f : Name) : List FVarId := (X.ys.lookup f).getD []
/-- All declarations. -/
def Cnt.all (X : Cnt) : List (Decl .impure) := X.dr ++ X.rd

/-- **The counted program of the emitter** for the declarations that `root` reaches, after `subD e`. -/
def cntOf (e : FVarId) (root : Name) (ds : List (Decl .impure)) (K : Kd) : Cnt :=
  let Ds := dsOf e (reachD root ds) ds
  let P := progC Ds
  let r := passR P root K
  let P1 := (RCB.rrProg P [root] false K.rrd).1
  let S := RCB.inferBorrow P1 ([root] ++ r.2.1.map shNm) K.projB
  let dr := Ds.filterMap fun d => r.1.decl? d.name
  let used := dr.flatMap refsD
  let sk := skL K.rrd r.2.1 r.2.2
  let ss := sk.filter fun s => used.contains (skName s)
  let rd := ss.filterMap fun s => r.1.decl? (skName s)
  { dr, rd, ss, sk
    mok := r.2.2.all fun q => q.2 != 0
    no := (used.filter fun f => (r.1.decl? f).isNone).eraseDups
    fl := (Ds.filterMap fun d => (P1.decl? d.name).map fun _ =>
        (d.name, (RCB.paramFlagsB P1 S d.name).getD [])) ++
      ss.filterMap fun | .reuseD t n => some (RCB.reuseName t n, List.replicate (n + 1) true) | _ => none
    ys := Ds.filterMap fun d => (P1.decl? d.name).map fun d1 =>
        (d.name, match d1.value with | .code b => RCB.borVars K.projB S d.name d1 b | _ => []) }

/-- **The emitter**: `compileProgRCBR` of the kind `K`, without the inline allocation, on the
    declarations that `root` reaches, after `subD e`. -/
def emitR (e : FVarId) (root : Name) (ds : List (Decl .impure)) (K : Kd) : Except CompileError Compiled :=
  compileProgRCBR (progC (dsOf e (reachD root ds) ds)) [root] true false false K.projB K.mask false K.rrd
    (tail := true)

/-! ## The names of the declarations of the passes -/

theorem rrProg_name {P : IProg} (hP : ∀ f d, P.decl? f = some d → d.name = f) {roots : List Name}
    {chk : Bool} {rrd : RCB.RMode} : ∀ f d, (RCB.rrProg P roots chk rrd).1.decl? f = some d → d.name = f := by
  intro f d h
  unfold RCB.rrProg at h
  dsimp only at h
  split at h
  · rename_i d' hd
    cases h
    obtain ⟨d0, h0, rfl⟩ := Option.map_eq_some_iff.1 hd
    have := hP f d0 h0
    split
    · split
      · exact this
      · exact this
    · exact this
  · simpa using List.find?_some h

theorem rmProg_name {P : IProg} (hP : ∀ f d, P.decl? f = some d → d.name = f) {fs : List Name} :
    ∀ f d, (RCB.rmProg P fs).1.decl? f = some d → d.name = f := by
  intro f d h
  unfold RCB.rmProg at h
  dsimp only at h
  split at h
  · rename_i d' hd
    cases h
    obtain ⟨d0, h0, rfl⟩ := Option.map_eq_some_iff.1 hd
    have := hP f d0 h0
    split
    · split
      · exact this
      · exact this
    · exact this
  · simpa using List.find?_some h

theorem tailProg_name {P : IProg} (hP : ∀ f d, P.decl? f = some d → d.name = f) :
    ∀ f d, (RCB.tailProg P).decl? f = some d → d.name = f := by
  intro f d h
  obtain ⟨d0, h0, rfl⟩ := Option.map_eq_some_iff.1 h
  have := hP f d0 h0
  unfold RCB.markTailD
  split <;> exact this

theorem passR_name {ds : List (Decl .impure)} {root : Name} {K : Kd} :
    ∀ f d, (passR (progC ds) root K).1.decl? f = some d → d.name = f := by
  have h1 : ∀ f d, (RCB.rrProg (progC ds) [root] false K.rrd).1.decl? f = some d → d.name = f :=
    rrProg_name (P := progC ds) fun f d h =>
      (IProg.ofDecls_decl (ds := ds) (show (IProg.ofDecls ds).decl? f = some d from h)).2
  have h2 : ∀ S f d, (RCB.rcProgB (RCB.rrProg (progC ds) [root] false K.rrd).1 S true K.projB).decl? f =
      some d → d.name = f := by
    intro S f d h
    obtain ⟨d0, h0, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [(rcDeclB_params _ _ _).2.2]; exact h1 f d0 h0
  unfold passR
  dsimp only
  apply tailProg_name
  split
  · exact rmProg_name (h2 _)
  · exact h2 _

/-- What a theorem uses of the data: it describes the program of the passes. -/
structure CntOK (P : IProg) (X : Cnt) : Prop where
  decl : ∀ d ∈ X.all, P.decl? d.name = some d
  none : ∀ f ∈ X.no, P.decl? f = none

theorem cntOf_ok (e : FVarId) (root : Name) (ds : List (Decl .impure)) (K : Kd) :
    CntOK (passR (progC (dsOf e (reachD root ds) ds)) root K).1 (cntOf e root ds K) := by
  constructor
  · intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨d0, -, h⟩ := List.mem_filterMap.1 hd
      rw [passR_name _ _ h]; exact h
    · obtain ⟨d0, -, h⟩ := List.mem_filterMap.1 hd
      rw [passR_name _ _ h]; exact h
  · intro f hf
    have := (List.mem_filter.1 (List.mem_eraseDups.1 hf)).2
    simpa using this

/-! ## The run of `compileProgRCBR` -/

theorem skFn_name (s : Sk) : (skFn s).name = mangle (nameStr (skName s)) := by cases s <;> rfl

/-- The replacement of the bodies of `pg_apply_1` and of the reset and reuse functions. -/
def repF (mine : List MFunc) (f : MFunc) : MFunc :=
  if f.name == "pg_apply_1" then applyRCLit
  else match mine.find? (·.name == f.name) with
    | some g => g
    | none => f

theorem forIn_acc {ε α β : Type} {g : α → β} : ∀ (l : List α) (acc : List β)
    {f : α → List β → Except ε (ForInStep (List β))}, (∀ a ∈ l, ∀ s, f a s = .ok (.yield (g a :: s))) →
    forIn l acc f = .ok ((l.map g).reverse ++ acc)
  | [], acc, f, _ => rfl
  | a :: l, acc, f, h => by
    rw [List.forIn_cons, h a List.mem_cons_self]
    have := forIn_acc (g := g) l (g a :: acc) (f := f) fun a ha s => h a (List.mem_cons_of_mem _ ha) s
    show forIn l (g a :: acc) f = _
    rw [this]; simp

/-- **What a successful run of the emitter gives**, with the companions that the result lists. -/
theorem compileProgRCBR_runC {P : IProg} {root : Name} {K : Kd} {C : Compiled}
    (hm : ∀ q ∈ (passR P root K).2.2, q.2 ≠ 0)
    (h : compileProgRCBR P [root] true false false K.projB K.mask false K.rrd (tail := true) = .ok C) :
    ∃ (C0 : Compiled) (mine : List MFunc), compileProg (passR P root K).1 [root] false = .ok C0 ∧
      (∀ g, g ∈ mine ↔ ∃ s ∈ skL K.rrd (passR P root K).2.1 (passR P root K).2.2, g = skFn s) ∧
      C.module.funcs = (C0.module.funcs.map (repF mine) ++
        [incFnLit, decFnNLit, freeExtern, freeBigExtern]).map inlineDec ∧ C.clos = C0.clos := by
  obtain ⟨mask, ⟨rrd, jp⟩, projB⟩ := K
  have hk : ∀ (f : Nat × Option Nat → Name) (l : List (Nat × Option Nat)), (∀ q, f q = shNm q) →
      l.map f = l.map shNm := fun f l hf => by rw [funext hf]
  unfold compileProgRCBR at h
  simp only [Bool.not_false, Bool.and_true, Bool.true_and, ite_true] at h
  rw [hk _ _ (by rintro ⟨n, _ | t⟩ <;> rfl)] at h
  obtain ⟨C0, h0, h⟩ := ex_bind_ok h
  rw [applyFnRC_eq] at h
  obtain ⟨_, ha, h⟩ := ex_bind_ok h
  cases ha
  rw [forIn_acc (g := fun q => skFn (shSk rrd q)) _ _ (fun q _ s => ?_)] at h
  · obtain ⟨_, ha, h⟩ := ex_bind_ok h
    cases ha
    rw [forIn_acc (g := fun q => skFn (.reset q.1 q.2)) _ _ (fun q hq s => ?_)] at h
    · obtain ⟨_, ha, h⟩ := ex_bind_ok h
      cases ha
      rw [incFn_eq, decFnN_eq] at h
      cases h
      refine ⟨C0, ((passR P root ⟨mask, ⟨rrd, jp⟩, projB⟩).2.2.map fun q => skFn (.reset q.1 q.2)).reverse ++
        (((passR P root ⟨mask, ⟨rrd, jp⟩, projB⟩).2.1.map fun q => skFn (shSk rrd q)).reverse ++ []), h0,
        fun g => ?_, by simp only [Bool.false_eq_true, ite_false, List.append_nil]; rfl, rfl⟩
      simp only [skL, List.mem_append, List.mem_reverse, List.mem_map, List.append_nil]
      constructor
      · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
        · exact ⟨_, .inr ⟨q, hq, rfl⟩, rfl⟩
        · exact ⟨_, .inl ⟨q, hq, rfl⟩, rfl⟩
      · rintro ⟨s, ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩, rfl⟩
        · exact .inr ⟨q, hq, rfl⟩
        · exact .inl ⟨q, hq, rfl⟩
    · rw [resetMFn_eq]
      have := hm q hq
      simp only [skFn, skName, this, ite_false]
      rfl
  · obtain ⟨n, o⟩ := q
    cases o with
    | none => simp only [Bool.false_eq_true, ite_false, resetFn_eq]; rfl
    | some t =>
      cases rrd with
      | true => simp only [ite_true, reuseFnD_eq]; rfl
      | false => simp only [Bool.false_eq_true, ite_false, reuseFn_eq]; rfl

/-- **What a successful run of the emitter gives.** -/
theorem compileProgRCBR_run {P : IProg} {root : Name} {K : Kd} {C : Compiled}
    (hm : ∀ q ∈ (passR P root K).2.2, q.2 ≠ 0)
    (h : compileProgRCBR P [root] true false false K.projB K.mask false K.rrd (tail := true) = .ok C) :
    ∃ (C0 : Compiled) (mine : List MFunc), compileProg (passR P root K).1 [root] false = .ok C0 ∧
      (∀ g, g ∈ mine ↔ ∃ s ∈ skL K.rrd (passR P root K).2.1 (passR P root K).2.2, g = skFn s) ∧
      C.module.funcs = (C0.module.funcs.map (repF mine) ++
        [incFnLit, decFnNLit, freeExtern, freeBigExtern]).map inlineDec := by
  obtain ⟨C0, mine, h1, h2, h3, -⟩ := compileProgRCBR_runC hm h
  exact ⟨C0, mine, h1, h2, h3⟩

end PureVeir.Proof.RcRlink
