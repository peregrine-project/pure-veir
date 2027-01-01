module

public import PureVeir.Proof.ArrFront.SrcRun
public import PureVeir.Proof.RcRlink.Flow
import all PureVeir.Compiler.ArrMain
import all PureVeir.Semantics.Builtins
import all Lean.Compiler.LCNF.Basic

/-!
# From λpure arrays to opaque arrays

A run of the λpure program has arrays that are constructor objects (`arrI`); a run of the counted program has opaque arrays.
The two differ where a program looks into an array with a `cases` or a projection. A program of the Lean front does not do
this, but the λpure program has no types, so this file has a check. It asks nothing of the sizes of constructors.

The table `A : Tab` states for each variable and each function result which values it can have. With respect to `Flow.lean`
there is one more abstract value, `It.arr f y`: an array that the `let` of `y` in the function `f` returns, and one more
target, `Tg.elt f y`: the elements of these arrays. `arrG` lists the demands of a call of an array function.

**`opq_of_flow`**: if `flowA` holds, a run of the program over λpure arrays with the value `w` is a run over opaque arrays by
the evaluator with sizes, with a value `w'` such that `w = phi w'`.
-/

@[expose] public section

namespace PureVeir.Proof.ArrFront.Fl

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.RcRlink (decEqFVar Tags KOK tagIn tagsA prms argV altOf altOf_code mapM_get listRel_drop listRel_len
  evalCodeS evalLetS callDeclS applyValS callsM reach instN)

/-! ## The table -/

/-- An abstract value. -/
inductive It
  /-- a number -/
  | num
  /-- an object built in the function `g`, with its tag, its size and the variables of its fields -/
  | obj (g : Name) (tag size : Nat) (as : List (Option FVarId))
  /-- the function `g` applied to `k` arguments -/
  | clo (g : Name) (k : Nat)
  /-- a join point of the function `g` with its parameters -/
  | jps (g : Name) (ps : List FVarId)
  /-- an array or a byte array that the `let` of `y` in the function `g` returns -/
  | arr (g : Name) (y : FVarId)
  deriving DecidableEq

/-- What has a set of abstract values. Nothing is in the set of `bad`. -/
inductive Tg
  | var (g : Name) (x : FVarId)
  | res (g : Name)
  | bad
  /-- the elements of the arrays `It.arr g y` -/
  | elt (g : Name) (y : FVarId)
  /-- no variable: the function of which `i` is an instance (`It.clo`); no entry: `i` itself -/
  | base (i : Name)
  /-- no variable: the instance that the `let` of `y` in the instance `f` calls (`It.clo`); no entry: the called function -/
  | site (f : Name) (y : FVarId)
  /-- no variable: the instances (`It.clo`) -/
  | insts
  deriving DecidableEq, Hashable

/-- The abstract values of each target. -/
abbrev Tab := Tg → List It

/-- The function of which `i` is an instance. -/
def fnOf (A : Tab) (i : Name) : Name :=
  match A (.base i) with
  | .clo g _ :: _ => g
  | _ => i

/-- The instance of `g` that the `let` of `y` in the instance `f` calls. -/
def siteOf (A : Tab) (f : Name) (y : FVarId) (g : Name) : Name :=
  match A (.site f y) with
  | .clo i _ :: _ => i
  | _ => g

/-- `i` is one of the instances of the table. -/
def instB (A : Tab) (i : Name) : Bool := decide (.clo i 0 ∈ A .insts)

/-- Demands: the abstract value is in the set of the target. -/
abbrev Gen := List (Tg × It)

/-- The table meets the demands. -/
def Holds (A : Tab) (G : Gen) : Prop := ∀ q ∈ G, q.2 ∈ A q.1

/-- The set `S` flows to `t`. -/
def toG (t : Tg) (S : List It) : Gen := S.map fun i => (t, i)

/-- A demand that is not met. -/
def badG : Gen := [(.bad, .num)]

/-- `f` is an array function. -/
def isA (f : Name) : Bool := decide (f ∈ arrMem.map (·.name))

/-- The result of a builtin on numbers is a number. `i` is the instance of `g`. -/
def primG (P : IProg) (g i : Name) : Gen :=
  match P.decl? g with
  | some _ => []
  | none => if isA g then badG else [(.res i, .num)]

/-- `i` is an instance of `g`. -/
def callG (A : Tab) (i g : Name) : Gen := if instB A i = true ∧ fnOf A i = g then [] else badG

/-- The sets of the arguments flow to the parameters. -/
def flow (g : Name) : List FVarId → List (List It) → Gen
  | p :: ps, S :: Ss => toG (.var g p) S ++ flow g ps Ss
  | [], _ => []
  | _ :: _, [] => []

/-- The set of an argument. -/
def argS (A : Tab) (f : Name) : Arg .impure → List It
  | .fvar x => A (.var f x)
  | _ => []

/-- The elements of the arrays of `S` flow to `t`. -/
def eltsG (A : Tab) (t : Tg) (S : List It) : Gen := S.flatMap fun
  | .arr g z => toG t (A (.elt g z))
  | _ => []

/-- **The demands of a call of an array function** by the `let` of `y` in `f`. -/
def arrG (A : Tab) (f : Name) (y : FVarId) : Name → List (List It) → Gen
  | ``Array.size, _ => [(.var f y, .num)]
  | ``Array.getInternal, [_, a, _, _] => eltsG A (.var f y) a
  | ``Array.get!Internal, [_, d, a, _] => toG (.var f y) d ++ eltsG A (.var f y) a
  | ``Array.set, [_, a, _, v, _] => (.var f y, .arr f y) :: (toG (.elt f y) v ++ eltsG A (.elt f y) a)
  | ``Array.set!, [_, a, _, v] => (.var f y, .arr f y) :: (toG (.elt f y) v ++ eltsG A (.elt f y) a)
  | ``Array.push, [_, a, v] => (.var f y, .arr f y) :: (toG (.elt f y) v ++ eltsG A (.elt f y) a)
  | ``Array.pop, [_, a] => (.var f y, .arr f y) :: eltsG A (.elt f y) a
  | ``Array.replicate, [_, _, v] => (.var f y, .arr f y) :: toG (.elt f y) v
  | ``Array.mkEmpty, _ => [(.var f y, .arr f y)]
  | ``Array.emptyWithCapacity, _ => [(.var f y, .arr f y)]
  | g, _ => if g ∈ bytNames then [(.var f y, if bytRes g then .arr f y else .num)] else badG

/-- No array is in the set. -/
def noArrG (S : List It) : Gen := S.flatMap fun
  | .arr _ _ => badG
  | _ => []

/-- The demands of the application of the values `S` to arguments, with the result in `t`. -/
def genA (P : IProg) (A : Tab) : Nat → List It → List (List It) → Tg → Gen
  | _, S, [], t => toG t S
  | 0, _, _ :: _, _ => badG
  | n + 1, S, Sa :: Ss, t => S.flatMap fun
    | .clo i k => match P.arity? (fnOf A i) with
      | some ar => flow i ((prms P (fnOf A i)).drop k) (Sa :: Ss) ++
          if k + (Ss.length + 1) < ar then [(t, .clo i (k + (Ss.length + 1)))]
          else primG P (fnOf A i) i ++ genA P A n (A (.res i)) ((Sa :: Ss).drop (ar - k)) t
      | none => []
    | _ => []

/-- The demands of the value of a `let` that binds `y`. -/
def genL (P : IProg) (A : Tab) (f : Name) (K : Tags) (y : FVarId) : LetValue .impure → Gen
  | .lit _ => [(.var f y, .num)]
  | .erased => []
  | .ctor ci as _ => if seqCtor ci.name then badG else [(.var f y, .obj f ci.cidx ci.size (as.toList.map argV))]
  | .oproj i x _ => (A (.var f x)).flatMap fun
    | .obj g t _ as => if tagIn K x t then match as[i]? with
        | some (some z) => toG (.var f y) (A (.var g z))
        | _ => []
      else []
    | .arr _ _ => badG
    | _ => []
  | .fap g as _ => if isA g then arrG A f y g (as.toList.map (argS A f)) else
      callG A (siteOf A f y g) g ++ (flow (siteOf A f y g) (prms P g) (as.toList.map (argS A f)) ++
        primG P g (siteOf A f y g) ++ toG (.var f y) (A (.res (siteOf A f y g))))
  | .pap g as _ => callG A (siteOf A f y g) g ++ (flow (siteOf A f y g) (prms P g) (as.toList.map (argS A f)) ++
      [(.var f y, .clo (siteOf A f y g) as.size)])
  | .fvar h as => genA P A 16 (A (.var f h)) (as.toList.map (argS A f)) (.var f y)
  | _ => badG

/-- The demands of a code of the function `f`. -/
def genC (P : IProg) (A : Tab) (f : Name) : Nat → Tags → Code .impure → Gen
  | n + 1, K, .let d k => genL P A f K d.fvarId d.value ++
      genC P A f n (K.filter fun q => q.1 != d.fvarId) k
  | n + 1, K, .jp d k => (.var f d.fvarId, .jps f (jpParams d)) ::
      (genC P A f n (K.filter fun q => !(jpParams d).contains q.1) d.value ++
        genC P A f n (K.filter fun q => q.1 != d.fvarId) k)
  | _ + 1, _, .jmp j as => (A (.var f j)).flatMap fun
    | .jps g ps => if g = f then flow f ps (as.toList.map (argS A f)) else badG
    | _ => []
  | n + 1, K, .cases cs => noArrG (A (.var f cs.discr)) ++ cs.alts.toList.flatMap fun a =>
      genC P A f n (tagsA K cs.discr a) a.getCode
  | _ + 1, _, .return x => toG (.res f) (A (.var f x))
  | _, _, _ => badG

/-- The demands of the instances of the table. -/
def flowI (P : IProg) (A : Tab) (fuel : Nat) : Gen :=
  (A .insts).flatMap fun
    | .clo i _ => match P.decl? (fnOf A i) with
      | some d => match d.value with
        | .code b => genC P A i fuel [] b
        | .extern _ => []
      | none => []
    | _ => []

/-- **The program over opaque arrays** before the counts are placed. -/
def progS (ds : List (Decl .impure)) : IProg :=
  { decl? := (IProg.ofDecls ds).decl?,
    prim? := fun f => if isA f then (impurePrims false f).map fun p => (p.1, arrO f)
      else if f ∈ natPrimsC then impurePrims false f else none }

/-- **The check of a table** for the main function `root`. No declaration has the name of an array function, or that of the
    opaque arrays. -/
def flowA (A : Tab) (fuel : Nat) (root : Name) (ds : List (Decl .impure)) : Bool :=
  (A .bad).isEmpty && instB A root && decide (fnOf A root = root) && (ds.all fun d => !isA d.name) &&
    (((progS ds).arity? arrN).isNone && ((progS ds).arity? bytN).isNone) && (flowI (progS ds) A fuel).all fun q => decide (q.2 ∈ A q.1)

/-! ## The meaning of the table -/

/-- The table meets the demands of the code. -/
def COK (P : IProg) (A : Tab) (f : Name) (K : Tags) (b : Code .impure) : Prop :=
  ∃ n, Holds A (genC P A f n K b)

mutual
/-- The value is one of the set. -/
inductive VOK (P : IProg) (A : Tab) : List It → IVal → Prop
  | erased (S : List It) : VOK P A S .erased
  | str (S : List It) (s : String) : VOK P A S (.str s)
  | num (S : List It) (n : Nat) : It.num ∈ S → VOK P A S (.num n)
  | ctor (S : List It) (ci : CtorInfo) (os : List IVal) (g : Name) (as : List (Option FVarId)) :
      It.obj g ci.cidx ci.size as ∈ S → seqCtor ci.name = false → os.length = as.length →
      (∀ (i : Nat) (o : IVal), os[i]? = some o → as[i]? = some none → o = .erased) →
      (∀ (i : Nat) (o : IVal) (z : FVarId), os[i]? = some o → as[i]? = some (some z) →
        VOK P A (A (.var g z)) o) → VOK P A S (.ctor ci os [])
  | arr (S : List It) (g : Name) (y : FVarId) (us : List IVal) : It.arr g y ∈ S →
      (∀ o ∈ us, VOK P A (A (.elt g y)) o) → VOK P A S (.pap arrN us)
  | byt (S : List It) (g : Name) (y : FVarId) (bs : List Nat) : It.arr g y ∈ S → VOK P A S (bytO bs)
  | pap (S : List It) (j g : Name) (us : List IVal) (ar : Nat) : It.clo j us.length ∈ S → opN g = false →
      instB A j = true → fnOf A j = g → P.arity? g = some ar → us.length < ar →
      (∀ (i : Nat) (o : IVal) (z : FVarId), us[i]? = some o → (prms P g)[i]? = some z →
        VOK P A (A (.var j z)) o) → VOK P A S (.pap g us)
  | jp (S : List It) (g : Name) (ρ : List (FVarId × IVal)) (ps : List FVarId) (b : Code .impure)
      (K : Tags) : It.jps g ps ∈ S → EOK P A g ρ → KOK K ρ → (∀ q ∈ K, q.1 ∉ ps) → COK P A g K b →
      VOK P A S (.jp ρ ps b)

/-- Each variable of the environment has a value of its set. -/
inductive EOK (P : IProg) (A : Tab) : Name → List (FVarId × IVal) → Prop
  | nil (g : Name) : EOK P A g []
  | cons (g : Name) (y : FVarId) (v : IVal) (ρ : List (FVarId × IVal)) : VOK P A (A (.var g y)) v →
      EOK P A g ρ → EOK P A g ((y, v) :: ρ)
end

/-- The values are in the sets of the parameters. -/
def PsOK (P : IProg) (A : Tab) (g : Name) (ps : List FVarId) (vs : List IVal) : Prop :=
  ∀ (i : Nat) (o : IVal) (z : FVarId), vs[i]? = some o → ps[i]? = some z → VOK P A (A (.var g z)) o

variable {P : IProg} {A : Tab}

theorem Holds.left {G G' : Gen} (h : Holds A (G ++ G')) : Holds A G :=
  fun q hq => h q (List.mem_append_left _ hq)
theorem Holds.right {G G' : Gen} (h : Holds A (G ++ G')) : Holds A G' :=
  fun q hq => h q (List.mem_append_right _ hq)
theorem Holds.tail {q : Tg × It} {G : Gen} (h : Holds A (q :: G)) : Holds A G :=
  fun q hq => h q (List.mem_cons_of_mem _ hq)
theorem Holds.flat {α : Type} {l : List α} {F : α → Gen} (h : Holds A (l.flatMap F)) {a : α} (ha : a ∈ l) :
    Holds A (F a) := fun q hq => h q (List.mem_flatMap.2 ⟨a, ha, hq⟩)
theorem Holds.sub {t : Tg} {S : List It} (h : Holds A (toG t S)) : ∀ i ∈ S, i ∈ A t :=
  fun i hi => h (t, i) (List.mem_map.2 ⟨i, hi, rfl⟩)
theorem Holds.bad (hA : A .bad = []) (h : Holds A badG) : False := by
  have := h _ List.mem_cons_self
  simp only [hA] at this; cases this

theorem VOK.mono {S S' : List It} {v : IVal} (h : VOK P A S v) (hs : ∀ i ∈ S, i ∈ S') : VOK P A S' v := by
  cases h with
  | erased => exact .erased _
  | str => exact .str _ _
  | num _ _ h => exact .num _ _ (hs _ h)
  | ctor _ _ _ g as h h0 h1 h2 h3 => exact .ctor _ _ _ g as (hs _ h) h0 h1 h2 h3
  | arr _ g y _ h h1 => exact .arr _ g y _ (hs _ h) h1
  | byt _ g y bs h => exact .byt _ g y bs (hs _ h)
  | pap _ j _ _ ar h h0 i1 i2 h1 h2 h3 => exact .pap _ j _ _ ar (hs _ h) h0 i1 i2 h1 h2 h3
  | jp _ g _ _ _ K h h1 h2 h3 h4 => exact .jp _ g _ _ _ K (hs _ h) h1 h2 h3 h4

theorem EOK.look {g : Name} : ∀ {ρ : IEnv}, EOK P A g ρ → ∀ {x : FVarId} {v : IVal}, ρ.find? x = some v →
    VOK P A (A (.var g x)) v
  | [], _, _, _, h => by cases h
  | (y, u) :: ρ, h, x, v, hv => by
    cases h with
    | cons _ _ _ _ h1 h2 =>
      rw [IEnv.find?_cons] at hv
      by_cases hy : (y == x) = true
      · simp only [hy, ite_true, Option.some.injEq] at hv
        subst hv; rw [← beq_iff_eq.1 hy]; exact h1
      · simp only [hy] at hv; exact EOK.look h2 hv

theorem EOK.arg {g : Name} {ρ : IEnv} (h : EOK P A g ρ) {a : Arg .impure} {v : IVal}
    (hv : argVal ρ a = .ok v) : VOK P A (argS A g a) v := by
  cases a with
  | erased => simp only [argVal] at hv; cases hv; exact .erased _
  | fvar x => simp only [argVal] at hv; exact h.look (ofOption_ok hv)
  | type => simp only [argVal] at hv; cases hv; exact .erased _

theorem EOK.args {g : Name} {ρ : IEnv} (h : EOK P A g ρ) : ∀ {as : List (Arg .impure)} {vs : List IVal},
    as.mapM (argVal ρ) = .ok vs → ListRel (VOK P A) (as.map (argS A g)) vs
  | [], vs, hv => by simp only [List.mapM_nil] at hv; cases hv; exact .nil
  | a :: as, vs, hv => by
    rw [List.mapM_cons] at hv
    obtain ⟨u, hu, hv⟩ := bind_ok_inv hv
    obtain ⟨us, hus, hv⟩ := bind_ok_inv hv
    cases hv
    exact .cons (h.arg hu) (EOK.args h hus)

theorem psOK_nil {g : Name} {vs : List IVal} : PsOK P A g [] vs := fun i o z _ h => by simp at h

theorem PsOK.cons {g : Name} {p : FVarId} {ps : List FVarId} {v : IVal} {vs : List IVal}
    (h : VOK P A (A (.var g p)) v) (hr : PsOK P A g ps vs) : PsOK P A g (p :: ps) (v :: vs) := by
  intro i o z h1 h2
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1 h2; exact h
  | succ i => exact hr i o z (by simpa using h1) (by simpa using h2)

theorem flow_ok {g : Name} : ∀ {ps : List FVarId} {Ss : List (List It)} {vs : List IVal},
    ListRel (VOK P A) Ss vs → Holds A (flow g ps Ss) → PsOK P A g ps vs
  | [], _, _, _, _ => psOK_nil
  | _ :: _, [], [], .nil, _ => fun i o z h _ => by simp at h
  | p :: ps, S :: Ss, v :: vs, .cons h hr, hh => by
    simp only [flow] at hh
    exact .cons (h.mono hh.left.sub) (flow_ok hr hh.right)

theorem PsOK.app {g : Name} : ∀ {us vs : List IVal} {ps : List FVarId}, PsOK P A g ps us →
    PsOK P A g (ps.drop us.length) vs → PsOK P A g ps (us ++ vs)
  | [], _, _, _, h => by simpa using h
  | u :: us, vs, [], _, _ => psOK_nil
  | u :: us, vs, p :: ps, h, h' => by
    refine PsOK.cons (h 0 u p rfl rfl) (PsOK.app (fun i o z h1 h2 => ?_) (by simpa using h'))
    exact h (i + 1) o z (by simpa using h1) (by simpa using h2)

theorem PsOK.take {g : Name} {ps : List FVarId} {vs : List IVal} (h : PsOK P A g ps vs) (n : Nat) :
    PsOK P A g ps (vs.take n) := by
  intro i o z h1 h2
  refine h i o z ?_ h2
  rw [List.getElem?_take] at h1
  split at h1
  · exact h1
  · cases h1

theorem PsOK.bind {g : Name} : ∀ {ps : List FVarId} {vs : List IVal} {ρ : IEnv}, PsOK P A g ps vs →
    EOK P A g ρ → EOK P A g (bindParams ρ ps vs)
  | [], vs, ρ, _, h => by simpa [bindParams] using h
  | p :: ps, [], ρ, _, h => by simpa [bindParams] using h
  | p :: ps, v :: vs, ρ, hp, h => by
    rw [Impure.bindParams_cons]
    exact PsOK.bind (fun i o z h1 h2 => hp (i + 1) o z (by simpa using h1) (by simpa using h2))
      (.cons g p v ρ (hp 0 v p rfl rfl) h)

theorem Holds.inst (hA : A .bad = []) {i g : Name} (h : Holds A (callG A i g)) :
    instB A i = true ∧ fnOf A i = g := by
  unfold callG at h
  split at h
  · assumption
  · exact (Holds.bad hA h).elim

/-! ## Values under `phi` -/

theorem phi_num_inv {v : IVal} {n : Nat} (h : phi v = .num n) : v = .num n := by
  cases v with
  | num m => simpa using h
  | pap g us => simp only [phi] at h; split at h <;> (try split at h) <;> cases h
  | _ => simp [phi] at h

theorem phi_jp_inv {v : IVal} {ρ : List (FVarId × IVal)} {ps : List FVarId} {b : Code .impure} (h : phi v = .jp ρ ps b) :
    ∃ ρ₀, v = .jp ρ₀ ps b ∧ ρ = phiE ρ₀ := by
  cases v with
  | jp ρ₀ qs c => simp only [phi_jp, IVal.jp.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨ρ₀, rfl, rfl⟩
  | pap g us => simp only [phi] at h; split at h <;> (try split at h) <;> cases h
  | _ => simp [phi] at h

theorem phi_find_inv {ρ : IEnv} {x : FVarId} {w : IVal} (h : IEnv.find? (phiE ρ) x = some w) :
    ∃ v, ρ.find? x = some v ∧ w = phi v := by
  rw [phiE_find] at h
  obtain ⟨v, h1, h2⟩ := Option.map_eq_some_iff.1 h
  exact ⟨v, h1, h2.symm⟩

theorem phi_args_inv {ρ : IEnv} : ∀ {as : List (Arg .impure)} {ws : List IVal}, as.mapM (argVal (phiE ρ)) = .ok ws →
    ∃ vs, as.mapM (argVal ρ) = .ok vs ∧ ws = vs.map phi
  | [], ws, h => by simp only [List.mapM_nil] at h ⊢; cases h; exact ⟨[], rfl, rfl⟩
  | a :: as, ws, h => by
    rw [List.mapM_cons] at h
    obtain ⟨u, hu, h⟩ := bind_ok_inv h
    obtain ⟨us, hus, h⟩ := bind_ok_inv h
    cases h
    obtain ⟨vs, h1, rfl⟩ := phi_args_inv hus
    have hv : ∃ v, argVal ρ a = .ok v ∧ u = phi v := by
      cases a with
      | erased => simp only [argVal] at hu ⊢; cases hu; exact ⟨_, rfl, by simp⟩
      | fvar x =>
        simp only [argVal] at hu ⊢
        obtain ⟨v, h2, h3⟩ := phi_find_inv (ofOption_ok hu)
        exact ⟨v, by rw [h2]; rfl, h3⟩
      | type => simp only [argVal] at hu ⊢; cases hu; exact ⟨_, rfl, by simp⟩
    obtain ⟨v, h2, rfl⟩ := hv
    exact ⟨v :: vs, by rw [List.mapM_cons, h2, h1]; rfl, rfl⟩

/-- A value of the table that is an array over λpure arrays is an opaque array. -/
theorem VOK.opq {S : List It} {v : IVal} {xs : List IVal} (h : VOK P A S v) (hx : arrOfI? (phi v) = some xs) :
    ∃ us g y, v = .pap arrN us ∧ xs = us.map phi ∧ It.arr g y ∈ S ∧ ∀ o ∈ us, VOK P A (A (.elt g y)) o := by
  cases h with
  | arr _ g y us h h1 =>
    rw [phi_arr, PureVeir.Proof.RcMain.Free.Arr.arrOfI?_arrI] at hx
    cases hx
    exact ⟨us, g, y, rfl, rfl, h, h1⟩
  | ctor _ ci os g as h h0 =>
    obtain ⟨i, l, sc, h1, h2, -⟩ := arrOfI?_inv hx
    rw [phi_ctor] at h1
    obtain ⟨rfl, -, -⟩ := IVal.ctor.inj h1
    simp only [seqCtor, Bool.or_eq_false_iff] at h0
    rw [h0.1] at h2; cases h2
  | byt _ g y bs h =>
    obtain ⟨i, l, sc, h1, h2, -⟩ := arrOfI?_inv hx
    rw [phi_byt] at h1
    obtain ⟨rfl, -, -⟩ := IVal.ctor.inj h1
    simp [bytesInfo] at h2
  | pap _ j g us ar h h0 => rw [phi_pap h0] at hx; simp [arrOfI?] at hx
  | _ => simp [phi, arrOfI?] at hx

/-- A value of the table that is a byte array over λpure arrays is an opaque byte array. -/
theorem VOK.opqB {S : List It} {v : IVal} {bs : List Nat} (h : VOK P A S v) (hx : bytesOfI? (phi v) = some bs) :
    v = bytO bs := by
  cases h with
  | byt _ g y bs h => rw [phi_byt, bytesOfI?_bytesI] at hx; cases hx; rfl
  | arr _ g y us h h1 =>
    obtain ⟨i, sc, h1, h2⟩ := bytesOfI?_inv hx
    rw [phi_arr] at h1
    obtain ⟨rfl, -, -⟩ := IVal.ctor.inj h1
    simp [arrInfo] at h2
  | ctor _ ci os g as h h0 =>
    obtain ⟨i, sc, h1, h2⟩ := bytesOfI?_inv hx
    rw [phi_ctor] at h1
    obtain ⟨rfl, -, -⟩ := IVal.ctor.inj h1
    simp only [seqCtor, Bool.or_eq_false_iff] at h0
    rw [h0.2] at h2; cases h2
  | pap _ j g us ar h h0 => rw [phi_pap h0] at hx; simp [bytesOfI?] at hx
  | _ => simp [phi, bytesOfI?] at hx

/-- From λpure byte arrays to opaque ones, for the values of the table. -/
theorem relB_VOK (f : Name) (y : FVarId) :
    RelB bytesOfI? opqB? bytesI bytO (fun v v' => v = phi v' ∧ ∃ S, VOK P A S v') where
  num h := phi_num_inv h.1.symm
  numI n := ⟨by simp, [.num], .num _ _ List.mem_cons_self⟩
  dec h hx := by
    obtain ⟨rfl, S, h⟩ := h
    rw [h.opqB hx, opqB?_bytO]
  enc bs := ⟨by simp, [.arr f y], .byt _ f y bs List.mem_cons_self⟩

theorem listRel_VOK {Ss : List (List It)} {vs : List IVal} (h : ListRel (VOK P A) Ss vs) :
    ListRel (fun v v' => v = phi v' ∧ ∃ S, VOK P A S v') (vs.map phi) vs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨rfl, _, h⟩ ih

theorem opqOf?_arr (us : List IVal) : opqOf? (.pap arrN us) = some us := by simp [opqOf?]

theorem Holds.elts {t : Tg} {S : List It} (h : Holds A (eltsG A t S)) {g : Name} {y : FVarId} (hg : It.arr g y ∈ S)
    {us : List IVal} (hu : ∀ o ∈ us, VOK P A (A (.elt g y)) o) : ∀ o ∈ us, VOK P A (A t) o :=
  fun o ho => (hu o ho).mono (Holds.sub (Holds.flat h hg))

theorem arrG_byt {f g : Name} {y : FVarId} (h : g ∈ bytNames) (Ss : List (List It)) :
    arrG A f y g Ss = [(.var f y, if bytRes g then .arr f y else .num)] := by
  have h' := h
  simp only [bytNames, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ite_eq_left h'

/-- **A call of an array function** on λpure arrays is one on opaque arrays. -/
theorem arr_step {e : MemCall} (he : e ∈ arrMem) {f : Name} {y : FVarId} {Ss : List (List It)} {vs : List IVal} {w : IVal}
    (hv : ListRel (VOK P A) Ss vs) (hg : Holds A (arrG A f y e.name Ss)) (h : primRes e.name (vs.map phi) = some w) :
    ∃ w', arrO e.name vs = some w' ∧ w = phi w' ∧ VOK P A (A (.var f y)) w' := by
  rcases arrMem_cases he with he | he
  case inr =>
    have hn := bytCalls_names e he
    obtain ⟨ar, g, hs⟩ := bytSem_names (dec := bytesOfI?) (enc := bytesI) hn
    obtain ⟨g', h1, h2⟩ := bytSem_rel (relB_VOK (P := P) (A := A) f y) hs
    obtain ⟨w', h3, h4, -⟩ := h2 (listRel_VOK hv) ((primRes_byt hn hs).1 h)
    refine ⟨w', by rw [arrO_byt hn, h1]; exact h3, h4, ?_⟩
    have h5 := arrG_byt (A := A) (f := f) (y := y) hn Ss ▸ hg
    have h6 := h5 _ List.mem_cons_self
    have h7 := (bytSem_shape h1 h3).2
    cases hb : bytRes e.name with
    | true =>
      simp only [hb, ite_true] at h6 h7
      obtain ⟨bs, rfl⟩ := h7; exact .byt _ f y bs h6
    | false =>
      simp only [hb] at h6 h7
      obtain ⟨n, rfl⟩ := h7; exact .num _ n h6
  simp only [arrMemA, arrMCalls, List.filter_cons, List.filter_nil, List.all_cons, List.all_nil] at he
  simp only [decide_true, Bool.and_self, ite_true, reduceCtorEq, decide_false, Bool.false_and, Bool.and_false, ite_false,
    Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [primRes, impurePrims, arrayPrimsI, Option.orElse, List.length_map] at h <;>
    split at h <;> try (cases h; done)
  all_goals rename_i hlen
  -- `size`
  · cases hv with | nil => cases hlen | cons h1 hv => cases hv with | nil => cases hlen | cons h2 hv => cases hv with
    | cons => simp at hlen
    | nil =>
    simp only [arrG] at hg
    simp only [arrO]
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨us, g, z, rfl, rfl, -, -⟩ := h2.opq hx; simp only [opqOf?_arr, Option.map_some]
    exact ⟨.num us.length, rfl, by simp, .num _ _ (hg _ List.mem_cons_self)⟩
  -- `getInternal`
  · cases hv with | nil => cases hlen | cons h1 hv => cases hv with | nil => cases hlen | cons h2 hv => cases hv with
    | nil => cases hlen | cons h3 hv => cases hv with | nil => cases hlen | cons h4 hv => cases hv with
    | cons => simp at hlen
    | nil =>
    simp only [arrG] at hg
    simp only [List.map_cons, List.map_nil] at h
    simp only [arrO]
    split at h
    · rename_i i _ hi
      simp only [List.cons.injEq] at hi
      obtain ⟨-, rfl, hn, -⟩ := hi
      cases phi_num_inv hn
      obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨us, g, z, rfl, rfl, h5, h6⟩ := h2.opq hx; simp only [opqOf?_arr, Option.bind_some]
      rw [List.getElem?_map] at h
      obtain ⟨u, h7, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨u, h7, rfl, Holds.elts hg h5 h6 u (List.mem_of_getElem? h7)⟩
    · cases h
  -- `get!Internal`
  · cases hv with | nil => cases hlen | cons h1 hv => cases hv with | nil => cases hlen | cons h2 hv => cases hv with
    | nil => cases hlen | cons h3 hv => cases hv with | nil => cases hlen | cons h4 hv => cases hv with
    | cons => simp at hlen
    | nil =>
    simp only [arrG] at hg
    simp only [List.map_cons, List.map_nil] at h
    simp only [arrO]
    split at h
    · rename_i i hi
      simp only [List.cons.injEq] at hi
      obtain ⟨-, rfl, rfl, hn, -⟩ := hi
      cases phi_num_inv hn
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨us, g, z, rfl, rfl, h5, h6⟩ := h3.opq hx; simp only [opqOf?_arr, Option.map_some]
      refine ⟨_, rfl, by rw [List.getElem?_map]; exact Option.getD_map _ _ _, ?_⟩
      cases h7 : us[i]? with
      | none => exact h2.mono hg.left.sub
      | some u => exact Holds.elts hg.right h5 h6 u (List.mem_of_getElem? h7)
    · cases h
  -- `set`
  · cases hv with | nil => cases hlen | cons h1 hv => cases hv with | nil => cases hlen | cons h2 hv => cases hv with
    | nil => cases hlen | cons h3 hv => cases hv with | nil => cases hlen | cons h4 hv => cases hv with
    | nil => cases hlen | cons h5 hv => cases hv with
    | cons => simp at hlen
    | nil =>
    simp only [arrG] at hg
    simp only [List.map_cons, List.map_nil] at h
    simp only [arrO]
    split at h
    · rename_i i v _ hi
      simp only [List.cons.injEq] at hi
      obtain ⟨-, rfl, hn, rfl, -⟩ := hi
      cases phi_num_inv hn
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨us, g, z, rfl, rfl, h6, h7⟩ := h2.opq hx; simp only [opqOf?_arr, Option.map_some]
      refine ⟨_, rfl, by rw [phi_arr, List.map_set], .arr _ f y _ (hg _ List.mem_cons_self) fun o ho => ?_⟩
      rcases List.mem_or_eq_of_mem_set ho with ho | rfl
      · exact Holds.elts hg.tail.right h6 h7 o ho
      · exact h4.mono hg.tail.left.sub
    · cases h
  -- `set!`
  · cases hv with | nil => cases hlen | cons h1 hv => cases hv with | nil => cases hlen | cons h2 hv => cases hv with
    | nil => cases hlen | cons h3 hv => cases hv with | nil => cases hlen | cons h4 hv => cases hv with
    | cons => simp at hlen
    | nil =>
    simp only [arrG] at hg
    simp only [List.map_cons, List.map_nil] at h
    simp only [arrO]
    split at h
    · rename_i i v hi
      simp only [List.cons.injEq] at hi
      obtain ⟨-, rfl, hn, rfl, -⟩ := hi
      cases phi_num_inv hn
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨us, g, z, rfl, rfl, h6, h7⟩ := h2.opq hx; simp only [opqOf?_arr, Option.map_some]
      refine ⟨_, rfl, by rw [phi_arr, List.map_set], .arr _ f y _ (hg _ List.mem_cons_self) fun o ho => ?_⟩
      rcases List.mem_or_eq_of_mem_set ho with ho | rfl
      · exact Holds.elts hg.tail.right h6 h7 o ho
      · exact h4.mono hg.tail.left.sub
    · cases h
  -- `push`
  · cases hv with | nil => cases hlen | cons h1 hv => cases hv with | nil => cases hlen | cons h2 hv => cases hv with
    | nil => cases hlen | cons h3 hv => cases hv with
    | cons => simp at hlen
    | nil =>
    simp only [arrG] at hg
    simp only [List.map_cons, List.map_nil] at h
    simp only [arrO]
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨us, g, z, rfl, rfl, h6, h7⟩ := h2.opq hx; simp only [opqOf?_arr, Option.map_some]
    refine ⟨_, rfl, by rw [phi_arr, List.map_append, List.map_cons, List.map_nil], .arr _ f y _ (hg _ List.mem_cons_self) fun o ho => ?_⟩
    rcases List.mem_append.1 ho with ho | ho
    · exact Holds.elts hg.tail.right h6 h7 o ho
    · cases List.mem_singleton.1 ho
      exact h3.mono hg.tail.left.sub
  -- `pop`
  · cases hv with | nil => cases hlen | cons h1 hv => cases hv with | nil => cases hlen | cons h2 hv => cases hv with
    | cons => simp at hlen
    | nil =>
    simp only [arrG] at hg
    simp only [List.map_cons, List.map_nil] at h
    simp only [arrO]
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨us, g, z, rfl, rfl, h6, h7⟩ := h2.opq hx; simp only [opqOf?_arr, Option.map_some]
    exact ⟨_, rfl, by rw [phi_arr, List.map_dropLast], .arr _ f y _ (hg _ List.mem_cons_self) fun o ho =>
      Holds.elts hg.tail h6 h7 o (List.dropLast_subset _ ho)⟩
  -- `replicate`
  · cases hv with | nil => cases hlen | cons h1 hv => cases hv with | nil => cases hlen | cons h2 hv => cases hv with
    | nil => cases hlen | cons h3 hv => cases hv with
    | cons => simp at hlen
    | nil =>
    simp only [arrG] at hg
    simp only [List.map_cons, List.map_nil] at h
    simp only [arrO]
    split at h
    · rename_i n v hi
      simp only [List.cons.injEq] at hi
      obtain ⟨-, hn, rfl, -⟩ := hi
      cases phi_num_inv hn
      cases h
      refine ⟨_, rfl, by rw [phi_arr, List.map_replicate], .arr _ f y _ (hg _ List.mem_cons_self) fun o ho => ?_⟩
      rw [List.eq_of_mem_replicate ho]
      exact h3.mono hg.tail.sub
    · cases h
  -- `mkEmpty`
  · cases hv with | nil => cases hlen | cons h1 hv => cases hv with | nil => cases hlen | cons h2 hv => cases hv with
    | cons => simp at hlen
    | nil =>
    simp only [arrG] at hg
    simp only [arrO]
    cases h
    exact ⟨.pap arrN [], rfl, by simp, .arr _ f y _ (hg _ List.mem_cons_self) fun o ho => by cases ho⟩
  -- `emptyWithCapacity`
  · cases hv with | nil => cases hlen | cons h1 hv => cases hv with | nil => cases hlen | cons h2 hv => cases hv with
    | cons => simp at hlen
    | nil =>
    simp only [arrG] at hg
    simp only [arrO]
    cases h
    exact ⟨.pap arrN [], rfl, by simp, .arr _ f y _ (hg _ List.mem_cons_self) fun o ho => by cases ho⟩

/-! ## The two programs -/

variable {ds : List (Decl .impure)}

theorem isA_mem {f : Name} (h : isA f = true) : ∃ e ∈ arrMem, e.name = f := by
  simpa [isA] using h

theorem progL_prim (f : Name) : (progL ds).prim? f = if isA f = true ∨ f ∈ natPrimsC then impurePrims false f else none := by
  have : f ∈ arrPrims ↔ isA f = true ∨ f ∈ natPrimsC := by
    simp only [arrPrims, List.mem_append, isA, decide_eq_true_eq]
    exact Or.comm
  simp only [progL, this]

theorem progS_prim {f : Name} (h : isA f = false) : (progS ds).prim? f = (progL ds).prim? f := by
  rw [progL_prim]; simp [progS, h]

theorem progS_arity (f : Name) : (progL ds).arity? f = (progS ds).arity? f := by
  have hd : (progL ds).decl? f = (progS ds).decl? f := rfl
  unfold IProg.arity?
  rw [hd]
  split
  · rfl
  · cases h : isA f with
    | true => rw [progL_prim]; simp [progS, h, Option.map_map, Function.comp_def]
    | false => rw [progS_prim h]

/-- A call of an array function. -/
theorem arr_call (hd : (progS ds).decl? g = none) (hA : isA g = true) {f : Name} {y : FVarId} {Ss : List (List It)}
    {vs : List IVal} {w : IVal} {n : Nat} (hv : ListRel (VOK P A) Ss vs) (hg : Holds A (arrG A f y g Ss))
    (h : callDecl (progL ds) n g (vs.map phi) = .ok w) :
    ∃ w', w = phi w' ∧ VOK P A (A (.var f y)) w' ∧ callDeclS (progS ds) n g vs = .ok (w', 0) := by
  have hr : primRes g (vs.map phi) = some w := callDecl_prim (Pg := progL ds) hd (by rw [progL_prim]; simp [hA]) h
  obtain ⟨e, he, rfl⟩ := isA_mem hA
  obtain ⟨w', h1, h2, h3⟩ := arr_step he hv hg hr
  refine ⟨w', h2, h3, ?_⟩
  cases n with
  | zero => simp [callDecl] at h
  | succ n =>
    simp only [primRes] at hr
    split at hr
    · rename_i ar q hp
      split at hr
      · rename_i hl
        have hp' : (progS ds).prim? e.name = some (ar, arrO e.name) := by simp [progS, hA, hp]
        have hl' : (ar == vs.length) = true := by simpa using hl
        simp only [callDeclS, hd, hp', hl', ite_true, h1]
      · cases hr
    · cases hr

/-! ## The run over opaque arrays -/

/-- What the induction says at the fuel `n`. -/
structure FlowN (ds : List (Decl .impure)) (A : Tab) (n : Nat) : Prop where
  code : ∀ f K ρ c w, EOK (progS ds) A f ρ → KOK K ρ → COK (progS ds) A f K c →
    evalCode (progL ds) n (phiE ρ) c = .ok w →
      ∃ w', w = phi w' ∧ VOK (progS ds) A (A (.res f)) w' ∧ ∃ b, evalCodeS (progS ds) n ρ c = .ok (w', b)
  call : ∀ i g vs w, instB A i = true → fnOf A i = g → PsOK (progS ds) A i (prms (progS ds) g) vs →
    Holds A (primG (progS ds) g i) → callDecl (progL ds) n g (vs.map phi) = .ok w →
      ∃ w', w = phi w' ∧ VOK (progS ds) A (A (.res i)) w' ∧ ∃ b, callDeclS (progS ds) n g vs = .ok (w', b)
  app : ∀ k S v Ss vs t w, VOK (progS ds) A S v → ListRel (VOK (progS ds) A) Ss vs → Holds A (genA (progS ds) A k S Ss t) →
    applyVal (progL ds) n (phi v) (vs.map phi) = .ok w →
      ∃ w', w = phi w' ∧ VOK (progS ds) A (A t) w' ∧ ∃ b, applyValS (progS ds) n v vs = .ok (w', b)

/-- What the check gives of the program. -/
structure FlOK (ds : List (Decl .impure)) (A : Tab) : Prop where
  bad : A .bad = []
  noA : ∀ g, isA g = true → (progS ds).decl? g = none
  noN : ∀ g, opN g = true → (progS ds).arity? g = none
  code : ∀ i d b, instB A i = true → (progS ds).decl? (fnOf A i) = some d → d.value = .code b → COK (progS ds) A i [] b

theorem FlOK.ne (h : FlOK ds A) {f : Name} {ar : Nat} (hf : (progS ds).arity? f = some ar) : opN f = false := by
  cases ho : opN f with
  | false => rfl
  | true => rw [h.noN f ho] at hf; cases hf

/-- The value of a `let`. -/
theorem flow_let {n : Nat} (hF : FlOK ds A) (ih : ∀ m, m < n → FlowN ds A m) {f : Name} {ρ : IEnv}
    {K : Tags} {y : FVarId} {l : LetValue .impure} {w : IVal} (he : EOK (progS ds) A f ρ) (hk : KOK K ρ)
    (hg : Holds A (genL (progS ds) A f K y l)) (hv : evalLet (progL ds) n (phiE ρ) l = .ok w) :
    ∃ w', w = phi w' ∧ VOK (progS ds) A (A (.var f y)) w' ∧ ∃ b, evalLetS (progS ds) n ρ l = .ok (w', b) := by
  have hA := hF.bad
  cases n with
  | zero => simp [evalLet] at hv
  | succ n =>
  have ihm := ih n (Nat.lt_succ_self n)
  cases l with
  | lit l =>
    simp only [evalLet] at hv; cases hv
    refine ⟨litVal l, by cases l <;> simp [litVal, phi], ?_, _, by simp only [evalLetS]; rfl⟩
    have h := hg _ List.mem_cons_self
    cases l <;> first | exact .num _ _ h | exact .str _ _
  | erased =>
    simp only [evalLet] at hv; cases hv
    exact ⟨.erased, by simp, .erased _, _, by simp only [evalLetS]; rfl⟩
  | ctor ci as =>
    simp only [evalLet] at hv
    obtain ⟨ws, hws, hv⟩ := bind_ok_inv hv
    obtain ⟨vs, hvs, rfl⟩ := phi_args_inv hws
    split at hv
    · rename_i hl
      cases hv
      rw [List.length_map] at hl
      simp only [genL] at hg
      split at hg
      · exact (Holds.bad hA hg).elim
      rename_i hmk
      obtain ⟨h1, h2⟩ := RcRlink.mapM_get hvs
      have hvs' : argVals ρ as = .ok vs := hvs
      refine ⟨.ctor ci vs [], by simp, .ctor _ ci vs f (as.toList.map argV) (hg _ List.mem_cons_self) (by simpa using hmk)
        (by simp [h1]) (fun i o h3 h4 => ?_) (fun i o z h3 h4 => ?_), _,
        by simp only [evalLetS, hvs', bind, Res.bind, hl, ite_true]; rfl⟩
      · rw [List.getElem?_map] at h4
        obtain ⟨a, h5, h6⟩ := Option.map_eq_some_iff.1 h4
        have h7 := h2 i o a h3 h5
        cases a with
        | erased => simp only [argVal] at h7; cases h7; rfl
        | fvar x => cases h6
        | type => simp only [argVal] at h7; cases h7; rfl
      · rw [List.getElem?_map] at h4
        obtain ⟨a, h5, h6⟩ := Option.map_eq_some_iff.1 h4
        have h7 := h2 i o a h3 h5
        cases a with
        | erased => cases h6
        | fvar x => cases h6; simp only [argVal] at h7; exact he.look (ofOption_ok h7)
        | type => cases h6
    · cases hv
  | oproj i x =>
    simp only [evalLet] at hv
    split at hv
    · rename_i ci ws sc hx₀
      obtain ⟨v, hx, hv'⟩ := phi_find_inv hx₀
      clear hx₀
      have h1 := he.look hx
      cases h1 with
      | ctor _ ci' os g as h2 h0 h3 h4 h5 =>
        rw [phi_ctor] at hv'
        obtain ⟨rfl, rfl, rfl⟩ := IVal.ctor.inj hv'
        have hi₀ := ofOption_ok hv
        rw [List.getElem?_map] at hi₀
        obtain ⟨u, hi, rfl⟩ := Option.map_eq_some_iff.1 hi₀
        clear hi₀
        refine ⟨u, rfl, ?_, _, by simp only [evalLetS, hx, hi]; rfl⟩
        have h6 := Holds.flat hg h2
        simp only [hk.tagIn hx, ite_true] at h6
        have h7 : i < as.length := by rw [← h3]; exact (List.getElem?_eq_some_iff.1 hi).1
        have h8 := List.getElem?_eq_getElem h7
        cases h9 : as[i] with
        | none => rw [h9] at h8; rw [h4 i u hi h8]; exact .erased _
        | some z =>
          rw [h9] at h8
          simp only [h8] at h6
          exact (h5 i u z hi h8).mono h6.sub
      | arr _ g z us h2 => exact (Holds.bad hA (Holds.flat hg h2)).elim
      | byt _ g z bs h2 => exact (Holds.bad hA (Holds.flat hg h2)).elim
      | pap _ _ _ _ _ _ h0 => rw [phi_pap h0] at hv'; cases hv'
      | _ => simp [phi] at hv'
    · cases hv
  | fap g as =>
    simp only [evalLet] at hv
    obtain ⟨ws, hws, hv⟩ := bind_ok_inv hv
    obtain ⟨vs, hvs, rfl⟩ := phi_args_inv hws
    have hvs' : argVals ρ as = .ok vs := hvs
    simp only [genL] at hg
    split at hg
    · rename_i ha
      obtain ⟨w', h1, h2, h3⟩ := arr_call (hF.noA g ha) ha (he.args hvs) hg hv
      exact ⟨w', h1, h2, _, by simp only [evalLetS, hvs', bind, Res.bind, h3]; rfl⟩
    · obtain ⟨i1, i2⟩ := hg.left.inst hA
      replace hg := hg.right
      obtain ⟨w', h0, h1, b, h2⟩ := ihm.call _ g vs w i1 i2 (flow_ok (he.args hvs) hg.left.left) hg.left.right hv
      exact ⟨w', h0, h1.mono hg.right.sub, _, by simp only [evalLetS, hvs', bind, Res.bind, h2]; rfl⟩
  | pap g as =>
    simp only [evalLet] at hv
    obtain ⟨ws, hws, hv⟩ := bind_ok_inv hv
    obtain ⟨vs, hvs, rfl⟩ := phi_args_inv hws
    have hvs' : argVals ρ as = .ok vs := hvs
    simp only [genL] at hg
    obtain ⟨i1, i2⟩ := hg.left.inst hA
    replace hg := hg.right
    rw [progS_arity] at hv
    split at hv
    · rename_i ar har
      split at hv
      · rename_i hl
        cases hv
        rw [List.length_map] at hl
        have hlen : vs.length = as.size := by rw [(RcRlink.mapM_get hvs).1, Array.length_toList]
        exact ⟨.pap g vs, (phi_pap (hF.ne har) vs).symm, .pap _ _ g vs ar (by rw [hlen]; exact hg.right _ List.mem_cons_self)
          (hF.ne har) i1 i2 har hl (flow_ok (he.args hvs) hg.left), _,
          by simp only [evalLetS, hvs', bind, Res.bind, har, hl, ite_true]; rfl⟩
      · cases hv
    · cases hv
  | fvar h as =>
    simp only [evalLet] at hv
    obtain ⟨ws, hws, hv⟩ := bind_ok_inv hv
    obtain ⟨vs, hvs, rfl⟩ := phi_args_inv hws
    have hvs' : argVals ρ as = .ok vs := hvs
    split at hv
    · rename_i u hu₀
      obtain ⟨v, hu, rfl⟩ := phi_find_inv hu₀
      obtain ⟨w', h0, h1, b, h2⟩ := ihm.app 16 _ v _ vs _ w (he.look hu) (he.args hvs) hg hv
      exact ⟨w', h0, h1, _, by simp only [evalLetS, hvs', bind, Res.bind, hu, h2]; rfl⟩
    · cases hv
  | _ => exact (Holds.bad hA hg).elim

/-- The tag of a value that is no array. -/
theorem VOK.tag {S : List It} {v : IVal} (hA : A .bad = []) (h : VOK P A S v) (hg : Holds A (noArrG S)) :
    tagOf (phi v) = tagOf v := by
  cases h with
  | arr _ g y us h => exact (Holds.bad hA (Holds.flat hg h)).elim
  | byt _ g y bs h => exact (Holds.bad hA (Holds.flat hg h)).elim
  | pap _ _ _ _ _ _ h0 => rw [phi_pap h0]; rfl
  | _ => simp [phi, tagOf]

/-- **Every run over λpure arrays is a run over opaque arrays**, by the evaluator with sizes. -/
theorem flowN (hF : FlOK ds A) : ∀ n, FlowN ds A n := by
  have hA := hF.bad
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  cases n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ h; simp [evalCode] at h
    · intro _ _ _ _ _ _ _ _ h; simp [callDecl] at h
    · intro _ _ _ _ _ _ _ _ _ _ h; simp [applyVal] at h
  | succ n =>
    have ihn := ih n (Nat.lt_succ_self n)
    refine ⟨?_, ?_, ?_⟩
    · intro f K ρ c w he hk ⟨m, hm⟩ hev
      cases m with
      | zero => exact (Holds.bad hA (by simpa only [genC] using hm)).elim
      | succ m =>
      cases c with
      | «let» d k =>
        simp only [genC] at hm
        simp only [evalCode] at hev
        obtain ⟨u, hu, hev⟩ := bind_ok_inv hev
        obtain ⟨u', rfl, h1, b, h2⟩ := flow_let hF (fun j hj => ih j (by omega)) he hk hm.left hu
        rw [← phiE_cons] at hev
        obtain ⟨w', h0, h3, b', h4⟩ := ihn.code f _ _ k w (.cons f d.fvarId u' ρ h1 he) (hk.cons d.fvarId u')
          ⟨m, hm.right⟩ hev
        exact ⟨w', h0, h3, _, by simp only [evalCodeS, h2, bind, Res.bind, h4]; rfl⟩
      | jp d k =>
        simp only [genC] at hm
        simp only [evalCode] at hev
        have h0 := hm _ List.mem_cons_self
        have h1 := hm.tail
        rw [← phi_jp, ← phiE_cons] at hev
        obtain ⟨w', h2, h3, b', h4⟩ := ihn.code f _ _ k w
          (.cons f d.fvarId _ ρ (.jp _ f ρ (jpParams d) d.value _ h0 he
            (fun q hq => hk q (List.mem_filter.1 hq).1)
            (fun q hq => by simpa using (List.mem_filter.1 hq).2) ⟨m, h1.left⟩) he)
          (hk.cons d.fvarId _) ⟨m, h1.right⟩ hev
        exact ⟨w', h2, h3, _, by simp only [evalCodeS]; exact h4⟩
      | jmp j as =>
        simp only [genC] at hm
        simp only [evalCode] at hev
        obtain ⟨ws, hws, hev⟩ := bind_ok_inv hev
        obtain ⟨vs, hvs, rfl⟩ := phi_args_inv hws
        have hvs' : argVals ρ as = .ok vs := hvs
        split at hev
        · rename_i ρ' ps b hj₀
          obtain ⟨v, hj, hv⟩ := phi_find_inv hj₀
          obtain ⟨ρ₀, rfl, rfl⟩ := phi_jp_inv hv.symm
          split at hev
          · rename_i hl
            rw [List.length_map] at hl
            have h1 := he.look hj
            cases h1 with
            | jp _ g _ _ _ K' h2 h3 hk' hn h4 =>
              have h5 := Holds.flat hm h2
              by_cases hgf : g = f
              · subst hgf
                simp only [ite_true] at h5
                rw [← phiE_bind] at hev
                obtain ⟨w', h0, h6, b', h7⟩ := ihn.code g _ _ b w ((flow_ok (he.args hvs) h5).bind h3)
                  (hk'.params hn) h4 hev
                exact ⟨w', h0, h6, _, by simp only [evalCodeS, hvs', bind, Res.bind, hj, hl, ite_true, h7]; rfl⟩
              · simp only [hgf, ite_false] at h5
                exact (Holds.bad hA h5).elim
          · cases hev
        · cases hev
      | cases cs =>
        simp only [genC] at hm
        simp only [evalCode] at hev
        split at hev
        · rename_i t ht
          obtain ⟨u₀, hu₀, ht'⟩ := Option.bind_eq_some_iff.1 ht
          obtain ⟨u, hu, rfl⟩ := phi_find_inv hu₀
          rw [(he.look hu).tag hA hm.left] at ht'
          rw [altOf_code] at hev
          cases ha : altOf cs.alts.toList t with
          | none => rw [ha] at hev; cases hev
          | some a =>
            rw [ha] at hev
            have hmem : a ∈ cs.alts.toList := by
              unfold altOf at ha
              rcases Option.or_eq_some_iff.1 ha with h1 | ⟨-, h1⟩ <;> exact List.mem_of_find?_eq_some h1
            have h1 := Holds.flat hm.right hmem
            obtain ⟨w', h0, h3, b', h4⟩ := ihn.code f _ ρ a.getCode w he (hk.alt hu ht' ha) ⟨m, h1⟩ hev
            exact ⟨w', h0, h3, _, by
              simp only [evalCodeS, hu, ht', Option.bind_some, ha, h4, bind, Res.bind]; rfl⟩
        · cases hev
      | «return» x =>
        simp only [genC] at hm
        simp only [evalCode] at hev
        obtain ⟨v, hx, h0⟩ := phi_find_inv (ofOption_ok hev)
        exact ⟨v, h0, (he.look hx).mono hm.sub, _, by simp only [evalCodeS, hx]; rfl⟩
      | _ => exact (Holds.bad hA (by simpa only [genC] using hm)).elim
    · intro i g vs w i1 i2 hps hpg hev
      cases hd : (progS ds).decl? g with
      | some d =>
        have hd' : (progL ds).decl? g = some d := hd
        simp only [callDecl, hd'] at hev
        split at hev
        · rename_i b hb
          split at hev
          · rename_i hl
            rw [List.length_map] at hl
            have hp : prms (progS ds) g = declParams d := by simp only [prms, hd]
            rw [hp] at hps
            have hev' : evalCode (progL ds) n (phiE (bindParams [] (declParams d) vs)) b = .ok w := by
              rw [phiE_bind]; exact hev
            obtain ⟨w', h0, h1, b', h2⟩ := ihn.code i [] _ b w (hps.bind (.nil i))
              (fun q hq => by cases hq) (hF.code i d b i1 (by rw [i2]; exact hd) hb) hev'
            exact ⟨w', h0, h1, b', by simp only [callDeclS, hd, hb, hl, ite_true]; exact h2⟩
          · cases hev
        · cases hev
      | none =>
        simp only [primG, hd] at hpg
        split at hpg
        · exact (Holds.bad hA hpg).elim
        rename_i ha
        have ha : isA g = false := by simpa using ha
        have hd' : (progL ds).decl? g = none := hd
        simp only [callDecl, hd'] at hev
        split at hev
        · rename_i ar q hp
          split at hev
          · rename_i hl
            have hq := ofOption_ok hev
            have hp' : (progC ds).prim? g = some (ar, q) := by
              rw [progL_prim] at hp; simpa [progC, ha] using hp
            obtain ⟨h1, m, rfl⟩ := primNum_progC ds g ar q hp' _ w hq
            have hvs : vs.map phi = vs := by
              clear hl hq hev hps
              induction vs with
              | nil => rfl
              | cons v vs ih =>
                obtain ⟨k, hk⟩ := h1 (phi v) (by simp)
                cases phi_num_inv hk
                rw [List.map_cons, ih fun u hu => h1 u (by simp at hu ⊢; exact .inr hu), hk]
            rw [hvs] at hl hq
            refine ⟨.num m, by simp, .num _ _ (hpg _ List.mem_cons_self), 0, ?_⟩
            simp only [callDeclS, hd, progS_prim ha, hp, hl, ite_true, hq]
          · cases hev
        · cases hev
    · intro k S v Ss vs t w hv hrel hg hev
      cases hrel with
      | nil =>
        simp only [List.map_nil, applyVal] at hev; cases hev
        have hg' : Holds A (toG t S) := by cases k <;> simpa only [genA] using hg
        exact ⟨v, rfl, hv.mono hg'.sub, _, by simp only [applyValS]; rfl⟩
      | cons h1 hr =>
        rename_i Sa u Ss us
        cases k with
        | zero => exact (Holds.bad hA (by simpa only [genA] using hg)).elim
        | succ k =>
        cases hv with
        | pap _ j g ps ar hc h0 i1 i2 har hlt hps =>
          simp only [genA] at hg
          have h2 := Holds.flat hg hc
          simp only [i2, har] at h2
          have hrel : ListRel (VOK (progS ds) A) (Sa :: Ss) (u :: us) := .cons h1 hr
          have hall : PsOK (progS ds) A j (prms (progS ds) g) (ps ++ u :: us) := PsOK.app hps (flow_ok hrel h2.left)
          have hlen : (ps ++ u :: us).length = ps.length + (Ss.length + 1) := by
            simp [listRel_len hr]
          have hal : ps.map phi ++ phi u :: us.map phi = (ps ++ u :: us).map phi := by simp
          rw [phi_pap h0] at hev
          simp only [List.map_cons, applyVal, progS_arity, har, hal, List.length_map] at hev
          split at hev
          · rename_i hl
            cases hev
            rw [hlen] at hl
            have h3 := h2.right
            rw [ite_eq_left hl] at h3
            refine ⟨.pap g (ps ++ u :: us), (phi_pap h0 _).symm, .pap _ j g _ ar (by rw [hlen]; exact h3 _ List.mem_cons_self) h0
              i1 i2 har (by rw [hlen]; exact hl) hall, _, by simp only [applyValS, har, hlen, hl, ite_true]; rfl⟩
          · rename_i hl
            rw [← List.map_take, ← List.map_drop] at hev
            obtain ⟨r, hr', hev⟩ := bind_ok_inv hev
            have hl' := hl
            rw [hlen] at hl'
            have h3 := h2.right
            rw [ite_eq_right hl'] at h3
            obtain ⟨r', rfl, h4, b, h5⟩ := ihn.call j g _ r i1 i2 (hall.take ar) h3.left hr'
            have hdrop : (ps ++ u :: us).drop ar = (u :: us).drop (ar - ps.length) := by
              rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
            have h6 := listRel_drop (ar - ps.length) hrel
            rw [← hdrop] at h6
            obtain ⟨w', h7, h8, b', h9⟩ := ihn.app k _ r' _ _ t w h4 h6 h3.right hev
            exact ⟨w', h7, h8, _, by simp only [applyValS, har, hl, ite_false, bind, Res.bind, h5, h9]; rfl⟩
        | arr => simp [arrI, applyVal] at hev
        | byt => simp only [phi_byt, bytesI, List.map_cons, applyVal] at hev; cases hev
        | _ => simp [phi, applyVal] at hev

/-- **A run of the program over λpure arrays that returns a number is a run over opaque arrays** by the evaluator with sizes,
    if a table passes the check. -/
theorem opq_of_flow {fuel : Nat} {root : Name} (h : flowA A fuel root ds = true) {n k : Nat}
    (hroot : root ∈ ds.map (·.name)) (hev : callDecl (progL ds) n root [] = .ok (.num k)) :
    ∃ b, callDeclS (progS ds) n root [] = .ok (.num k, b) := by
  simp only [flowA, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hA, h1⟩, h2⟩, h3⟩, h4⟩, h⟩ := h
  have hF : FlOK ds A := by
    refine ⟨hA, fun g hg => ?_, opN_both h4.1 h4.2, fun i d b hi hd hb => ⟨fuel, fun q hq => h q (List.mem_flatMap.2 ⟨.clo i 0, ?_, ?_⟩)⟩⟩
    · refine List.find?_eq_none.2 fun d hd hn => ?_
      have := h3 d hd
      rw [beq_iff_eq.1 hn, hg] at this; cases this
    · exact of_decide_eq_true hi
    · simp only [hd, hb]; exact hq
  obtain ⟨w', h5, -, b, h6⟩ := (flowN hF n).call root root [] _ h1 h2 (fun i o z h _ => by simp at h) (by
    intro q hq
    unfold primG at hq
    split at hq
    · cases hq
    · rename_i hn
      obtain ⟨d, hd, he⟩ := List.mem_map.1 hroot
      exact absurd he (by simpa using List.find?_eq_none.1 hn d hd)) hev
  cases phi_num_inv h5.symm
  exact ⟨b, h6⟩

/-! ## The table

As in `RcRlink/Flow.lean`: the instances of the functions, one for each context of a call, and rounds of the demands. Nothing
of this needs a proof: `flowA` checks the table. -/

/-- One round: the demands `G` that are not met are added. -/
def step (G : Tab → Gen) (m : Std.HashMap Tg (List It)) : Std.HashMap Tg (List It) × Bool :=
  (G (fun t => m.getD t [])).foldl (fun (r : Std.HashMap Tg (List It) × Bool) q =>
    let S := r.1.getD q.1 []
    if decide (q.2 ∈ S) || q.1 = .bad then r else (r.1.insert q.1 (q.2 :: S), true)) (m, false)

/-- The rounds, at most `n`. -/
def rounds (G : Tab → Gen) : Nat → Std.HashMap Tg (List It) → Std.HashMap Tg (List It)
  | 0, m => m
  | n + 1, m => let r := step G m; if r.2 then rounds G n r.1 else r.1

/-- The table of a map. -/
def tabM (m : Std.HashMap Tg (List It)) : Tab := fun t => m.getD t []

/-- The state of the search: the contexts so far, the entries of the table. -/
structure InstS where
  next : Nat := 1
  seen : Std.HashSet Name := {}
  tab : Std.HashMap Tg (List It) := {}

/-- The instances from the work list `w` of functions with their contexts. -/
def instsW (m : Std.HashMap Name (List (FVarId × Name))) (rs : Std.HashMap Name (Std.HashSet Name)) (lim : Nat) :
    Nat → List (Name × Nat) → InstS → InstS
  | 0, _, s => s
  | _, [], s => s
  | n + 1, (g, c) :: w, s =>
    let i := instN g c
    if s.seen.contains i then instsW m rs lim n w s else
    let s := { s with
      seen := s.seen.insert i
      tab := (s.tab.insert (.base i) [.clo g 0]).insert .insts (.clo i 0 :: s.tab.getD .insts []) }
    let (w', s) := (m.getD g []).foldl (fun (r : List (Name × Nat) × InstS) q =>
      let (c', s) := if !(m.contains q.2) then (0, r.2)
        else if (rs.getD q.2 {}).contains g then (c, r.2)
        else if r.2.next < lim then (r.2.next, { r.2 with next := r.2.next + 1 })
        else (0, r.2)
      ((q.2, c') :: r.1, { s with tab := s.tab.insert (.site i q.1) [.clo (instN q.2 c') 0] })) ([], s)
    instsW m rs lim n (w' ++ w) s

/-- **The table** for the main function `root`. -/
def solveA (fuel : Nat) (root : Name) (ds : List (Decl .impure)) (n : Nat) : Std.HashMap Tg (List It) :=
  let m := callsM fuel ds
  let rs := ds.foldl (fun (r : Std.HashMap Name (Std.HashSet Name)) d => r.insert d.name (reach m 1000000 [d.name] {})) {}
  rounds (fun A => flowI (progS ds) A fuel) n (instsW m rs 4000 1000000 [(root, 0)] {}).tab

end PureVeir.Proof.ArrFront.Fl
