module

public import PureVeir.Compiler.StrSrc
public import PureVeir.Proof.ArrFront.USz
import all PureVeir.Compiler.StrSrc
import all PureVeir.Semantics.Builtins
import all Lean.Compiler.LCNF.Basic

/-!
# The language of the added functions: its translation is right

`EvT Q vs t w`: the term `t` has the value `w` where the levels have the values `vs`; a call is a call of the program `Q`.
`EvB` is the same for a body. **`bd_call`**: if the body of a function has the value `w` at the arguments `vs`, then a call of
the function returns `w`. So a function is proved by a derivation of `EvB`, without its code.
-/

@[expose] public section

namespace PureVeir.Proof.StrFront

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain

/-- **How a byte array is a value**: `rdB` reads the bytes, `mkB` makes the value. The proofs about the pass are for any such pair;
    there are two, for the λpure program (`bCtor`) and for the program over opaque arrays. -/
class BRep where
  rdB : IVal → Option (List Nat)
  mkB : List Nat → IVal
  rd_mk : ∀ bs, rdB (mkB bs) = some bs
export BRep (rdB mkB)

/-- In λpure a byte array is a constructor on its bytes. -/
@[reducible] def bCtor : BRep := ⟨bytesOfI?, bytesI, ArrF.bytesOfI?_bytesI⟩

/-- The value of the bytes of a string. -/
abbrev strB [BRep] (s : String) : IVal := mkB (s.toByteArray.data.toList.map (·.toNat))

/-- The code returns `w` at some fuel. -/
def RunC (Q : IProg) (ρ : IEnv) (c : Code .impure) (w : IVal) : Prop := ∃ n, evalCode Q n ρ c = .ok w
/-- The call returns `w` at some fuel. -/
def Call (Q : IProg) (f : Name) (vs : List IVal) (w : IVal) : Prop := ∃ n, callDecl Q n f vs = .ok w

inductive EvT (Q : IProg) (vs : List IVal) : Tm → IVal → Prop
  | v {i : Nat} {w : IVal} : vs[i]? = some w → EvT Q vs (.v i) w
  | n (k : Nat) : EvT Q vs (.n k) (.num k)
  | o1 {f : Name} {a : Tm} {x w : IVal} : EvT Q vs a x → Call Q f [x] w → EvT Q vs (.o1 f a) w
  | o2 {f : Name} {a b : Tm} {x y w : IVal} : EvT Q vs a x → EvT Q vs b y → Call Q f [x, y] w → EvT Q vs (.o2 f a b) w
  | o3 {f : Name} {a b c : Tm} {x y z w : IVal} : EvT Q vs a x → EvT Q vs b y → EvT Q vs c z → Call Q f [x, y, z] w →
      EvT Q vs (.o3 f a b c) w

inductive EvB (Q : IProg) : List IVal → Bd → IVal → Prop
  | ret {vs : List IVal} {t : Tm} {w : IVal} : EvT Q vs t w → EvB Q vs (.ret t) w
  | ifb {vs : List IVal} {f : Name} {a b : Tm} {yes no : Bd} {x y w : IVal} (c : Bool) : EvT Q vs a x → EvT Q vs b y →
      Call Q f [x, y] (boolI c) → EvB Q vs (if c then yes else no) w → EvB Q vs (.ifb f a b yes no) w
  | lt {vs : List IVal} {t : Tm} {k : Bd} {x w : IVal} : EvT Q vs t x → EvB Q (vs ++ [x]) k w → EvB Q vs (.lt t k) w
  | nil {vs : List IVal} {l : Tm} {no co : Bd} {i : CtorInfo} {os : List IVal} {sc : List (Nat × Nat)} {w : IVal} :
      EvT Q vs l (.ctor i os sc) → i.cidx = 0 → EvB Q vs no w → EvB Q vs (.lst l no co) w
  | cons {vs : List IVal} {l : Tm} {no co : Bd} {i : CtorInfo} {h t : IVal} {sc : List (Nat × Nat)} {w : IVal} :
      EvT Q vs l (.ctor i [h, t] sc) → i.cidx = 1 → EvB Q (vs ++ [h, t]) co w → EvB Q vs (.lst l no co) w

/-! ## Environments -/

/-- The levels have the values `vs` in `ρ`, in the variables `T` below `k`. -/
def Inv (T : List Nat) (vs : List IVal) (k : Nat) (ρ : IEnv) : Prop :=
  T.length = vs.length ∧ ∀ i w, vs[i]? = some w → T.getD i 0 < k ∧ IEnv.find? ρ (svV (T.getD i 0)) = some w

/-- `ρ'` has the variables of `ρ` below `k`. -/
def Same (k : Nat) (ρ ρ' : IEnv) : Prop := ∀ y, y < k → IEnv.find? ρ' (svV y) = IEnv.find? ρ (svV y)

theorem Same.rfl {k : Nat} {ρ : IEnv} : Same k ρ ρ := fun _ _ => Eq.refl _
theorem Same.trans {k k' : Nat} {ρ ρ' ρ'' : IEnv} (h : Same k ρ ρ') (h' : Same k' ρ' ρ'') (hk : k ≤ k') : Same k ρ ρ'' :=
  fun y hy => (h' y (Nat.lt_of_lt_of_le hy hk)).trans (h y hy)

theorem Inv.mono {T : List Nat} {vs : List IVal} {k k' : Nat} {ρ ρ' : IEnv} (h : Inv T vs k ρ) (hs : Same k ρ ρ')
    (hk : k ≤ k') : Inv T vs k' ρ' := by
  refine ⟨h.1, fun i w hw => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 i w hw
  exact ⟨Nat.lt_of_lt_of_le h1 hk, (hs _ h1).trans h2⟩

theorem find_hd (ρ : IEnv) (i : Nat) (v : IVal) : IEnv.find? ((svV i, v) :: ρ) (svV i) = some v := by
  simp [IEnv.find?]
theorem find_tl {ρ : IEnv} {i j : Nat} {v : IVal} (h : i ≠ j) : IEnv.find? ((svV i, v) :: ρ) (svV j) = IEnv.find? ρ (svV j) := by
  rw [IEnv.find?_cons, ite_eq_right (by simp [svV, h])]

theorem same_cons (ρ : IEnv) (k : Nat) (v : IVal) : Same k ρ ((svV k, v) :: ρ) := fun _ hy => find_tl (Nat.ne_of_gt hy)

theorem Inv.snoc {T : List Nat} {vs : List IVal} {k x : Nat} {ρ : IEnv} {w : IVal} (h : Inv T vs k ρ) (hx : x < k)
    (hw : IEnv.find? ρ (svV x) = some w) : Inv (T ++ [x]) (vs ++ [w]) k ρ := by
  refine ⟨by simp [h.1], fun i u hu => ?_⟩
  have hl := h.1
  by_cases hi : i < vs.length
  · rw [List.getElem?_append_left hi] at hu
    have h2 := h.2 i u hu
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
    exact h2
  · rw [List.getElem?_append_right (by omega)] at hu
    have hi' : i = vs.length := by
      have := (List.getElem?_eq_some_iff.1 hu).1
      simp only [List.length_cons, List.length_nil] at this
      omega
    subst hi'
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hu
    subst hu
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self]
    exact ⟨hx, hw⟩

/-! ## Terms -/

variable {Q : IProg}

theorem RunC.let {ρ : IEnv} {k n : Nat} {v : LetValue .impure} {ty : Expr} {w r : IVal} {c : Code .impure}
    (h : evalLet Q n ρ v = .ok w) (hc : RunC Q ((svV k, w) :: ρ) c r) : RunC Q ρ (.let (svLet k v ty) c) r := by
  obtain ⟨m, hm⟩ := hc
  refine ⟨n + m + 1, ?_⟩
  rw [evalCode_let]
  have h1 : evalLet Q (n + m) ρ (svLet k v ty).value = .ok w := evalLet_mono _ h (by simp) (Nat.le_add_right _ _)
  rw [h1, Res.bind_ok]
  exact evalCode_mono _ hm (by simp) (Nat.le_add_left _ _)

theorem argVals_svs {ρ : IEnv} : ∀ {xs : List Nat} {vs : List IVal}, ListRel (fun x v => IEnv.find? ρ (svV x) = some v) xs vs →
    argVals ρ (xs.map fun x => .fvar (svV x)).toArray = .ok vs
  | [], [], .nil => rfl
  | x :: xs, v :: vs, .cons h hr => by
    have ih := argVals_svs hr
    simp only [argVals, List.map_cons, List.mapM_cons, argVal, h] at ih ⊢
    rw [show Res.ofOption (some v) = .ok v from rfl, Res.bind_ok, ih, Res.bind_ok]; rfl

theorem fap_run {ρ : IEnv} {xs : List Nat} {vs : List IVal} {f : Name} {w : IVal}
    (hx : ListRel (fun x v => IEnv.find? ρ (svV x) = some v) xs vs) (h : Call Q f vs w) :
    ∃ n, evalLet Q n ρ (.fap f (xs.map fun x => .fvar (svV x)).toArray) = .ok w := by
  obtain ⟨n, h⟩ := h
  exact ⟨n + 1, by rw [Impure.evalLet_fap, argVals_svs hx, Res.bind_ok, h]⟩

/-- **The code of a term** runs on to the code `K` with the value of the term in a variable. -/
theorem tm_run {vs : List IVal} {t : Tm} {w : IVal} (h : EvT Q vs t w) : ∀ {T : List Nat} {k : Nat} {ρ : IEnv}
    {K : Nat → Nat → Code .impure} {r : IVal}, Inv T vs k ρ →
    (∀ ρ' k' x, k ≤ k' → Same k ρ ρ' → x < k' → IEnv.find? ρ' (svV x) = some w → RunC Q ρ' (K x k') r) →
    RunC Q ρ (t.code T k K) r := by
  induction h with
  | v hi =>
    intro T k ρ K r hI hK
    obtain ⟨h1, h2⟩ := hI.2 _ _ hi
    exact hK ρ k _ (Nat.le_refl _) .rfl h1 h2
  | n m =>
    intro T k ρ K r hI hK
    exact .let (n := 1) (Impure.evalLet_lit _ _ _ _) (hK _ _ _ (Nat.le_succ _) (same_cons _ _ _) (Nat.lt_succ_self _) (find_hd _ _ _))
  | o1 ha hc iha =>
    intro T k ρ K r hI hK
    refine iha hI fun ρ1 k1 x h1 s1 hx1 hx => ?_
    obtain ⟨n, hn⟩ := fap_run (.cons hx .nil) hc
    exact .let hn (hK _ _ _ (by omega) (s1.trans (same_cons _ _ _) h1) (Nat.lt_succ_self _) (find_hd _ _ _))
  | o2 ha hb hc iha ihb =>
    intro T k ρ K r hI hK
    refine iha hI fun ρ1 k1 x h1 s1 hx1 hx => ?_
    refine ihb (hI.mono s1 h1) fun ρ2 k2 y h2 s2 hy1 hy => ?_
    obtain ⟨n, hn⟩ := fap_run (.cons ((s2 _ hx1).trans hx) (.cons hy .nil)) hc
    exact .let hn (hK _ _ _ (by omega) ((s1.trans s2 h1).trans (same_cons _ _ _) (by omega)) (Nat.lt_succ_self _) (find_hd _ _ _))
  | o3 ha hb hc hd iha ihb ihc =>
    intro T k ρ K r hI hK
    refine iha hI fun ρ1 k1 x h1 s1 hx1 hx => ?_
    refine ihb (hI.mono s1 h1) fun ρ2 k2 y h2 s2 hy1 hy => ?_
    refine ihc (hI.mono (s1.trans s2 h1) (by omega)) fun ρ3 k3 z h3 s3 hz1 hz => ?_
    obtain ⟨n, hn⟩ := fap_run (.cons ((s3 _ (by omega)).trans ((s2 _ hx1).trans hx)) (.cons ((s3 _ hy1).trans hy) (.cons hz .nil))) hd
    exact .let hn (hK _ _ _ (by omega) (((s1.trans s2 h1).trans s3 (by omega)).trans (same_cons _ _ _) (by omega))
      (Nat.lt_succ_self _) (find_hd _ _ _))

/-! ## Bodies -/

theorem RunC.cases {ρ : IEnv} {cs : Cases .impure} {t : Nat} {c : Code .impure} {r : IVal}
    (ht : (IEnv.find? ρ cs.discr).bind tagOf = some t) (ha : altForTag cs.alts.toList t = some c) (h : RunC Q ρ c r) :
    RunC Q ρ (.cases cs) r := by
  obtain ⟨n, h⟩ := h
  exact ⟨n + 1, by rw [evalCode_cases_alt _ _ _ _ _ _ ht ha, h]⟩

theorem RunC.if {ρ : IEnv} {x : Nat} {yes no : Code .impure} {c : Bool} {r : IVal} (hx : IEnv.find? ρ (svV x) = some (boolI c))
    (h : RunC Q ρ (if c then yes else no) r) : RunC Q ρ (svIf x yes no) r := by
  refine .cases (t := if c then 1 else 0) (c := if c then yes else no) ?_ ?_ h
  · show (IEnv.find? ρ (svV x)).bind tagOf = _
    rw [hx]; rfl
  · cases c <;> rfl

/-- **The code of a body** returns the value of the body. -/
theorem bd_run {vs : List IVal} {b : Bd} {w : IVal} (h : EvB Q vs b w) : ∀ {T : List Nat} {k : Nat} {ρ : IEnv},
    Inv T vs k ρ → RunC Q ρ (b.code T k) w := by
  induction h with
  | ret ht =>
    intro T k ρ hI
    exact tm_run ht hI fun ρ' k' x _ _ _ hx => ⟨1, by rw [evalCode_return, hx]; rfl⟩
  | ifb c ha hb hc _ ih =>
    intro T k ρ hI
    refine tm_run ha hI fun ρ1 k1 x h1 s1 hx1 hx => ?_
    refine tm_run hb (hI.mono s1 h1) fun ρ2 k2 y h2 s2 hy1 hy => ?_
    obtain ⟨n, hn⟩ := fap_run (.cons ((s2 _ hx1).trans hx) (.cons hy .nil)) hc
    refine .let hn (.if (find_hd _ _ _) ?_)
    have hI' := fun m (hm : k2 < m) => hI.mono (k' := m) ((s1.trans s2 h1).trans (same_cons ρ2 k2 (boolI c)) (by omega)) (by omega)
    cases c with
    | true => exact ih (hI' _ (by omega))
    | false => exact ih (hI' _ (by omega))
  | lt ht _ ih =>
    intro T k ρ hI
    exact tm_run ht hI fun ρ' k' x h1 s1 hx1 hx => ih ((hI.mono s1 h1).snoc hx1 hx)
  | nil hl hi _ ih =>
    intro T k ρ hI
    refine tm_run hl hI fun ρ' k' x h1 s1 hx1 hx => ?_
    refine .cases (t := 0) ?_ rfl (ih (hI.mono s1 (by omega)))
    show (IEnv.find? ρ' (svV x)).bind tagOf = _
    rw [hx, ← hi]; rfl
  | cons hl hi _ ih =>
    intro T k ρ hI
    refine tm_run hl hI fun ρ' k' x h1 s1 hx1 hx => ?_
    refine .cases (t := 1) ?_ rfl ?_
    · show (IEnv.find? ρ' (svV x)).bind tagOf = _
      rw [hx, ← hi]; rfl
    rename_i vs' _ _ _ _ hd tl _ _ _
    refine .let (n := 1) (w := hd) (by rw [Impure.evalLet_oproj, hx]; rfl) ?_
    refine .let (n := 1) (w := tl) (by rw [Impure.evalLet_oproj, find_tl (by omega), hx]; rfl) ?_
    have s2 := (same_cons ρ' k' hd).trans (same_cons _ (k' + 1) tl) (Nat.le_succ _)
    have hI2 := (hI.mono (k' := k' + 2) (s1.trans s2 h1) (by omega)).snoc (x := k') (by omega) ((find_tl (by omega)).trans (find_hd _ _ _))
    have hI3 := hI2.snoc (x := k' + 1) (by omega) (find_hd _ _ _)
    simpa using ih (by simpa using hI3)

/-- **A call of a function** returns the value of its body. -/
theorem bd_call {f : Name} {ar : Nat} {b : Bd} {vs : List IVal} {w : IVal} (hd : Q.decl? f = some (bdDecl f ar b))
    (hl : vs.length = ar) (h : EvB Q vs b w) : Call Q f vs w := by
  subst hl
  have hI : Inv (List.range vs.length) vs vs.length (bindParams [] ((List.range vs.length).map svV) vs) := by
    refine ⟨by simp, fun i u hu => ?_⟩
    have hi := (List.getElem?_eq_some_iff.1 hu).1
    have e : (List.range vs.length).getD i 0 = i := by simp [List.getD_eq_getElem?_getD, hi]
    rw [e]
    refine ⟨hi, ?_⟩
    unfold IEnv.find? bindParams
    rw [List.append_nil]
    have hz : ((List.range vs.length).map svV).zip vs = (List.range vs.length).map fun j => (svV j, vs.getD j .erased) := by
      apply List.ext_getElem?
      intro j
      by_cases hj : j < vs.length
      · simp [hj, List.getD_eq_getElem?_getD, List.zip]
      · simp [List.zip, hj]
    rw [hz]
    have hf : List.find? (fun q : FVarId × IVal => q.1 == svV i) (((List.range vs.length).map fun j => (svV j, vs.getD j .erased)).reverse) =
        some (svV i, u) := by
      have hm : (svV i, u) ∈ ((List.range vs.length).map fun j => (svV j, vs.getD j .erased)).reverse :=
        List.mem_reverse.2 (List.mem_map.2 ⟨i, List.mem_range.2 hi, by rw [List.getD_eq_getElem?_getD, hu]; rfl⟩)
      cases hq : List.find? (fun q : FVarId × IVal => q.1 == svV i) (((List.range vs.length).map fun j => (svV j, vs.getD j .erased)).reverse) with
      | none => exact absurd (beq_self_eq_true (svV i)) (List.find?_eq_none.1 hq _ hm)
      | some q =>
        have h1 := List.find?_some hq
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 (List.mem_of_find?_eq_some hq))
        have h2 : j = i := by simpa [svV] using h1
        subst h2
        rw [List.getD_eq_getElem?_getD, hu]; rfl
    rw [hf]; rfl
  obtain ⟨n, hn⟩ := bd_run h hI
  refine ⟨n + 1, ?_⟩
  rw [callDecl_code _ _ _ _ _ (b.code (List.range vs.length) vs.length) hd rfl (by simp [bdDecl]), ← hn]
  congr 1
  congr 1
  simp [declParams, bdDecl, svPar, Function.comp_def]

/-! ## Builtins -/

theorem Call.prim {f : Name} {ar : Nat} {g : List IVal → Option IVal} {vs : List IVal} {w : IVal} (hd : Q.decl? f = none)
    (hp : Q.prim? f = some (ar, g)) (hl : ar = vs.length) (hg : g vs = some w) : Call Q f vs w :=
  ⟨1, by rw [Impure.callDecl_prim _ _ _ _ _ _ hd hp hl, hg]; rfl⟩

theorem Call.det {f : Name} {vs : List IVal} {w w' : IVal} (h : Call Q f vs w) (h' : Call Q f vs w') : w = w' := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, h'⟩ := h'
  have h1 := callDecl_mono _ h (by simp) (Nat.le_add_right n m)
  rw [callDecl_mono _ h' (by simp) (Nat.le_add_left m n)] at h1
  cases h1; rfl

end PureVeir.Proof.StrFront
