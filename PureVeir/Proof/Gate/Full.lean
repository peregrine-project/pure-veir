module

public import PureVeir.Proof.Gate.FollowB
public import PureVeir.Proof.Gate.Source
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The whole gate accepts every source program of the class

`classR root ds`: `classS root ds`, and each jump goes to a join point in scope. `classR_accepts`: after the pass
`uqP` the gate `rcCheckR` accepts, for all kinds of the emitter with borrowed projections. The fuel of the gate is the
depth of the counted program (`fuelR`), so that no program is refused because it is deep.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.Uniq
open PureVeir.Proof.RcMain.Live.Reu
open PureVeir.Proof.RcRlink (Kd Cnt cntOf cntGate srcD srcB rcCheckR fwdB)

/-! ## Jumps go to join points in scope -/

mutual
/-- Each jump goes to a join point in scope; `L`: the join points in scope. -/
def lblC (L : List FVarId) : Code .impure → Bool
  | .let _ k => lblC L k
  | .jp (.mk j _ _ _ v) k => lblC L v && lblC (j :: L) k
  | .cases (.mk _ _ _ alts) => lblAs L alts
  | .jmp j _ => L.contains j
  | _ => true

def lblAs (L : List FVarId) : Array (Alt .impure) → Bool
  | ⟨l⟩ => lblAl L l

def lblAl (L : List FVarId) : List (Alt .impure) → Bool
  | [] => true
  | a :: l => lblA L a && lblAl L l

def lblA (L : List FVarId) : Alt .impure → Bool
  | .ctorAlt _ c _ => lblC L c
  | .default c => lblC L c
  | .alt _ _ _ _ => false
end

/-- The names of the join points in scope after the renaming are no names of tokens. -/
def LbOK (σ : Rn) (L : List FVarId) : Prop := ∀ j ∈ L, tkB (σ.ap j) = false

theorem LbOK.cons {σ : Rn} {L : List FVarId} (h : LbOK σ L) (x : FVarId) (n : Nat) : LbOK ((x, uN n) :: σ) L := by
  intro j hj
  unfold Rn.ap
  rw [List.find?_cons]
  split
  · rfl
  · exact h j hj

theorem LbOK.new {σ : Rn} {L : List FVarId} (h : LbOK σ L) (x : FVarId) (n : Nat) : LbOK ((x, uN n) :: σ) (x :: L) := by
  intro j hj
  rcases List.mem_cons.1 hj with rfl | hj
  · unfold Rn.ap; rw [List.find?_cons]; simp [tkB_uN]
  · exact h.cons x n j hj

theorem LbOK.params {L : List FVarId} : ∀ (xs : List FVarId) {σ : Rn} (n : Nat), LbOK σ L → LbOK (rnB σ xs n) L
  | [], _, _, h => h
  | x :: xs, _, n, h => by rw [rnB]; exact LbOK.params xs (n + 1) (h.cons x n)

theorem jumps_cases (cs : Cases .impure) : jumps (.cases cs) = cs.alts.toList.flatMap fun a => jumps a.getCode := by
  rw [jumps]; exact flat_attach _ _

mutual
theorem jumps_uqC (σ : Rn) (n : Nat) (L : List FVarId) (hL : LbOK σ L) : ∀ c : Code .impure, lblC L c = true →
    ∀ j ∈ jumps (uqC σ n c).1, tkB j = false
  | .let d k, h => by
    rw [lblC] at h
    rw [uqC, jumps]
    exact jumps_uqC _ (n + 1) L (hL.cons _ n) k h
  | .jp (.mk j b ps t v) k, h => by
    rw [lblC, Bool.and_eq_true] at h
    have h1 := jumps_uqC (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) L (hL.params _ _) v h.1
    have h2 := jumps_uqC ((j, uN n) :: σ) (uqC (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) v).2 (j :: L)
      (hL.new j n) k h.2
    rw [uqC]
    dsimp only
    split
    · rw [jumps]
      intro i hi
      exact (List.mem_append.1 hi).elim (h1 i) (h2 i)
    · exact h2
  | .cases (.mk _ _ x alts), h => by
    rw [lblC] at h
    rw [uqC, jumps_cases]
    intro j hj
    obtain ⟨a, ha, hj⟩ := List.mem_flatMap.1 hj
    exact jumps_uqAs σ n L hL alts h a ha j hj
  | .return x, _ => by rw [uqC]; simp [jumps]
  | .jmp j as, h => by
    rw [lblC, List.contains_iff_mem] at h
    rw [uqC]
    simp only [jumps, List.mem_singleton]
    rintro _ rfl
    exact hL j h
  | .unreach _, _ => by rw [uqC]; simp [jumps]
  | .uset .., _ => by rw [uqC]; simp [jumps]
  | .sset .., _ => by rw [uqC]; simp [jumps]
  | .inc .., _ => by rw [uqC]; simp [jumps]
  | .dec .., _ => by rw [uqC]; simp [jumps]
  | .oset .., _ => by rw [uqC] <;> simp [jumps]
  | .setTag .., _ => by rw [uqC] <;> simp [jumps]
  | .del .., _ => by rw [uqC] <;> simp [jumps]
  | .fun _ _ hh, _ => by cases hh

theorem jumps_uqAs (σ : Rn) (n : Nat) (L : List FVarId) (hL : LbOK σ L) : ∀ as : Array (Alt .impure),
    lblAs L as = true → ∀ a ∈ (uqAs σ n as).1.toList, ∀ j ∈ jumps a.getCode, tkB j = false
  | ⟨l⟩, h => by rw [lblAs] at h; rw [uqAs]; exact jumps_uqAl σ n L hL l h

theorem jumps_uqAl (σ : Rn) (n : Nat) (L : List FVarId) (hL : LbOK σ L) : ∀ l : List (Alt .impure),
    lblAl L l = true → ∀ a ∈ (uqAl σ n l).1, ∀ j ∈ jumps a.getCode, tkB j = false
  | [], _ => by rw [uqAl]; intro a ha; cases ha
  | a :: l, h => by
    rw [lblAl, Bool.and_eq_true] at h
    rw [uqAl]
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact jumps_uqA σ n L hL a h.1
    · exact jumps_uqAl σ _ L hL l h.2 b hb

theorem jumps_uqA (σ : Rn) (n : Nat) (L : List FVarId) (hL : LbOK σ L) : ∀ a : Alt .impure,
    lblA L a = true → ∀ j ∈ jumps (uqA σ n a).1.getCode, tkB j = false
  | .ctorAlt _ c _, h => by rw [lblA] at h; rw [uqA]; exact jumps_uqC σ n L hL c h
  | .default c, h => by rw [lblA] at h; rw [uqA]; exact jumps_uqC σ n L hL c h
  | .alt _ _ _ hh, _ => by cases hh
end

theorem jumps_subK (e : FVarId) : ∀ c : Code .impure, jumps (subK e c) = jumps c := by
  refine code_ind' (fun d k ih => ?_) (fun d k ih1 ih2 => ?_) (fun cs ih => ?_) (fun x n cc pp k h _ => ?_)
    (fun x n cc pp o k h _ => ?_) (fun j as => ?_) (fun x => ?_) fun c ho => ?_
  · rw [subK, jumps, jumps, ih]
  · rw [subK, jumps, jumps, RCPass.funWith_value, ih1, ih2]
  · rw [subK_cases, jumps_cases, jumps_cases, toList_mapAlts]
    exact flatMap_eq fun a ha => ih a ha
  · rw [subK] <;> simp
  · rw [subK] <;> simp
  · rw [subK, jumps, jumps]
  · rw [subK_return]
  · cases c <;> first | exact absurd ho id | (rw [subK] <;> simp)

theorem jumps_subB (e : FVarId) (c : Code .impure) : jumps (subB e c) = jumps c := by
  unfold subB
  split
  · exact jumps_subK e c
  · rw [jumps, jumps_subK]

/-- Each jump of the declaration goes to a join point in scope. -/
def lblD (d : Decl .impure) : Bool := lblC [] (bodyD d)

theorem jumps_outD {e : FVarId} {d : Decl .impure} {b : Code .impure} (hv : d.value = .code b) (h : lblD d = true) :
    ∀ j ∈ jumps (bodyD (outD e d)), isTok j = false := by
  intro j hj
  rw [outD_body hv, jumps_subB] at hj
  rw [isTok_eq]
  refine jumps_uqC _ _ [] (fun j hj => by cases hj) b ?_ j hj
  unfold lblD bodyD at h
  rwa [hv] at h

/-! ## The gate -/

/-- **The class of source programs for the whole gate**: `classS`, and each jump goes to a join point in scope. -/
def classR (root : Name) (ds : List (Decl .impure)) : Bool :=
  classS root ds && (keep (reachD root ds) ds).all lblD

variable {e : FVarId} {root : Name} {ds : List (Decl .impure)} {K : Kd} {fc : Nat}

theorem classX_jumps {Es : List MemCall} (h : classX Es root ds = true)
    (hl : (keep (reachD root ds) ds).all lblD = true) : JmpOK (srcD e root (uqP ds)) := by
  unfold classX at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h hl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, -⟩, hD⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  intro d' hd'
  rw [srcD_uq] at hd'
  obtain ⟨d, h1, rfl⟩ := List.mem_map.1 hd'
  obtain ⟨h2, h3⟩ := List.mem_filter.1 h1
  have hm : d ∈ keep (reachD root ds) ds :=
    List.mem_filter.2 ⟨h2, List.contains_iff_mem.2 (reachD_uq hn _ (List.contains_iff_mem.1 h3))⟩
  obtain ⟨b, hv, -⟩ := tyD_code (hD d hm).1.1
  exact jumps_outD hv (hl d hm)

theorem classR_jumps (h : classR root ds = true) : JmpOK (srcD e root (uqP ds)) := by
  unfold classR at h
  rw [Bool.and_eq_true] at h
  exact classX_jumps h.1 h.2

/-- **The gate accepts every program of the class after `uqP`**, for all kinds of the emitter with borrowed
    projections: the source check, the check of the counted program and the check that the counted program follows the
    source. The fuel is any number from the depth of the counted program on. -/
theorem classR_accepts (hp : K.projB = true) (hf : freshE e = true) (h : classR root ds = true)
    (hfc : depP (cntOf e root (uqP ds) K).dr ≤ fc) :
    rcCheckR fc e root (uqP ds) (cntOf e root (uqP ds) K) = true := by
  have hS : classS root ds = true := by unfold classR at h; exact (Bool.and_eq_true _ _ ▸ h).1
  obtain ⟨h0, h1, h2, h3⟩ := classS_sound (rrd := K.rrd) hf hS
  unfold rcCheckR
  simp only [Bool.and_eq_true]
  rw [cntOf_eq] at hfc ⊢
  exact ⟨⟨h0, infer_accepts h1 hp h2 rfl h3⟩, h1.fwd hp (classR_jumps h) hfc⟩

end PureVeir.Proof.RcMain.Gate
