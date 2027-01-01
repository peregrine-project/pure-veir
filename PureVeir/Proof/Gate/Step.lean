module

public import PureVeir.Proof.RcReuse.Own
public import PureVeir.Proof.RCBorrowPassFrag
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# The ownership check accepts: one instruction

`Reu.ownB` is a computation; `ownB_sound` tells what an accepted program satisfies. For the theorem that
the check accepts what the pass produces (`PureVeir.Proof.Gate.Pass`) the other direction is needed: here
for one instruction, and for the lists of `inc` and `dec` that the pass inserts.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Bor (takeL takeL_sound rdB pfT stepO lbC initK argsVars_eq)
open PureVeir.Proof.RcMain.Live.Reu (Sp spOf rdV stepZ zsOf resetO reuseO isObjTy ownB JCtx ctxK crJ ownJ tokJ)

variable {Cs Bs : List Name} {Pg : IProg} {F : Name → List Bool} {Y : List FVarId}
  {sp : Name → Option Sp}

/-! ## The parts of the check -/

theorem takeL_complete : ∀ {xs O O' : List FVarId}, O.Perm (xs ++ O') →
    ∃ O₁, takeL xs O = some O₁ ∧ O₁.Perm O'
  | [], O, O', h => ⟨O, rfl, h⟩
  | x :: xs, O, O', h => by
    have hx : x ∈ O := h.symm.subset List.mem_cons_self
    have h1 : (O.erase x).Perm (xs ++ O') := by
      have := h.erase x
      simpa using this
    obtain ⟨O₁, h2, h3⟩ := takeL_complete h1
    refine ⟨O₁, ?_, h3⟩
    simp only [takeL, List.contains_iff_mem.2 hx, ite_true]
    exact h2

theorem argsF_complete : ∀ {as : List (Arg .impure)} {xs : List FVarId}, as = xs.map Arg.fvar →
    argsF as = some xs
  | _, [], h => by subst h; rfl
  | _, x :: xs, h => by subst h; simp only [List.map_cons, argsF, argsF_complete rfl, Option.map_some]

theorem sigO_complete {f : Name} {fd : Decl .impure} {ps : List RTy} (h : SigT Pg f fd ps .obj)
    (hp : ∀ t ∈ ps, t = .obj) : sigO Pg f = some ps.length := by
  obtain ⟨h1, ⟨b, h2⟩, h3, h4⟩ := h
  unfold sigO
  rw [h1]
  simp only [h2, h3, h4]
  rw [if_pos (by simpa using hp)]

/-- The parameters of the declarations with an object result are objects. -/
def ObjPar (Pg : IProg) : Prop := ∀ f fd ps, SigT Pg f fd ps .obj → ∀ t ∈ ps, t = .obj

theorem letT_complete (hob : ObjPar Pg) {pf : Name → Option (List Bool)} {Γ : TEnv} {v : LetValue .impure} {t : RTy}
    (h : LetOK Pg pf Cs Bs Γ v t) : letT Pg pf Cs Bs Γ v = some t := by
  cases h with
  | oproj i x hx => simp [letT, hx]
  | ctor ci args xs ha hx hl h1 h2 h3 h4 h5 =>
    simp only [letT, argsF_complete ha]
    rw [if_pos]
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨hx, hl⟩, h1⟩, h2⟩, h4⟩, h5⟩
  | ctor0 ci args ha hz h1 h2 h3 =>
    simp only [letT, ha, argsF]
    rw [if_pos]
    simp [hz, h1, h2, h3]
  | erased => rfl
  | lit n hn => simp [letT, hn]
  | slit l n w hl =>
    cases l <;> first | (cases hl; done) | (simp only [letT, hl, Option.map_some])
  | call f args xs fd ps fl ha hx hs hp hl hf hfl =>
    simp only [letT, argsF_complete ha, hs.1, sigO_complete hs hp, hf]
    rw [if_pos]
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨hx, hl⟩, hfl⟩
  | prim f args xs ps rt ha hpos hx hf hs hpf =>
    simp only [letT, argsF_complete ha, hs.1, hs.2.2, hpf]
    rw [if_pos]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hpos, hx⟩, hf⟩, hs.2.1⟩
  | pap g args xs fd ps ha hx hg hs hl =>
    simp only [letT, argsF_complete ha, sigO_complete hs (hob _ _ _ hs)]
    rw [if_pos]
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨⟨hx, hg⟩, hl⟩
  | app h x hh hx => simp [letT, hh, hx]

/-! ## One instruction -/

variable {K : JCtx} {Γ : TEnv} {O V : List FVarId} {W : List (FVarId × Nat)}
  {Z : List (FVarId × FVarId × Nat)} {σ δ : Nat}

theorem ownB_ret {x : FVarId} (hx : Γ.find x = some .obj) :
    ownB Pg F Cs Bs sp Y K Γ [x] V [] Z σ δ (.return x) = true := by
  rw [ownB]; simp [hx]

theorem ownB_inc {x : FVarId} {N : Nat} {k : Code .impure} (hx : Γ.find x = some .obj)
    (hr : rdB Y O V x = true) (hN : N + δ ≤ σ + lbC k)
    (hk : ownB Pg F Cs Bs sp Y K Γ (List.replicate N x ++ O) V W [] σ (δ + N) k = true) :
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (RC.mkInc x N k) = true := by
  unfold RC.mkInc
  rw [ownB]; simp [hx, hr, hN, hk]

/-- A `dec` of an owned variable that is no token variable. -/
theorem ownB_dec {x : FVarId} {k : Code .impure} {O' : List FVarId} (hx : Γ.find x = some .obj)
    (hW : x ∉ W.map Prod.fst) (hO : O.Perm (x :: O'))
    (hk : ∀ O₁, O₁.Perm O' → ownB Pg F Cs Bs sp Y K Γ O₁ [] W [] (σ + 1) δ k = true) :
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (RC.mkDec x k) = true := by
  unfold RC.mkDec
  rw [ownB]
  have h1 : W.find? (·.1 == x) = none := by
    rw [List.find?_eq_none]
    intro w hw h
    exact hW (List.mem_map.2 ⟨w, hw, by simpa using h⟩)
  obtain ⟨O₁, h2, h3⟩ := takeL_complete (xs := [x]) hO
  have h4 : takeL (List.replicate 1 x) O = some O₁ := h2
  simp only [hx, h1, h4, decide_true, Bool.true_and]
  exact hk O₁ h3

/-- A `dec` of a token variable. -/
theorem ownB_decTok {x : FVarId} {n : Nat} {k : Code .impure} (hx : Γ.find x = some .obj)
    (hnd : (W.map Prod.fst).Nodup) (hW : (x, n) ∈ W)
    (hk : ownB Pg F Cs Bs sp Y K Γ O [] (W.erase (x, n)) [] σ δ k = true) :
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (RC.mkDec x k) = true := by
  unfold RC.mkDec
  rw [ownB]
  have h1 : W.find? (·.1 == x) = some (x, n) := by
    clear hk
    induction W with
    | nil => cases hW
    | cons w W ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rw [List.find?_cons]
      rcases List.mem_cons.1 hW with rfl | hW
      · simp
      · have : (w.1 == x) = false := by
          simp only [beq_eq_false_iff_ne]
          rintro rfl
          exact hnd.1 (List.mem_map.2 ⟨_, hW, rfl⟩)
        rw [this]; exact ih hnd.2 hW
  simp only [hx, h1, decide_true, Bool.true_and]
  exact hk

theorem ownB_let {d : LetDecl .impure} {k : Code .impure} {t : RTy} {O' V' : List FVarId} {a : Nat}
    (hob : ObjPar Pg) (hsp : spOf sp d.value = none) (hv : LetOK Pg (pfT Pg) Cs Bs Γ d.value t)
    (hty : rtyOf d.type = .ok t) (hy : Γ.find d.fvarId = none) (hO : d.fvarId ∉ O) (hV : d.fvarId ∉ V)
    (hW : d.fvarId ∉ W.map Prod.fst) (hr : rdV Pg Γ Y O V d.value = true)
    (hs : stepO Pg F Y O V d.fvarId d.value t = some (O', V', a)) (hδ : δ ≤ σ + a)
    (hk : ∀ Z', ownB Pg F Cs Bs sp Y K ((d.fvarId, t) :: Γ) O' V' W Z' (σ + a) δ k = true) :
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (.let d (initK d.value d.fvarId k)) = true := by
  have hO' : O.contains d.fvarId = false := contains_false hO
  have hV' : V.contains d.fvarId = false := contains_false hV
  have hW' : (W.map Prod.fst).contains d.fvarId = false := contains_false hW
  unfold initK
  cases hh : RC.initHdr d.value with
  | none =>
    simp only
    rw [ownB]
    simp only [hsp, letT_complete hob hv, hty, hy, hO', hV', hW', hr, hs, hδ, hh, hk, decide_true,
      Bool.not_false, Bool.and_self]
  | some w =>
    simp only [RC.mkInit]
    rw [ownB]
    simp only [hsp, letT_complete hob hv, hty, hy, hO', hV', hW', hr, hs, hδ, hh, hk, decide_true,
      Bool.not_false, Bool.and_self, BEq.rfl]

/-- A reset without mask. -/
theorem ownB_reset {d : LetDecl .impure} {k : Code .impure} {f : Name} {x : FVarId} {n : Nat}
    {fd : Decl .impure} {O' : List FVarId}
    (hv : d.value = .fap f #[.fvar x]) (hsp : sp f = some (.reset n 0)) (hs : SigT Pg f fd [.obj] .obj)
    (hty : rtyOf d.type = .ok .obj) (hx : Γ.find x = some .obj) (hy : Γ.find d.fvarId = none)
    (hO : d.fvarId ∉ O) (hV : d.fvarId ∉ V) (hY : d.fvarId ∉ Y) (hW : d.fvarId ∉ W.map Prod.fst)
    (hp : O.Perm (x :: O')) (hn : 0 < n) (hδ : δ ≤ σ + 1)
    (hk : ∀ O₁, O₁.Perm O' →
      ownB Pg F Cs Bs sp Y K ((d.fvarId, .obj) :: Γ) O₁ [] ((d.fvarId, n) :: W) [] (σ + 1) δ k = true) :
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (.let d k) = true := by
  have hO' : O.contains d.fvarId = false := contains_false hO
  have hV' : V.contains d.fvarId = false := contains_false hV
  have hY' : Y.contains d.fvarId = false := contains_false hY
  have hW' : (W.map Prod.fst).contains d.fvarId = false := contains_false hW
  obtain ⟨O₁, h2, h3⟩ := takeL_complete (xs := [x]) hp
  have hm : (List.range n).filter (Nat.testBit 0) = [] := by
    rw [List.filter_eq_nil_iff]; intro i _; simp
  have hsg : sigO Pg f = some 1 := sigO_complete hs (by simp)
  have hso : spOf sp d.value = some (.reset n 0) := by rw [hv]; exact hsp
  rw [ownB]
  simp only [hso, isObjTy, hty, Bool.true_and]
  have : resetO Pg Y Γ O V W Z σ δ n 0 d.fvarId d.value = some (O₁, []) := by
    rw [hv]
    simp only [resetO, h2, hm, zsOf, hsg, hx, hy, hO', hV', hY', hW', hn, decide_true, Bool.not_false,
      Bool.and_self, List.length_nil, Nat.zero_add, hδ, ite_true]
  rw [this]
  simpa using hk O₁ h3

theorem ownB_reuse {d : LetDecl .impure} {k : Code .impure} {f : Name} {args : Array (Arg .impure)}
    {w : FVarId} {ys : List FVarId} {t : Nat} {fd : Decl .impure} {ps : List RTy} {O' : List FVarId}
    (hv : d.value = .fap f args) (hsp : sp f = some (.reuse t ys.length)) (hs : SigT Pg f fd ps .obj)
    (hps : ∀ t ∈ ps, t = .obj) (hl : ys.length + 1 = ps.length)
    (ha : args.toList = (w :: ys).map Arg.fvar) (hty : rtyOf d.type = .ok .obj)
    (hx : ∀ x ∈ w :: ys, Γ.find x = some .obj) (hy : Γ.find d.fvarId = none)
    (hO : d.fvarId ∉ O) (hV : d.fvarId ∉ V) (hY : d.fvarId ∉ Y) (hW : d.fvarId ∉ W.map Prod.fst)
    (hw : (w, ys.length) ∈ W) (hp : O.Perm (ys ++ O')) (hδ : δ ≤ σ + ys.length)
    (hk : ∀ O₁, O₁.Perm (d.fvarId :: O') → ownB Pg F Cs Bs sp Y K ((d.fvarId, .obj) :: Γ) O₁ V
      (W.erase (w, ys.length)) [] (σ + ys.length) δ k = true) :
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (.let d k) = true := by
  have hO' : O.contains d.fvarId = false := contains_false hO
  have hV' : V.contains d.fvarId = false := contains_false hV
  have hY' : Y.contains d.fvarId = false := contains_false hY
  have hW' : (W.map Prod.fst).contains d.fvarId = false := contains_false hW
  obtain ⟨O₁, h2, h3⟩ := takeL_complete hp
  have hsg : sigO Pg f = some (ys.length + 1) := by rw [hl]; exact sigO_complete hs hps
  have hso : spOf sp d.value = some (.reuse t ys.length) := by rw [hv]; exact hsp
  have hw1 : Γ.find w = some .obj := hx w List.mem_cons_self
  have hys : (ys.all fun x => decide (Γ.find x = some .obj)) = true := by
    simpa using fun x h => hx x (List.mem_cons_of_mem _ h)
  rw [ownB]
  simp only [hso, isObjTy, hty, Bool.true_and]
  have : reuseO Pg Y Γ O V W σ δ ys.length d.fvarId d.value = some (O₁, W.erase (w, ys.length)) := by
    rw [hv]
    simp only [reuseO, argsF_complete ha, h2, hsg, hw1, hys, hy, hO', hV', hY', hW', hw, hδ, decide_true,
      Bool.not_false, Bool.and_self, ite_true]
  rw [this]
  exact hk _ (h3.cons _)

theorem ownB_jmp {j : FVarId} {args : Array (Arg .impure)} {xs : List FVarId}
    (ha : args.toList = xs.map Arg.fvar) (hx : ∀ x ∈ xs, Γ.find x = some .obj)
    (hO : O.Perm (xs ++ ownJ K j)) (hc : (crJ K j).length + δ ≤ σ + xs.length) (hW : W.Perm (tokJ K j)) :
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (.jmp j args) = true := by
  obtain ⟨O₁, h2, h3⟩ := takeL_complete (O' := []) (by simpa using hO)
  obtain rfl : O₁ = [] := h3.eq_nil
  rw [ownB]
  have : (xs.all fun x => decide (Γ.find x = some .obj)) = true := by simpa using hx
  simp only [argsF_complete ha, this, h2, args_size_eq ha, hc, List.isPerm_iff.2 hW, decide_true, BEq.rfl, Bool.and_self]

theorem tagsB_complete {m : Nat} {as : Array (Alt .impure)}
    (h : ∀ (j k : Nat), (as[j]?.bind ctorTag?) = some k → k < m) : tagsB m as.toList = true := by
  refine List.all_eq_true.2 fun a ha => ?_
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 ha)
  split
  · rename_i k hk
    exact decide_eq_true (h j k (by rw [Array.getElem?_eq_getElem hj]; exact hk))
  · rfl

theorem nodupB_complete : ∀ {xs : List FVarId}, xs.Nodup → nodupB xs = true
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨contains_false h.1, nodupB_complete h.2⟩

theorem ownB_casesO {cs : Cases .impure} (hx : Γ.find cs.discr = some .obj) (hr : rdB Y O V cs.discr = true)
    (ht : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (hk : ∀ a ∈ cs.alts.toList, ownB Pg F Cs Bs sp Y K Γ O V W [] σ δ a.getCode = true) :
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (.cases cs) = true := by
  rw [ownB, hx]
  simp only [hr, tagsB_complete ht, Bool.true_and]
  exact List.all_eq_true.2 fun a _ => hk a.1 (Array.mem_toList_iff.2 a.2)

theorem ownB_casesS {cs : Cases .impure} {w : Nat} (hx : Γ.find cs.discr = some (.u w))
    (ht : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w)
    (hk : ∀ a ∈ cs.alts.toList, ownB Pg F Cs Bs sp Y K Γ O V W [] σ δ a.getCode = true) :
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (.cases cs) = true := by
  rw [ownB, hx]
  simp only [tagsB_complete ht, Bool.true_and]
  exact List.all_eq_true.2 fun a _ => hk a.1 (Array.mem_toList_iff.2 a.2)

theorem ownB_jp {d : FunDecl .impure} {k : Code .impure} {ps : List RTy} {own : List FVarId}
    {Wj : List (FVarId × Nat)}
    (hown : own = O.filter fun x => (RC.fv (ctxK K).jpFV d.value).contains x && !(jpParams d).contains x)
    (hWj : Wj = W.filter fun w => (RC.fv (ctxK K).jpFV d.value).contains w.1 && !(jpParams d).contains w.1)
    (hps : d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps) (hpo : ∀ t ∈ ps, t = .obj)
    (hnd : (jpParams d).Nodup) (hpn : ∀ p ∈ jpParams d, Γ.find p = none) (hj : Γ.find d.fvarId = none)
    (hon : own.Nodup) (hoo : ∀ z ∈ own, Γ.find z = some .obj)
    (hwo : ∀ w ∈ Wj, Γ.find w.1 = some .obj) (hY : ∀ y ∈ Y, y ∉ jpParams d)
    (hb : ownB Pg F Cs Bs sp Y K (tParams Γ (jpParams d)) (jpParams d ++ own) [] Wj [] (min 1 (σ - δ)) 0
      d.value = true)
    (hk : ownB Pg F Cs Bs sp Y ((d.fvarId, List.replicate (min 1 (σ - δ)) true, own, Wj) :: K) Γ O V W [] σ δ k = true) :
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (.jp d k) = true := by
  subst hown hWj
  rw [ownB]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, nodupB_complete hnd⟩, by simpa using hpn⟩, by simpa using hj⟩, nodupB_complete hon⟩, ?_⟩, ?_⟩,
    by simpa using hY⟩, hb⟩, hk⟩
  · rw [hps]; simpa using hpo
  · exact List.all_eq_true.2 fun z hz => decide_eq_true (hoo z hz)
  · exact List.all_eq_true.2 fun w hw => decide_eq_true (hwo w hw)

/-! ## The increments and the decrements of the pass -/

theorem lbC_incs (k : Code .impure) : ∀ l, lbC (RC.incs l k) = lbC k
  | [] => rfl
  | (x, n) :: l => by
    simp only [RC.incs]
    split
    · exact lbC_incs k l
    · simp only [RC.mkInc, lbC]; exact lbC_incs k l

theorem lbC_decs (k : Code .impure) : ∀ l, lbC (RC.decs l k) = lbC k
  | [] => rfl
  | x :: l => by simp only [RC.decs, RC.mkDec, lbC]; exact lbC_decs k l

theorem ownB_incs {k : Code .impure} : ∀ (l : List (FVarId × Nat)) {O : List FVarId} {Z : List (FVarId × FVarId × Nat)}
    {δ : Nat}, (∀ p ∈ l, p.2 ≠ 0 → Γ.find p.1 = some .obj ∧ rdB Y O V p.1 = true) →
    incsSum l + δ ≤ σ + lbC k →
    (∀ O' Z', O'.Perm (incsList l ++ O) → ownB Pg F Cs Bs sp Y K Γ O' V W Z' σ (δ + incsSum l) k = true) →
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ (RC.incs l k) = true
  | [], O, Z, δ, _, _, hk => by
    simpa [incsSum, RC.incs] using hk O Z (by simp [incsList])
  | (x, n) :: l, O, Z, δ, hr, hN, hk => by
    have hs : incsSum ((x, n) :: l) = n + incsSum l := by simp [incsSum]
    simp only [RC.incs]
    split
    · rename_i hn
      have hn : n = 0 := by simpa using hn
      subst hn
      refine ownB_incs l (fun p hp => hr p (List.mem_cons_of_mem _ hp)) (by omega) fun O' Z' hO => ?_
      have := hk O' Z' (by simpa [incsList] using hO)
      rw [hs, Nat.zero_add] at this
      exact this
    · rename_i hn
      obtain ⟨h1, h2⟩ := hr (x, n) List.mem_cons_self (by simpa using hn)
      refine ownB_inc h1 h2 (by rw [lbC_incs]; omega) (ownB_incs l (fun p hp h0 => ?_) (by omega) fun O' Z' hO => ?_)
      · obtain ⟨h3, h4⟩ := hr p (List.mem_cons_of_mem _ hp) h0
        refine ⟨h3, ?_⟩
        simp only [rdB, Bool.or_eq_true, List.contains_iff_mem, List.mem_append] at h4 ⊢
        rcases h4 with (h4 | h4) | h4
        · exact .inl (.inl (.inr h4))
        · exact .inl (.inr h4)
        · exact .inr h4
      · have := hk O' Z' (hO.trans (by
          simp only [incsList, List.flatMap_cons, List.append_assoc]
          exact List.perm_append_comm_assoc _ _ _))
        rw [hs] at this
        rw [Nat.add_assoc]; exact this

end PureVeir.Proof.RcMain.Gate
