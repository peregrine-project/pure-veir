module

public import PureVeir.Proof.Loop.KnotR
import all Veir.Interpreter.Memory

/-!
# The converse of the loop relation: operations and runtime

`Loop/Rel.lean` compares a run with loops and the run with calls by `Ref`: the first may fail when the second returns. Here
is the other direction: `Con R x y`, if `y` returns, `x` returns with a related result. The proofs are those of
`Loop/Rel.lean` and `Loop/KnotR.lean`; the relation `MR` of the memories is the same.
-/

@[expose] public section

namespace PureVeir.Proof.Loop.Conv

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Arena
open PureVeir.Proof.RcMain PureVeir.Proof.Ren
open PureVeir.Proof.Mpn (toLimbs argPtr)

/-! ## Outcomes -/

/-- If `y` returns, `x` returns, with a result related by `R`. -/
def Con {α β : Type} (R : α → β → Prop) (x : Interp α) (y : Interp β) : Prop :=
  ∀ b, y = .ok b → ∃ a, x = .ok a ∧ R a b

section
variable {α β γ δ ε : Type}

theorem Con.fail {R : α → β → Prop} {e : Option OperationPtr} {x : Interp α} : Con R x (.fail e) :=
  fun _ h => nomatch h

theorem Con.ub {R : α → β → Prop} {e : Option OperationPtr} {x : Interp α} : Con R x (.ub e) :=
  fun _ h => nomatch h

theorem Con.ok {R : α → β → Prop} {a : α} {b : β} (h : R a b) : Con R (.ok a) (.ok b) :=
  fun _ hb => by cases hb; exact ⟨a, rfl, h⟩

theorem Con.bind {R : α → β → Prop} {S : γ → δ → Prop} {x : Interp α} {y : Interp β} {f : α → Interp γ}
    {g : β → Interp δ} (h : Con R x y) (hf : ∀ a b, R a b → Con S (f a) (g b)) : Con S (x >>= f) (y >>= g) := by
  intro c hc
  obtain ⟨b, h1, h2⟩ := Interp.bind_eq_ok hc
  obtain ⟨a, rfl, h3⟩ := h b h1
  exact hf a b h3 c h2

theorem Con.mono {R S : α → β → Prop} {x : Interp α} {y : Interp β} (h : Con R x y) (hf : ∀ a b, R a b → S a b) :
    Con S x y := fun b hb => by
  obtain ⟨a, h1, h2⟩ := h b hb; exact ⟨a, h1, hf a b h2⟩

theorem Con.trans {R : α → β → Prop} {S : β → ε → Prop} {Q : α → ε → Prop} {x : Interp α}
    {y : Interp β} {z : Interp ε} (h : Con R x y) (h' : Con S y z) (hq : ∀ a b c, R a b → S b c → Q a c) :
    Con Q x z := fun c hc => by
  obtain ⟨b, h1, h2⟩ := h' c hc
  obtain ⟨a, h3, h4⟩ := h b h1
  exact ⟨a, h3, hq a b c h4 h2⟩

theorem Con.of_map {R : α → β → Prop} {x : Interp α} {g : α → β} (h : ∀ a, x = .ok a → R a (g a)) :
    Con R x (x.map g) := by
  cases x with
  | ok a => exact .ok (h a rfl)
  | fail e => exact .fail
  | ub e => exact .ub

/-- From the relation in both directions. -/
theorem Con.two {R : α → β → Prop} {S : β → α → Prop} {x : Interp α} {y : Interp β} (h : Ref R x y)
    (h' : Ref S y x) : Con R x y := by
  rintro b rfl
  rcases h with ⟨e, rfl⟩ | ⟨_, h⟩ | ⟨a, _, rfl, h, hr⟩
  · rcases h' with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, _, -, h', -⟩ <;> cases h'
  · cases h
  · cases h; exact ⟨a, rfl, hr⟩
end

variable {T : MTy → TypeAttr} {φ : Nat → Nat} {m₁ m₂ : MemoryState}

/-! ## Memory -/

theorem be_symm {m m' : MemoryState} (h : BE m m') : BE m' m :=
  ⟨fun a => (h.bytes a).symm, h.objects.symm, h.globals.symm, h.heapLimit.symm, h.depth.symm⟩

theorem store_con {j : Nat} (h : MR φ m₁ m₂) (p : Pointer) (v : RuntimeValue) :
    Con (Res φ j m₁) (m₁.llvmStore p v) (m₂.llvmStore p v) := by
  obtain ⟨F, hb, h2⟩ := h.ex
  refine Con.trans ?_ (Con.two (hb.llvmStore p v) ((be_symm hb).llvmStore p v)) fun _ _ _ h1 h2 => Res.be h1 h2
  rw [rf_llvmStore]
  refine Con.of_map fun m' he => ?_
  obtain ⟨ho, -, -, hd⟩ := MemoryState.llvmStore_objects he
  exact ⟨MR.bytes h2 h.nla ho hd, hd, .of_objects ho⟩

theorem memcpy_con {j : Nat} (h : MR φ m₁ m₂) (p q : Pointer) (n : Nat) :
    Con (Res φ j m₁) (m₁.memcpy p q n) (m₂.memcpy p q n) := by
  obtain ⟨F, hb, h2⟩ := h.ex
  refine Con.trans ?_ (Con.two (hb.memcpy p q n) ((be_symm hb).memcpy p q n)) fun _ _ _ h1 h2 => Res.be h1 h2
  rw [rf_memcpy]
  refine Con.of_map fun m' he => ?_
  obtain ⟨ho, hd⟩ := memcpy_objects he
  exact ⟨MR.bytes h2 h.nla ho hd, hd, .of_objects ho⟩

theorem alloc_con {j : Nat} (h : MR φ m₁ m₂) (n : UInt64) {f₁ f₂ : Option Nat}
    (hf : (f₁ = none ∧ f₂ = none) ∨ (f₁ = some m₁.depth ∧ f₂ = some m₂.depth ∧ j < m₁.depth)) :
    Con (fun a b => a.2 = b.2 ∧ Res φ j m₁ a.1 b.1) (m₁.alloc n f₁) (m₂.alloc n f₂) := by
  unfold MemoryState.alloc
  dsimp only
  by_cases hc : m₁.nextBase + n.toNat + 1 > 2 ^ 64 ∨ m₁.nextBase + n.toNat + 1 > m₁.heapLimit
  · rw [ite_eq_left hc, ite_eq_left (by rw [h.nextBase, h.heapLimit]; exact hc)]; exact .fail
  · rw [ite_eq_right hc, ite_eq_right (by rw [h.nextBase, h.heapLimit]; exact hc)]
    refine .ok ⟨by rw [h.nextBase], h.push (o₁ := ⟨m₁.nextBase.toUInt64, n.toNat, true, f₁⟩)
      (o₂ := ⟨m₂.nextBase.toUInt64, n.toNat, true, f₂⟩) (by simp [reO, h.nextBase]) fun _ => ?_⟩
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hj⟩
    · exact ⟨rfl, fun k hk => by cases hk⟩
    · refine ⟨by simp [h.depth], fun k hk => ?_⟩
      cases hk
      exact ⟨Nat.le_refl _, hj⟩

/-! ## The runtime -/

/-- If `g₂` returns, `g₁` returns in a related memory. -/
def RespF (g₁ g₂ : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)) : Prop :=
  ∀ φ, SMono φ → ∀ a m₁ m₂, MR φ m₁ m₂ →
    Con (fun r₁ r₂ => r₁.2 = r₂.2 ∧ Res φ m₁.depth m₁ r₁.1 r₂.1) (g₁ a m₁) (g₂ a m₂)

/-- The oracles, at every symbol. -/
def RespC (c₁ c₂ : CallOracle) : Prop := ∀ s, RespF (c₁ s) (c₂ s)

theorem pgAlloc_con : RespF pgAlloc pgAlloc := by
  intro φ _ a m₁ m₂ h
  unfold pgAlloc
  split
  · refine Con.bind (alloc_con h (j := m₁.depth) _ (.inl ⟨rfl, rfl⟩)) fun a b hab => ?_
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨h1, h2⟩ := hab
    simp only at h1; subst h1
    exact .ok ⟨rfl, h2⟩
  all_goals first | exact .fail | exact .ub

theorem pgFree_con : RespF pgFreeModel pgFreeModel := by
  intro φ hφ a m₁ m₂ h b hb
  rcases pgFreeModel_resp φ hφ a m₁ m₂ h with ⟨e, he⟩ | ⟨e, he⟩ | ⟨r₁, r₂, h1, h2, h3⟩
  · exfalso
    obtain ⟨F, hbe, h2⟩ := h.ex
    unfold pgFreeModel at hb he
    split at hb
    · rename_i p hp
      simp only [hp] at he
      split at hb
      · rename_i i hi
        rw [Array.findIdx?_eq_some_iff_getElem] at hi
        obtain ⟨hlt, h3, -⟩ := hi
        split at he
        · cases he
        · rename_i hn
          rw [Array.findIdx?_eq_none_iff] at hn
          have h4 : m₂.objects[i]? = some m₂.objects[i] := Array.getElem?_eq_getElem hlt
          generalize m₂.objects[i] = o₂ at h3 h4
          have h5 := h4
          rw [hbe.objects, rf_get] at h5
          obtain ⟨o, ho, e⟩ := Option.map_eq_some_iff.1 h5
          have h6 := hn o (Array.mem_of_getElem? ho)
          rw [← e] at h3
          simp only [reO, Bool.and_eq_true] at h3
          obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := h3
          rw [h2 i o ho b3, Option.isNone_map] at b2
          simp only [b1, b2, b3, Bool.and_self, Bool.true_and] at h6
          exact of_decide_eq_false h6 (of_decide_eq_true b4)
      · cases hb
    · cases hb
  · rw [hb] at he; cases he
  · rw [h2] at hb; cases hb; exact ⟨r₁, h1, h3⟩

theorem mNum_con {j : Nat} (h : MR φ m₁ m₂) (w : W) (n : Nat) :
    Con (fun a b => a.2 = b.2 ∧ Res φ j m₁ a.1 b.1) (mNum w n m₁) (mNum w n m₂) := by
  intro b hb
  rcases mNum_res (j := j) h w n with ⟨e, he⟩ | ⟨e, he⟩ | ⟨r₁, r₂, h1, h2, h3⟩
  · exfalso
    have h1 : Res φ j m₁ (digM w n m₁) (digM w n m₂) := putObj_res h w _ _
    have h2 := padO_res (j := j) h w
    have h3 := padO_res (j := j) h1.mr w
    unfold mNum at hb he
    split at hb
    · rename_i hf
      rw [fits_iff h2.mr, fits_iff h3.mr] at hf
      rw [ite_eq_left hf] at he; cases he
    · cases hb
  · rw [hb] at he; cases he
  · rw [h2] at hb; cases hb; exact ⟨r₁, h1, h3⟩

theorem mRes_con {j : Nat} (h : MR φ m₁ m₂) (w : W) (n : Nat) :
    Con (fun a b => a.2 = b.2 ∧ Res φ j m₁ a.1 b.1) (mRes w n m₁) (mRes w n m₂) := by
  unfold mRes
  split
  · exact .ok ⟨rfl, h.res⟩
  · exact mNum_con h w n

theorem mRun_con {R : ArgN} (hR : ArgT R) (w : W) : RespF (mRun w R) (mRun w R) := by
  intro φ _ a m₁ m₂ h
  unfold mRun
  by_cases hex : ∃ n, R a m₂ n
  · have hex₁ : ∃ n, R a m₁ n := hex.imp fun _ => hR.mr h
    rw [dif_pos hex, dif_pos hex₁,
      hR.uniq (Classical.choose_spec hex₁) (hR.mr h (Classical.choose_spec hex))]
    exact mRes_con h w _
  · rw [dif_neg hex]; exact .ub

theorem mCmp_con {R : ArgN} (hR : ArgT R) : RespF (mCmp R) (mCmp R) := by
  intro φ _ a m₁ m₂ h
  unfold mCmp
  by_cases hex : ∃ n, R a m₂ n
  · have hex₁ : ∃ n, R a m₁ n := hex.imp fun _ => hR.mr h
    rw [dif_pos hex, dif_pos hex₁,
      hR.uniq (Classical.choose_spec hex₁) (hR.mr h (Classical.choose_spec hex))]
    exact .ok ⟨rfl, h.res⟩
  · rw [dif_neg hex]; exact .ub

theorem mMod_con (w : W) : RespF (mMod w) (mMod w) := by
  intro φ _ a m₁ m₂ h
  have tr : ∀ x, IsMod a m₂ x → IsMod a m₁ x := by
    rintro x ⟨q, h1, h2, h3, h4⟩
    exact ⟨q, h1, h.mArg h2, h.mArg h3, fun hx => h.bytesVal (h4 hx)⟩
  unfold mMod
  by_cases hex : ∃ x, IsMod a m₂ x
  · have hex₁ : ∃ x, IsMod a m₁ x := hex.imp tr
    rw [dif_pos hex, dif_pos hex₁]
    have h1 := Classical.choose_spec hex₁
    have h2 := tr _ (Classical.choose_spec hex)
    revert h1 h2
    generalize Classical.choose hex₁ = x
    generalize Classical.choose hex = y
    obtain ⟨p, u, v, k⟩ := x
    obtain ⟨p', u', v', k'⟩ := y
    rintro ⟨q, rfl, a2, a3, a4⟩ ⟨q', b1, b2, b3, b4⟩
    simp only [Array.mk.injEq, List.cons.injEq, RuntimeValue.addr.injEq, LLVM.Ptr.val.injEq, and_true] at b1
    obtain ⟨rfl, rfl⟩ := b1
    obtain rfl := a2.unique b2
    obtain rfl := a3.unique b3
    dsimp only
    split
    · rename_i hm
      have := bytesVal_unique (a4 hm.1) (b4 hm.1)
      obtain rfl : k = k' := by dsimp only at this; omega
      split
      · exact .ok ⟨rfl, h.res.putB _ _ _⟩
      · exact .fail
    · exact mRes_con h w _
  · rw [dif_neg hex]; exact .ub

theorem mFreeBig_con : RespF mFreeBig mFreeBig := by
  intro φ hφ a m₁ m₂ h
  unfold mFreeBig
  split
  · rename_i p _
    by_cases hf : FArg m₂ p.address.toNat
    · rw [ite_eq_left hf, ite_eq_left (h.fArg hf), h.rd]
      refine Con.bind (pgFree_con φ hφ _ _ _ h) fun r₁ r₂ hr => ?_
      refine (pgFree_con φ hφ _ _ _ hr.2.mr).mono fun s₁ s₂ hs => ⟨hs.1, hr.2.trans ?_⟩
      have h1 := hs.2
      rwa [hr.2.dep] at h1
    · rw [ite_eq_right hf]; exact .ub
  · exact .ub

theorem ite_con {p : Prop} [Decidable p] {f g : AllocFn} (hf : RespF f f) (hg : RespF g g) :
    RespF (if p then f else g) (if p then f else g) := by
  by_cases h : p
  · rw [ite_eq_left h]; exact hf
  · rw [ite_eq_right h]; exact hg

/-- **Every entry point of the model runtime returns with the second memory's run.** -/
theorem mRt_con (w : W) (s : ByteArray) : RespF (mRt w s) (mRt w s) := by
  unfold mRt
  refine ite_con (mRun_con (argT_is2 _ _) w) <| ite_con (mRun_con (argT_is2 _ _) w) <|
    ite_con (mRun_con (argT_is2 _ _) w) <| ite_con (mRun_con (argT_is2 _ _) w) <|
    ite_con (mMod_con w) <| ite_con (mCmp_con (argT_is2 _ _)) <| ite_con (mCmp_con (argT_is2 _ _)) <|
    ite_con (mCmp_con (argT_is2 _ _)) <| ite_con (mRun_con argT_w w) <| ite_con (mRun_con argT_ww w) <|
    ite_con (mRun_con (argT_is2 _ _) w) <| ite_con (mRun_con (argT_is2 _ _) w) <|
    ite_con (mRun_con (argT_is2 _ _) w) <| ite_con (mRun_con (argT_is2 _ _) w) <|
    ite_con (mRun_con (argT_is2 _ _) w) <| ite_con (mRun_con (argT_is2 _ _) w) <|
    ite_con (mRun_con (argT_is2 _ _) w) <| ite_con (mRun_con (argT_is1 _) w) <|
    ite_con mFreeBig_con fun _ _ _ _ _ _ => .fail

theorem wFree_con [NumB] : RespF wFree wFree := by
  intro φ hφ a m₁ m₂ h
  unfold wFree
  split
  · exact pgFree_con φ hφ a m₁ m₂ h
  · split
    · exact pgFree_con φ hφ a m₁ m₂ h
    · exact .ub

end PureVeir.Proof.Loop.Conv
