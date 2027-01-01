module

public import PureVeir.Link.Oracle

/-!
# The assumptions of the link theorem can be met

`linkCall S` calls the code `k` of the machine: from the state `S.start`, with the words of the written regions
stored back. `Starts.link`: it satisfies `Linked`, for every machine, code and contract with the states `S`. It
fails where there is no room, no complete run or no word as an argument. So `Linked` is consistent, and it
states nothing on what the code computes. This generalises `X86.linkOracle` of the number kernels.
-/

@[expose] public section

namespace PureVeir.Link

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.Mpn (Ext WordsAt storeLimbs storeLimbs_ok argPtr argWord Limbs)

variable {I : Isa} {k : I.Code} {c : Contract} {sp : MemoryState → Nat}

theorem readBack_length (am : Mem) (a n : Nat) : (readBack am a n).length = n := by simp [readBack]

theorem readBack_limbs (am : Mem) (a n : Nat) : Limbs (readBack am a n) := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact BitVec.isLt _

/-- The words can be stored if each region lies in a live object. -/
theorem storeBack_ok {am : Mem} {x : Args} : ∀ {rs : List Region} {m : MemoryState}, HeapInv m →
    (∀ r ∈ rs, LiveHolds m (Contract.place x r).1 (Contract.place x r).2) → ∃ m', storeBack am x rs m = .ok m'
  | [], m, _, _ => ⟨m, rfl⟩
  | r :: rs, m, hi, h => by
    have h0 : LiveHolds m (x r.arg).toNat (8 * (readBack am (x r.arg).toNat (r.len x)).length) := by
      rw [readBack_length]; exact h r List.mem_cons_self
    obtain ⟨m1, h1, h2, -⟩ := Mpn.storeRet_ok (argWord 0) hi (readBack_limbs _ _ _) h0
    obtain ⟨m1', h3, h4⟩ := Interp.bind_eq_ok h1
    cases h4
    obtain ⟨m', h5⟩ := storeBack_ok (am := am) (x := x) (rs := rs) (h2.heapInv hi) fun q hq =>
      (h q (List.mem_cons_of_mem _ hq)).congr h2.objects
    exact ⟨m', by rw [storeBack, h3]; exact h5⟩

/-- `r` is a result of the call. -/
def LinkStep (S : Starts I k c sp) (a : Array RuntimeValue) (m : MemoryState)
    (r : MemoryState × Array RuntimeValue) : Prop :=
  ∃ l, l.length = c.args.length ∧ a = c.vals l ∧ CallRoom I k c (sp m) m ∧ ∃ s', I.run k (S.start m l) s' ∧
    storeBack (I.mem s') (.ofList l) (c.regions.filter (·.access.writes)) m = .ok r.1 ∧
    r.2 = #[argWord (I.res s').toNat]

open Classical in
/-- The call of the code `k`. -/
noncomputable def linkCall (S : Starts I k c sp) : Ext := fun a m =>
  if h : ∃ r, LinkStep S a m r then .ok h.choose else .fail none

theorem linkCall_step {S : Starts I k c sp} {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h : linkCall S a m = .ok r) : LinkStep S a m r := by
  unfold linkCall at h
  split at h
  · rename_i hx; cases h; exact hx.choose_spec
  · cases h

theorem argWord_inj {v w : Word} (h : argWord v.toNat = argWord w.toNat) : v = w := by
  simpa [argWord] using h

theorem argPtr_inj {v w : Word} (h : argPtr v.toNat = argPtr w.toNat) : v = w := by
  have : (ptrAt v.toNat).address.toNat = (ptrAt w.toNat).address.toNat := by
    simp only [argPtr, RuntimeValue.addr.injEq, LLVM.Ptr.val.injEq] at h; rw [h]
  rw [Mpn.argPtr_addr v.isLt, Mpn.argPtr_addr w.isLt] at this
  exact BitVec.eq_of_toNat_eq this

theorem val_inj : ∀ {k : ArgKind} {v w : Word}, k.val v = k.val w → v = w
  | .ptr, _, _, h => argPtr_inj h
  | .len, _, _, h => argWord_inj h
  | .word, _, _, h => argWord_inj h

theorem zip_inj : ∀ {ks : List ArgKind} {l l' : List Word}, l.length = ks.length → l'.length = ks.length →
    List.zipWith ArgKind.val ks l = List.zipWith ArgKind.val ks l' → l = l'
  | [], [], [], _, _, _ => rfl
  | k :: ks, v :: l, w :: l', h1, h2, h => by
    simp only [List.zipWith_cons_cons, List.cons.injEq] at h
    rw [val_inj h.1, zip_inj (by simpa using h1) (by simpa using h2) h.2]

/-- The arguments of a call determine the words. -/
theorem vals_inj {l l' : List Word} (h1 : l.length = c.args.length) (h2 : l'.length = c.args.length)
    (h : c.vals l = c.vals l') : l = l' := zip_inj h1 h2 (by simpa [Contract.vals] using h)

/-- **The assumptions of the link theorem can be met**, for every code that can be started. -/
noncomputable def Starts.link (S : Starts I k c sp) : Linked I k c sp (linkCall S) where
  toStarts := S
  args a m r h := have ⟨l, h1, h2, _⟩ := linkCall_step h; ⟨l, h1, h2⟩
  call m l r hl h := by
    obtain ⟨l', h1, h2, h3⟩ := linkCall_step h
    obtain rfl := vals_inj hl h1 h2
    exact h3
  returns m l hl hi hr ho hs := by
    obtain ⟨s', hs⟩ := hs
    obtain ⟨m', hm⟩ := storeBack_ok (am := I.mem s') (x := .ofList l) (rs := c.regions.filter (·.access.writes)) hi
      fun r hr => ho _ (List.mem_map_of_mem hr)
    have h : ∃ r, LinkStep S (c.vals l) m r :=
      ⟨(m', #[argWord (I.res s').toNat]), l, hl, rfl, hr, s', hs, hm, rfl⟩
    exact ⟨h.choose, by unfold linkCall; rw [dite_eq_left h]⟩
  noUB a m e h := by
    unfold linkCall at h
    split at h <;> cases h

end PureVeir.Link
