module

public import PureVeir.Proof.RcReuse.Reset
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The emitted reuse over the heap with tokens

* `ReuseSpecC`, `reuseSpecC`: `_rcb_reuse.t.n` on the box `0` or on a token with room for `n` fields: the
  new object is written into the cell of the token, or into a new cell;
* `reuseLitD_callSpecCB`: the reuse of the mode `rrd` takes the matched object itself; it is a callee of
  `CallSpecCB` with all parameters owned, so it needs no rule of its own.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle} [LiveB] {K : List CEnt}

/-- The two stores of a new object into live memory succeed, or the run fails outside the model. -/
theorem stores_ok {m : MemoryState} {a t : Nat} (ys : List Pointer) (h0 : a ≠ 0)
    (hlt : a + 8 + 8 * ys.length < 2 ^ 64) (hlive : LiveHolds m a (8 + 8 * ys.length)) :
    OkOrFail (m.llvmStore (ptrAt a)
        (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t ys.length (ctorBytes ys.length 0 0))))) >>= fun m₁ =>
      storeWords m₁ (a + 8) ys) fun m₃ => ∃ m₁, m.llvmStore (ptrAt a)
        (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t ys.length (ctorBytes ys.length 0 0))))) = .ok m₁ ∧
      storeWords m₁ (a + 8) ys = .ok m₃ := by
  obtain ⟨o, ho, hl, hb1, hb2, hb3⟩ := hlive
  obtain ⟨m₁, h1⟩ := llvmStore_int_ok (m := m) (a := a) (w := 64) (.inr (.inr (.inr rfl)))
    ⟨o, ho, hl, hb1, by omega, hb3⟩ h0 (BitVec.ofNat 64 (RC.initWord t ys.length (ctorBytes ys.length 0 0)))
  obtain ⟨ho1, -, -, -⟩ := MemoryState.llvmStore_objects h1
  obtain ⟨m₃, h3⟩ := storeWords_ok ys m₁ (a + 8)
    ⟨o, by rw [ho1]; exact ho, hl, by omega, by omega, hb3⟩ (by omega)
  rw [h1, Interp.bind_ok, h3]
  exact OkOrFail.ok ⟨m₁, rfl, h3⟩

variable {R : RtCtx} [NoKinds R] {U G : List CEnt} {m m₀ : MemoryState} {Tk D : List Nat} {ci : CtorInfo}
  {vs : List IVal} {ys : List Pointer}

/-- **The allocation and the stores of a new object.** -/
theorem fresh_run {β : Type} (F : Pointer → MemoryState → β) (hv: CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (h : CHeap K U m G (ys.map (·.address.toNat) ++ Tk)) (hcl : CClosed G (ys.map (·.address.toNat) ++ Tk))
    (hci : ci.cidx < 245) (hn : ys.length = ci.size) (hn256 : ci.size < 256) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) (hvl : vs.length = ys.length)
    (hrel : ∀ k (h1 : k < vs.length) (h2 : k < ys.length), RObj R m₀ vs[k] ys[k].address.toNat)
    (hpos : 0 < ci.size) :
    OkOrFail (do
        let (m₁, P) ← m.alloc (UInt64.ofNat (ctorBytes ys.length 0 0)) none
        let m₂ ← m₁.llvmStore (ptrAt P.address.toNat)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx ys.length (ctorBytes ys.length 0 0)))))
        let m₃ ← storeWords m₂ (P.address.toNat + 8) ys
        return F P m₃)
      fun r => ∃ P m₃, r = F P m₃ ∧
        NewRes R K G (ys.map (·.address.toNat)) Tk m₀ (.ctor ci vs []) P.address.toNat m₃ := by
  have hcb : ctorBytes ys.length 0 0 = 8 + 8 * ys.length := by simp [ctorBytes]
  cases ha : m.alloc (UInt64.ofNat (ctorBytes ys.length 0 0)) none with
  | ok r =>
    obtain ⟨m₁, P⟩ := r
    have hPP : (⟨UInt64.ofNat P.address.toNat⟩ : Pointer) = P := by cases P; simp
    obtain ⟨hm1, hPlt, -, h16, h64k⟩ := alloc_ok ha
    have hbn : (UInt64.ofNat (ctorBytes ys.length 0 0)).toNat = ctorBytes ys.length 0 0 :=
      UInt64.toNat_ofNat_of_lt' (by rw [hcb]; have : UInt64.size = 2 ^ 64 := rfl; omega)
    rw [hbn] at hPlt hm1
    have hst := stores_ok (t := ci.cidx) (m := m₁) (a := P.address.toNat) ys (by omega) (by omega)
      (by rw [hm1]; exact ⟨_, Array.mem_push_self, rfl, Nat.le_refl _, by dsimp only; omega, hPlt⟩)
    simp only [Interp.bind_ok]
    rcases hst with ⟨op, hop⟩ | ⟨m₃, hok, m₂, h1, h2⟩
    · left
      cases h1 : m₁.llvmStore (ptrAt P.address.toNat)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx ys.length (ctorBytes ys.length 0 0))))) with
      | ok m₂ =>
        rw [h1, Interp.bind_ok] at hop
        exact ⟨op, by simp only [Interp.bind_ok, hop, Interp.bind_fail]⟩
      | ub o => rw [h1] at hop; cases hop
      | fail o => exact ⟨o, rfl⟩
    · rw [h1]
      simp only [Interp.bind_ok, h2]
      exact OkOrFail.ok ⟨P, m₃, rfl, fresh_step hv hinv h hcl hci hn hn256 hus hss hvl hrel ha h1 h2 hpos⟩
  | ub o =>
    exfalso
    unfold MemoryState.alloc at ha
    dsimp only at ha
    split at ha <;> cases ha
  | fail o => exact .inl ⟨o, rfl⟩

/-- **The specification of a reuse** `f` for the tag `t` and `n` fields: `K₁` are the tokens with the one in
    the argument `w`. -/
structure ReuseSpecC (R : RtCtx) (call : CallOracle) (f : Name) (t n : Nat) : Prop where
  spec : ∀ (K K₁ U G : List CEnt) (w : Nat) (as Tk : List Nat) (ci : CtorInfo) (vs : List IVal)
      (m m₀ : MemoryState) (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → TokRes K n w K₁ → as.length = n → vs.length = n →
    (∀ a ∈ as, a < 2 ^ 64) → (∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j]) →
    RCVals vs → ci.cidx = t → ci.size = n → ci.usize = 0 → ci.ssize = 0 →
    CHeap K₁ U m G (as ++ Tk) → CClosed G (as ++ Tk) →
    OkOrFail (call (sym (mangle (nameStr f)))
        ((w :: as).map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ p, r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ NewRes R K G as Tk m₀ (.ctor ci vs []) p r.1

/-- The addresses as pointers. -/
theorem ptrs_of (as : List Nat) (has : ∀ a ∈ as, a < 2 ^ 64) :
    (as.map fun b => (⟨UInt64.ofNat b⟩ : Pointer)).map (·.address.toNat) = as := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map]
  exact UInt64.toNat_ofNat_of_lt (has _ (List.getElem_mem _))

/-- **A constructor value without fields is not related to an even address**: a reuse for
    `0` fields returns the address of a heap object, which is even, so `ReuseSpecC` for `n = 0` does not
    hold of a reuse that returns. The check `skOK` excludes `n = 0`. -/
theorem reuse_empty_unrelated {m : MemoryState} {ci : CtorInfo} {p : Nat} (hsz : ci.size = 0)
    (hus : ci.usize = 0) (hss : ci.ssize = 0) (hp : p % 2 = 0) : ¬ RObj R m (.ctor ci [] []) p := by
  rw [RObj_ctorN]
  rintro (⟨-, -, -, -, -, -, h⟩ | ⟨-, -, -, -, -, h⟩)
  · unfold boxWord at h; omega
  · simp [ctorHasFields, hsz, hus, hss] at h

/-- **The emitted reuse meets its specification**, for every tag below 245 and number of fields from 1 to 255.
    `0 < n` is needed since a heap object has fields in `RObj`: the reuse returns a heap
    object, and a constructor value without fields is a box only. -/
theorem reuseSpecC (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (fr : Nat) {f : Name} {t n : Nat}
    (ht : t < 245) (hn256 : n < 256) (hn0 : 0 < n)
    {call' : CallOracle}
    (hf : ∀ args m, call' (sym (mangle (nameStr f))) args m = runFuncCFG T call (fr + 2) (reuseLit t n) args m) :
    ReuseSpecC R call' f t n := by
  refine ⟨fun K K₁ U G w as Tk ci vs m m₀ D hv hinv hw hal hvl has hrel hrc hci hcn hus hss h hcl => ?_⟩
  subst hci
  let ys : List Pointer := as.map fun b => ⟨UInt64.ofNat b⟩
  have hys : ys.map (·.address.toNat) = as := ptrs_of as has
  have hyn : ys.length = n := by simp [ys, hal]
  have hargs : ((w :: as).map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray =
      (RuntimeValue.addr (.val ⟨UInt64.ofNat w⟩) :: ys.map fun q => .addr (.val q)).toArray := by
    simp [ys, List.map_map, Function.comp_def]
  have hrel' : ∀ k (h1 : k < vs.length) (h2 : k < ys.length), RObj R m₀ vs[k] ys[k].address.toNat := by
    intro k h1 h2
    have e : ys[k].address.toNat = as[k]'(by omega) := by
      have := List.getElem_map (fun p : Pointer => p.address.toNat) (l := ys) (i := k) (h := by simpa using h2)
      rw [← this]; simp only [hys]
    rw [e]; exact hrel k h1 (by omega)
  have hvd := hv.depth (m.depth + 1)
  rw [hf, hargs]
  rw [← hys] at h hcl ⊢
  rcases hw with ⟨rfl, rfl⟩ | ⟨g, rfl, rfl, hsz⟩
  · rw [reuseLit_freshRun hcall ci.cidx n ys hyn hn256 (by decide) (by decide) m fr, ← hyn]
    refine (fresh_run (fun P m₃ => (m₃.popFrame m.depth, #[RuntimeValue.addr (.val P)])) hvd hinv
      (h.frame (DFrame.depth [] m (m.depth + 1)) (by simp) (by simp)) hcl ht
      (hyn.trans hcn.symm) (by omega) hus hss (hvl.trans hyn.symm) hrel' (by omega)).mono ?_
    rintro r ⟨P, m₃, rfl, hr⟩
    have hPP : (⟨UInt64.ofNat P.address.toNat⟩ : Pointer) = P := by cases P; simp
    exact ⟨P.address.toNat, by simp only [hPP], hr.popFrame _⟩
  · obtain ⟨h', hgK⟩ := h.fromTok
    have hg := h.toks g List.mem_cons_self
    obtain ⟨o, hoi, hl, -, hob, hos, holt⟩ := hg.obj.obj
    rw [← hyn] at hsz ⊢
    rw [reuseLit_inplace ci.cidx ys.length ys rfl (by omega) hg.obj.even m fr]
    have hst := stores_ok (t := ci.cidx) (m := ({ m with depth := m.depth + 1 } : MemoryState)) (a := g.a) ys
      hg.obj.ne0 (by omega) ⟨o, Array.mem_of_getElem? hoi, hl, by omega, by omega, by omega⟩
    rcases hst with ⟨op, hop⟩ | ⟨m₃, hok, m₂, h1, h2⟩
    · rw [hop]; exact .inl ⟨op, rfl⟩
    · rw [hok]
      exact OkOrFail.ok ⟨g.a, rfl, (fill_step hvd hinv
        (h'.frame (DFrame.depth [] m (m.depth + 1)) (by simp) (by simp)) hcl hg.mem hg.notG hgK
        ((DFrame.depth [] m (m.depth + 1)).cObj hg.obj (by simp) (by simp)) hsz ht (hyn.trans hcn.symm)
        (by omega) hus hss (hvl.trans hyn.symm) hrc hrel' h1 h2 (by omega)).popFrame _⟩

end PureVeir.Proof.RcMain.Live.Reu
