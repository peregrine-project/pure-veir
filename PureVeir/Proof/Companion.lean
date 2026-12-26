module

public import PureVeir.Proof.Knot
import all Veir.Interpreter.Memory
import all Veir.ForLean
import all Veir.Data.LLVM.Byte.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Data.Pointer.Basic
import all Init.Data.Repr

/-!
# The companion `f._clo`

`compileClo` emits, for a callee `f` with an object signature, one block: the loads of the
arguments from the argument array (`x0 + 8k`), a call of `f`, and the return of its result.
`clo_run` relates a run of that function by `runFuncCFG` to `callDecl` of `f`, under the
specification `CallSpec` of `f`: the run-time model `CloSpecT`, which the run-time model development and the control-flow simulation development left as a hypothesis, for
the emitted companion.

The argument array of a saturated application is allocated in the frame of `pg_apply_1`
(`applyOneBody`), so the loads read a live object of any frame (`LiveHolds`), not a heap object:
`llvmLoad_ptr_of_live` is the run-time model `llvmLoad_ptr_of_wordAt` for such bytes.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## Loads from a live object -/

/-- The bytes from `a` are `bs`, with no poison bit, inside a live object. -/
def LiveBytesAt (m : MemoryState) (a : Nat) (bs : List UInt8) : Prop :=
  LiveHolds m a bs.length ∧ ∀ i (h : i < bs.length), m.byte (UInt64.ofNat (a + i)) = ⟨bs[i], 0⟩

theorem load_of_liveBytesAt {m : MemoryState} {a : Nat} {bs : List UInt8} (hb : LiveBytesAt m a bs)
    (hn : bs.length < 2 ^ 64) :
    m.load (ptrAt a) (UInt64.ofNat bs.length) = .ok ⟨bs.toArray⟩ ∧
      m.loadPoison (ptrAt a) (UInt64.ofNat bs.length) =
        .ok ⟨(List.replicate bs.length (0 : UInt8)).toArray⟩ := by
  have hc : m.checkAccess (ptrAt a) (UInt64.ofNat bs.length) = .ok () := hb.1.checkAccess hn
  have hlt := hb.1.lt
  have hlen : (UInt64.ofNat bs.length).toNat = bs.length := UInt64.toNat_ofNat_of_lt' hn
  have hbyte : ∀ (i : Nat) (hi : i < bs.length),
      m.byte ((ptrAt a).address + i.toUInt64) = ⟨bs[i], 0⟩ := fun i hi => by
    rw [ptrAt_add (by omega)]; exact hb.2 i hi
  constructor
  · simp only [MemoryState.load, hc, Interp.bind_ok, Interp.pure_eq, Interp.ok.injEq,
      ByteArray.mk.injEq]
    apply Array.ext
    · simp [hlen]
    · intro i h1 h2
      simp only [Array.getElem_ofFn, List.getElem_toArray]
      rw [hbyte i (by simpa using h2)]
  · simp only [MemoryState.loadPoison, hc, Interp.bind_ok, Interp.pure_eq, Interp.ok.injEq,
      ByteArray.mk.injEq]
    apply Array.ext
    · simp [hlen]
    · intro i h1 h2
      simp only [Array.getElem_ofFn, List.getElem_toArray]
      rw [hbyte i (by simp [hlen] at h1; exact h1)]
      simp

/-- A pointer load from the 8 bytes of `q` in a live object. -/
theorem llvmLoad_ptr_of_live {m : MemoryState} {a q : Nat} (_hq : q < 2 ^ 64)
    (hb : LiveBytesAt m a (leBytes 8 q)) (ha : a ≠ 0)
    {ty : TypeAttr} {pa : LLVM.PointerType} (hty : ty.val = .llvmPointerType pa) :
    m.llvmLoad (ptrAt a) ty = .ok (.addr (.val ⟨UInt64.ofNat q⟩)) := by
  have hlt := hb.1.lt
  have hnull : ptrAt a ≠ .null := by
    intro h
    have := congrArg (fun p : Pointer => p.address.toNat) h
    simp only [Pointer.null] at this
    rw [ptrAt_address (by simp at hlt; omega)] at this
    exact ha (by simpa using this)
  obtain ⟨hl, hp⟩ := load_of_liveBytesAt hb (by simp)
  simp only [leBytes_length] at hl hp
  unfold MemoryState.llvmLoad
  simp only [hnull, ite_false]
  rw [hty]
  simp only [MemoryState.loadByte, Nat.reduceMod, ne_eq, not_true_eq_false, ite_false]
  rw [show ((64 / 8 : Nat).toUInt64) = UInt64.ofNat 8 from rfl, hl, hp, leBytes_eight_eq,
    replicate_eight_eq]
  simp only [Interp.bind_ok, Interp.pure_eq, UInt64.toBitVecLE_toByteArrayLE]
  simp [MemoryState.ptrOfByte, MemoryState.decode, Data.LLVM.Byte.toUInt64]
  congr
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_and, UInt64.toNat_ofNat']
  rw [show UInt64.toNat (OfNat.ofNat 18446744073709551615) = 2 ^ 64 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

/-! ## Loops of the generator -/

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

theorem Triple.forIn'_rangeS {σ : Type} (I : Nat → σ → Nat → Regs → MemoryState → Prop) :
    ∀ (len s : Nat) (st : σ) (g : (k : Nat) → k ∈ List.range' s len → σ → GenM (ForInStep σ)),
    (∀ k hk st, Triple ctx T call (g k hk st) (I k st)
      (fun r n regs m => ∃ st', r = .yield st' ∧ I (k + 1) st' n regs m)) →
    Triple ctx T call (forIn' (List.range' s len) st g) (I s st) (fun r => I (s + len) r)
  | 0, s, st, g, _ => by
    simp only [List.range'_zero, List.forIn'_nil, Nat.add_zero]
    exact Triple.pure st _
  | len + 1, s, st, g, hg => by
    simp only [List.range'_succ, List.forIn'_cons]
    refine Triple.bind (hg s (by simp) st) fun r => ?_
    cases r with
    | done b =>
      exact Triple.conseq (Triple.pure b (fun r => I (s + (len + 1)) r))
        (fun n regs m ⟨st', h, _⟩ => by cases h) (fun _ _ _ _ h => h)
    | yield b =>
      have ih := Triple.forIn'_rangeS I len (s + 1) b
        (fun a m c => g a (by simp only [List.mem_range'_1] at m ⊢; omega) c)
        (fun k hk => hg k (by simp only [List.mem_range'_1] at hk ⊢; omega))
      refine Triple.conseq ih (fun n regs m ⟨st', h, hi⟩ => by cases h; exact hi) ?_
      intro a n regs m h
      rwa [show s + (len + 1) = s + 1 + len by omega]

theorem Triple.forRangeS {σ : Type} (I : Nat → σ → Nat → Regs → MemoryState → Prop) (n : Nat)
    (st : σ) (g : (k : Nat) → k ∈ [0:n] → σ → GenM (ForInStep σ))
    (hg : ∀ k (hk : k ∈ [0:n]) st, Triple ctx T call (g k hk st) (I k st)
      (fun r n regs m => ∃ st', r = .yield st' ∧ I (k + 1) st' n regs m)) :
    Triple ctx T call (forIn' [0:n] st g) (I 0 st) (fun r => I n r) := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  have := Triple.forIn'_rangeS (ctx := ctx) (T := T) (call := call) I [0:n].size [0:n].start st
    (fun a h b => g a (Std.Legacy.Range.mem_of_mem_range' h) b)
    (fun k hk => hg k (Std.Legacy.Range.mem_of_mem_range' hk))
  simpa [Std.Legacy.Range.size] using this

/-! ## The run of the companion -/

theorem Triple.det {α : Type} {g : GenM α} {a : α}
    (hg : ∀ fs ms, g ctx fs ms = .ok ((a, fs), ms)) (Q : α → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call g (Q a) Q := by
  intro fs ms a' fs' ms' h
  rw [hg] at h; cases h
  refine ⟨rfl, rfl, rfl, Nat.le_refl _, [], by simp, fun regs m hp => ?_⟩
  exact OkOrFail.ok hp

theorem ptrAt_toNat (p : Pointer) : ptrAt p.address.toNat = p := by
  simp [ptrAt]

/-- The invariant of the loads of the companion: after `k` loads, `st` holds the names of the
    loaded registers, each a pointer realising the argument. -/
def CloInvL (R : RtCtx) (m₀ m1 : MemoryState) (arr : Pointer) (vs : List IVal) (a : String)
    (k : Nat) (st : Array MArg) (n : Nat) (regs : Regs) (mm : MemoryState) : Prop :=
  mm = m1 ∧ 1 ≤ n ∧ OldName 1 a ∧ regs a = some (.addr (.val arr)) ∧ st.size = k ∧
    ∀ i (hi : i < k), ∃ (s : String) (q : Nat), st[i]? = some (s, .ptr) ∧ OldName n s ∧
      regs s = some (.addr (.val ⟨UInt64.ofNat q⟩)) ∧ q < 2 ^ 64 ∧
      ∃ hv : i < vs.length, RObj R m₀ vs[i] q

theorem oldName_x0 : OldName 1 ("x" ++ toString 0) := oldName_new digitFree_x

/-- The load of the argument `k` of the companion. -/
theorem cloLoad_spec {R : RtCtx} {m₀ m1 : MemoryState} {arr : Pointer} {vs : List IVal}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hinv : HeapInv m₀) (hm1 : m1.objects = m₀.objects ∧ m1.bytes = m₀.bytes)
    (hargs : ArgsAt R m₀ arr.address.toNat vs) (a : String) (k : Nat) (hk : k < vs.length)
    (st : Array MArg) :
    Triple ctx T call (loadAt .ptr a (8 * k) >>= fun l => coerce l .obj .obj >>= fun c =>
        (pure (ForInStep.yield (st.push (c, MTy.ptr))) : GenM (ForInStep (Array MArg))))
      (CloInvL R m₀ m1 arr vs a k st)
      (fun r n regs mm => ∃ st', r = .yield st' ∧ CloInvL R m₀ m1 arr vs a (k + 1) st' n regs mm) := by
  obtain ⟨hlive, hw⟩ := hargs
  obtain ⟨q, hq, hbytes, hrobj⟩ := hw k hk
  have hl8 : LiveHolds m1 (arr.address.toNat + 8 * k) 8 :=
    (hlive.sub (by omega) (by omega)).congr hm1.1
  have hlb : LiveBytesAt m1 (arr.address.toNat + 8 * k) (leBytes 8 q) := by
    refine ⟨by simpa using hl8, fun i hi => ?_⟩
    simp only [leBytes_length] at hi
    rw [leBytes_getElem]
    have : m1.byte = m₀.byte := by funext a; simp [MemoryState.byte, hm1.2]
    rw [this]; exact hbytes i hi
  have hne : arr.address.toNat + 8 * k ≠ 0 := by
    obtain ⟨o, ho, -, h1, h2, h3⟩ := hl8
    rw [hm1.1] at ho
    have := (hinv.2 o ho).2 (by omega)
    omega
  have hload : m1.llvmLoad (ptrAt (arr.address.toNat + 8 * k)) (T .ptr) =
      .ok (.addr (.val ⟨UInt64.ofNat q⟩)) := llvmLoad_ptr_of_live hq hlb hne hT
  have hcoe : ∀ l : String, coerce l .obj .obj = (pure l : GenM String) := fun _ => rfl
  simp only [hcoe, pure_bind]
  by_cases hk0 : k = 0
  · subst hk0
    unfold loadAt at_
    simp only [Nat.mul_zero, beq_self_eq_true, ite_true, pure_bind, bind_assoc]
    refine Triple.conseq (Triple.bind (Triple.fresh _) fun r => Triple.bind (Triple.emit _ _) fun _ =>
      Triple.pure _ _) ?_ (fun _ _ _ _ h => h)
    rintro n regs mm ⟨rfl, hn, ha1, hx0, hsz, hold⟩
    simp only [execOp, hx0]
    have hload0 : mm.llvmLoad arr (T .ptr) = .ok (.addr (.val ⟨UInt64.ofNat q⟩)) := by
      rw [show arr = ptrAt (arr.address.toNat + 8 * 0) by simp [ptrAt_toNat]]; exact hload
    rw [hload0]
    simp only [Interp.bind_ok, Interp.pure_eq]
    refine OkOrFail.ok ⟨_, rfl, rfl, by omega, ha1, ?_, by simp [hsz], ?_⟩
    · dsimp only
      rw [Regs.set_other _ _ ((ha1.mono hn).ne digitFree_v (Nat.le_refl _))]
      exact hx0
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      refine ⟨"v" ++ toString n, q, ?_, oldName_new digitFree_v, by simp, hq, hk, hrobj⟩
      obtain rfl : st = #[] := Array.eq_empty_of_size_eq_zero hsz
      simp
  · have hoff : 8 * k ≠ 0 := by omega
    refine Triple.conseq (Triple.bind (loadAt_spec hoff (fun l n r m => ∃ st',
        ForInStep.yield (st.push (l, MTy.ptr)) = .yield st' ∧
          CloInvL R m₀ m1 arr vs a (k + 1) st' n r m)) fun l =>
        Triple.pure (ForInStep.yield (st.push (l, MTy.ptr))) (fun r n regs m => ∃ st',
          r = .yield st' ∧ CloInvL R m₀ m1 arr vs a (k + 1) st' n regs m)) ?_ (fun _ _ _ _ h => h)
    rintro n regs mm ⟨rfl, hn, ha1, hx0, hsz, hold⟩
    have hlt := hl8.lt
    have hg : gepPtr arr (↑(8 * k)) = ptrAt (arr.address.toNat + 8 * k) := gepPtr_eq (by omega)
    refine ⟨arr, hx0, ?_⟩
    rw [hg, hload]
    refine OkOrFail.ok ⟨_, rfl, rfl, by omega, ha1, ?_, by simp [hsz], ?_⟩
    · rw [Regs.set_other _ _ ((ha1.mono (by omega)).ne digitFree_v (by omega)),
        Regs.set_other _ _ ((ha1.mono hn).ne digitFree_a (Nat.le_refl _))]
      exact hx0
    · intro i hi
      by_cases hik : i < k
      · obtain ⟨s', q', hs, hold', hreg, hq', hv, hr⟩ := hold i hik
        refine ⟨s', q', ?_, hold'.mono (by omega), ?_, hq', hv, hr⟩
        · rw [Array.getElem?_push, if_neg (by omega)]; exact hs
        · rw [Regs.set_other _ _ (hold'.ne digitFree_v (by omega)),
            Regs.set_other _ _ (hold'.ne digitFree_a (Nat.le_refl _))]
          exact hreg
      · have hik' : i = k := by omega
        subst hik'
        refine ⟨nm "v" (n + 1), q, ?_, oldName_new digitFree_v, by simp, hq, hk, hrobj⟩
        rw [Array.getElem?_push, if_pos (by omega)]

theorem CTriple.bind_det {α : Type} {g : GenM α} {k : α → GenM Unit} {a : α}
    {P : List MBlock → Nat → Regs → MemoryState → Prop} {Q : RuntimeValue → MemoryState → Prop}
    (hg : ∀ fs ms, g ctx fs ms = .ok ((a, fs), ms)) (h : CTriple ctx T call (k a) P Q) :
    CTriple ctx T call (g >>= k) P Q := by
  intro fs ms fs' ms' hr
  rw [run_bind_ok (hg fs ms)] at hr
  exact h fs ms fs' ms' hr

theorem mapM_regs_some {regs : Regs} :
    ∀ (names : List MArg), (∀ j (hj : j < names.length), ∃ v, regs names[j].1 = some v) →
      ∃ vals : List RuntimeValue, names.mapM (fun a => regs a.1) = some vals ∧
        vals.length = names.length ∧
        ∀ j (h1 : j < names.length) (h2 : j < vals.length), regs names[j].1 = some vals[j]
  | [], _ => ⟨[], rfl, rfl, fun j h => absurd h (Nat.not_lt_zero _)⟩
  | a :: names, h => by
    obtain ⟨v, hv⟩ := h 0 (by simp)
    obtain ⟨vals, hm, hl, hj⟩ := mapM_regs_some names (fun j hj => h (j + 1) (by simpa using hj))
    refine ⟨v :: vals, ?_, by simp [hl], fun j h1 h2 => ?_⟩
    · simp only [List.getElem_cons_zero] at hv
      rw [List.mapM_cons, hv, hm]; rfl
    · cases j with
      | zero => simpa using hv
      | succ j => simpa using hj j (by simpa using h1) (by simpa using h2)

/-- **The companion** `f._clo` of a callee with an object signature, run by `runFuncCFG`: on an
    argument array realising `vs` (live words from the address of `arr`), when `callDecl` of `f`
    returns `w` and the oracle satisfies `CallSpec` of `f`, the run fails or returns one pointer
    realising `w`, in an extension of the memory with the heap invariant. -/
theorem clo_run {R : RtCtx} {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa) {f : Name} {d : Decl .impure}
    (hsig : ObjSig Pg f d) {ms ms' : ModState} {fn : MFunc}
    (hc : Compiler.compileClo Pg ms f = .ok (fn, ms'))
    {m₀ : MemoryState} {arr : Pointer} {vs : List IVal} {w : IVal} {n : Nat}
    (hinv : HeapInv m₀) (hlen : vs.length = d.params.size)
    (hargs : ArgsAt R m₀ arr.address.toNat vs) (hcs : CallSpec R Pg call f n)
    (hcd : callDecl Pg n f vs = .ok w) (fuel : Nat) :
    OkOrFail (runFuncCFG T call fuel fn #[.addr (.val arr)] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ p, r.2 = #[.addr (.val p)] ∧
        RObj R r.1 w p.address.toNat := by
  unfold Compiler.compileClo at hc
  simp only [runFn, bind, Except.bind, pure, Except.pure] at hc
  split at hc
  · cases hc
  rename_i res hres
  simp only [Except.ok.injEq, Prod.mk.injEq] at hc
  obtain ⟨rfl, -⟩ := hc
  split at hres
  · cases hres
  rename_i v0 hv0
  simp only [Except.ok.injEq] at hres
  subst hres
  obtain ⟨⟨u, fs'⟩, ms''⟩ := v0
  let ps := d.params.toList.map fun _ => RTy.obj
  have hpsl : ps.length = vs.length := by simp [ps, hlen]
  let ctx : FnCtx := dummyCtx Pg f
  let m1 : MemoryState := { m₀ with depth := m₀.depth + 1 }
  have hext1 : Extends m₀ m1 := extends_depth m₀ _
  have hinv1 : HeapInv m1 := heapInv_depth hinv _
  let regs0 : Regs := Regs.set (fun _ => none) "x0" (.addr (.val arr))
  have hx : ("x0" : String) = "x" ++ toString 0 := by
    apply String.toList_inj.mp; simp [Nat.repr, Nat.toDigits, Nat.toDigitsCore]
  let Q : RuntimeValue → MemoryState → Prop := fun rv m => Extends m1 m ∧ HeapInv m ∧ Rv R m .obj w rv
  have hcoe : ∀ l : String, coerce l .obj .obj = (pure l : GenM String) := fun _ => rfl
  have hCT : CTriple ctx T call (sigOf f >>= fun x => PureVeir.Compiler.fresh "x" >>= fun a =>
      forIn' [:x.1.length] (#[] : Array MArg) (fun k h st =>
        loadAt .ptr a (8 * k) >>= fun l => coerce l .obj x.1[k] >>= fun c =>
          (pure (ForInStep.yield (st.push (c, x.1[k].mty))) : GenM (ForInStep (Array MArg)))) >>=
      fun st => PureVeir.Compiler.fresh >>= fun r =>
        emit (.call r x.2.mty (mangle (nameStr f)) st.toList) >>= fun _ =>
        coerce r x.2 .obj >>= fun dd => terminate (.ret (dd, .ptr)))
      (fun _ n r m' => n = 0 ∧ r = regs0 ∧ m' = m1) Q := by
    refine CTriple.bind_det (a := (ps, RTy.obj)) (fun fs ms => sigOf_run rfl hsig fs ms) ?_
    dsimp only
    refine CTriple.bind (Q' := fun _ a n r m' => n = 1 ∧ OldName 1 a ∧ r = regs0 ∧
        r a = some (.addr (.val arr)) ∧ m' = m1)
      (fun bs => Triple.conseq (Triple.fresh _) ?_ (fun _ _ _ _ h => h)) fun a => ?_
    · rintro n r m' ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, oldName_x0, rfl, by rw [← hx]; simp [regs0], rfl⟩
    refine CTriple.bind (Q' := fun _ st n r m' => CloInvL R m₀ m1 arr vs a ps.length st n r m')
      (fun bs => Triple.conseq (Triple.forRangeS (fun k st n r m' => CloInvL R m₀ m1 arr vs a k st n r m')
        ps.length #[] _ fun k hk st => ?_) ?_ (fun _ _ _ _ h => h)) fun st => ?_
    · have hk' : k < vs.length := by rw [← hpsl]; exact hk.upper
      have hpk : ps[k] = RTy.obj := by simp [ps]
      simp only [hpk]
      exact cloLoad_spec (m1 := m1) hT hinv ⟨rfl, rfl⟩ hargs a k hk' st
    · rintro n r m' ⟨rfl, ha1, rfl, hra, rfl⟩
      exact ⟨rfl, Nat.le_refl _, ha1, hra, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    simp only [hcoe, pure_bind]
    refine CTriple.bind (Q' := fun _ x n r m' => OkOrFail
        (execOp T call (.call x RTy.obj.mty (mangle (nameStr f)) st.toList) (r, m'))
        fun s => ∃ rv, s.1 x = some rv ∧ Q rv s.2)
      (fun bs => Triple.conseq (Triple.fresh _) ?_ (fun _ _ _ _ h => h)) fun x => ?_
    · rintro n r m' ⟨rfl, hn, ha1, hra, hsz, hold⟩
      have hloaded : ∀ j (hj : j < st.toList.length), ∃ v, r st.toList[j].1 = some v := by
        intro j hj
        have hj' : j < ps.length := by simpa [hsz] using hj
        obtain ⟨s', q, hs, -, hreg, -⟩ := hold j hj'
        have : st.toList[j] = (s', MTy.ptr) := by
          rw [Array.getElem_toList]; exact Option.some.inj ((Array.getElem?_eq_getElem _).symm.trans hs)
        rw [this]; exact ⟨_, hreg⟩
      obtain ⟨vals, hmap, hvl, hvals⟩ := mapM_regs_some st.toList hloaded
      have hrel : RvList R m1 vs vals := by
        refine ⟨by rw [hvl]; simp [hsz, hpsl], fun j h1 h2 => ?_⟩
        have hj' : j < ps.length := by omega
        obtain ⟨s', q, hs, -, hreg, hq, hv, hr⟩ := hold j hj'
        have hst : st.toList[j]'(by simp [hsz]; omega) = (s', MTy.ptr) := by
          rw [Array.getElem_toList]; exact Option.some.inj ((Array.getElem?_eq_getElem _).symm.trans hs)
        have := hvals j (by simp [hsz]; omega) h2
        rw [hst, hreg] at this
        rw [← Option.some.inj this]
        show RObj R m1 vs[j] (UInt64.ofNat q).toNat
        rw [UInt64.toNat_ofNat_of_lt' hq]
        exact RObj_mono_ext hext1 _ _ hr
      simp only [execOp, hmap]
      refine (hcs m1 vs vals w hinv1 hrel hcd).bind fun res ⟨hext, hinv', rv, hrs, hrv⟩ => ?_
      obtain ⟨m'', rs⟩ := res
      simp only at hrs; subst hrs
      simp only [Interp.pure_eq]
      exact OkOrFail.ok ⟨rv, by simp, hext, hinv', hrv⟩
    · exact CTriple.bind (Q' := fun _ _ n r m' => ∃ rv, r x = some rv ∧ Q rv m')
        (fun bs => Triple.emit _ (fun _ n r m' => ∃ rv, r x = some rv ∧ Q rv m')) fun _ => CTriple.ret x .ptr Q
  obtain ⟨-, new, term, more, hb, hl, hs⟩ := hCT _ _ _ _ hv0
  have hbs : fs'.blocks.toList =
      closeBlock (FnState.mk 0 #[] "entry" [("x0", MTy.ptr)] #[]) new term :: more := by
    rw [hb]; simp only [Array.toList_append, Array.toList_push, List.toList_toArray, List.nil_append,
      List.singleton_append]
  have hres : Resolves fs'.blocks.toList more := by
    rw [hbs]; exact resolves_entry entry_not_new hl
  have hs0 := hs fs'.blocks.toList hres regs0 m1 ⟨rfl, rfl, rfl⟩ fuel
  have hb0 : bindArgs [("x0", MTy.ptr)] [.addr (.val arr)] = some regs0 := by rfl
  simp only [runFuncCFG]
  rw [hbs] at hs0 ⊢
  simp only [closeBlock] at hs0 ⊢
  simp only [Array.toList_append, List.toList_toArray, List.nil_append, Array.toList_empty] at hs0 ⊢
  rw [hb0]
  refine hs0.bind fun s ⟨hext, hinv', hrel'⟩ => ?_
  obtain ⟨p, hp⟩ := rv_obj_addr hrel'
  refine OkOrFail.ok ⟨(hext1.trans hext).trans (extends_popFrame _ _), heapInv_popFrame hinv' _,
    p, by rw [hp], ?_⟩
  rw [hp] at hrel'
  exact RObj_mono_ext (extends_popFrame _ _) _ _ hrel'

end PureVeir.Proof
